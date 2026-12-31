// No new Python and no new hidden imports (Josh, 31 December 2026). New tools are written in TypeScript, or in Rust if
// they ship with Vrai.
//
//     check.ts check [--base REV]     the files must match list.tsv exactly. With REV, compare them with that commit too
//     check.ts update [--base REV]    take out of the list what is gone. Never adds anything, except the new path of a
//                                     file that was moved without a change since REV (HEAD if there is none)
//     check.ts start                  write the list from the files here. Refused if HEAD already has one
//
// Exit 0 if nothing was added, 1 if something was or the list is out of date, 2 if the check could not run.
import { spawnSync } from "node:child_process";
import { lstatSync, readFileSync, readlinkSync, statSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { scan, type Counts } from "./scan.ts";

const LIST = "ci/python_ratchet/list.tsv";
const RECIPES = "just -f ci/python_ratchet/justfile";
const HEAD = `# Python in this repository on the day new Python stopped. This list only gets shorter: ${RECIPES} update`;

const NEW = "new Python. Write it in TypeScript, or in Rust if it ships with Vrai. Anything else needs Josh";
const IMPORT = "Use a normal import";
const ADVICE = new Map([
    ["link", "A link to Python or to a folder hides files from this check. Use the real path"],
    ["submodule", "This check cannot see into another repository. Copy what is needed, or ask Josh"],
    ["loads", "This check knows a justfile by its name. Let the loaded file end in .just"],
    [
        "python",
        "Write new steps in TypeScript, or in Rust if they ship with Vrai. If this only starts Python that is already " +
            "here, or is not Python at all, take a mention out elsewhere in the file or ask Josh to accept the new count",
    ],
]);

type Rows = Map<string, Counts>;
type Found = { text: string; counts: Counts };
type Changes = { old: Map<string, Found>; now: Map<string, Found> };

class CannotRun extends Error {}

function git(args: string[]): string {
    const done = spawnSync("git", ["--no-replace-objects", ...args], { encoding: "utf8", maxBuffer: 1 << 28 });
    if (done.status !== 0) throw new CannotRun(`git ${args[0]}: ${done.stderr?.trim() || done.error?.message || done.signal}`);
    return done.stdout;
}

const names = (output: string) => output.split("\0").filter(Boolean);
const untracked = () => names(git(["ls-files", "--others", "--exclude-standard", "-z"]));
const exists = (path: string) => lstatSync(path, { throwIfNoEntry: false }) !== undefined;

/** What is here at a path, if it is Python or hides some. Git names a folder only if it is another repository. */
function look(path: string): Found | undefined {
    const at = lstatSync(path, { throwIfNoEntry: false });
    if (!at) return undefined;
    if (at.isDirectory()) return { text: "", counts: new Map([["submodule", 1]]) };
    const end = statSync(path, { throwIfNoEntry: false });
    const text = end?.isFile() ? readFileSync(path, "utf8") : "";
    const counts = scan(path, text);
    if (!at.isSymbolicLink()) return counts && { text, counts };
    const target = readlinkSync(path);
    const hides = end?.isDirectory() || counts || scan(target, text);
    return hides ? { text: target, counts: new Map([["link", 1]]) } : undefined;
}

function rowsHere(): Rows {
    const rows: Rows = new Map();
    for (const path of new Set([...names(git(["ls-files", "-z"])), ...untracked()])) {
        const found = look(path);
        if (found) rows.set(path, found.counts);
    }
    return rows;
}

const show = (counts: Counts) => [...counts].map(([name, n]) => `${name}=${n}`).join(" ") || "-";

function write(rows: Rows): void {
    const lines = [...rows].sort(([a], [b]) => (a < b ? -1 : 1)).map(([path, counts]) => `${path}\t${show(counts)}`);
    writeFileSync(LIST, [HEAD, ...lines, ""].join("\n"));
}

function readList(): Rows {
    const rows: Rows = new Map();
    const text = exists(LIST) ? readFileSync(LIST, "utf8") : "";
    for (const line of text.split("\n").slice(1).filter(Boolean)) {
        const [path, forms] = line.split("\t");
        const pairs = [...(forms ?? "").matchAll(/([\w.]+)=([1-9]\d*)/g)];
        const counts: Counts = new Map(pairs.map(([, name, n]) => [name, Number(n)]));
        if (rows.has(path) || line !== `${path}\t${show(counts)}`)
            throw new CannotRun(`${LIST}: cannot read this line, or it is there twice: ${line}`);
        rows.set(path, counts);
    }
    if (!rows.size) throw new CannotRun(`${LIST} is missing or empty`);
    return rows;
}

/** One line for each form that `now` has more of than `before`. */
const more = (now: Counts, before: Counts) =>
    [...now]
        .filter(([name, n]) => n > (before.get(name) ?? 0))
        .map(([name, n]) => `${name} ${before.get(name) ?? 0} -> ${n}. ${ADVICE.get(name) ?? IMPORT}`);

/** Every file with Python that differs from the base: as it was there, and as it is here. */
function changes(base: string): Changes {
    const commit = git(["rev-parse", "--verify", "--end-of-options", `${base}^{commit}`]).trim();
    const raw = git(["diff-index", "--raw", "--no-renames", "--no-abbrev", "-z", commit]).split("\0");
    const old = new Map<string, Found>();
    const now = new Map<string, Found>();
    const paths = new Set(untracked());
    for (let i = 0; i + 1 < raw.length; i += 2) {
        const [mode, , blob] = raw[i].slice(1).split(" ");
        const path = raw[i + 1];
        paths.add(path);
        if (mode === "160000") old.set(path, { text: "", counts: new Map([["submodule", 1]]) });
        // A link that changed leads somewhere else now, so it is judged like a new one.
        if (!mode.startsWith("100")) continue;
        const text = git(["cat-file", "blob", blob]);
        const counts = scan(path, text);
        if (counts) old.set(path, { text, counts });
    }
    for (const path of paths) {
        const found = look(path);
        if (found) now.set(path, found);
    }
    return { old, now };
}

/** New path to old path, for files that went away and came back elsewhere without a change. Each old file counts once. */
function moves({ old, now }: Changes): Map<string, string> {
    const gone = new Map([...old].filter(([path]) => !exists(path)));
    const moved = new Map<string, string>();
    for (const [path, file] of now) {
        if (old.has(path)) continue;
        const from = [...gone].find(([, was]) => was.text === file.text && !more(file.counts, was.counts).length)?.[0];
        if (from === undefined) continue;
        moved.set(path, from);
        gone.delete(from);
    }
    return moved;
}

/** Why a new file is refused. If it looks like a file that changed or went away, also how to move that one. */
function refuse(path: string, counts: Counts, { old, now }: Changes, base?: string): string {
    const special = [...ADVICE].find(([name]) => counts.has(name));
    const why = (base === undefined ? "" : `not in ${base}, `) + (special ? `new, with ${show(counts)}. ${special[1]}` : NEW + (counts.size ? `. Found ${show(counts)}` : ""));
    const split = (text: string) => new Set(text.split("\n").filter((line) => line.trim()));
    const lines = split(now.get(path)?.text ?? "");
    let best = { share: 0.5, path: "" };
    for (const [from, was] of old) {
        const before = split(was.text);
        const share = [...before].filter((line) => lines.has(line)).length / Math.max(lines.size, before.size, 1);
        if (share > best.share) best = { share, path: from };
    }
    if (!best.path) return `${path}: ${why}`;
    const then = exists(best.path) ? `put the new file at ${best.path}` : "change it";
    return (
        `${path}: ${why}\n    It looks like ${best.path} (${Math.floor(best.share * 100)} % the same lines). To move that one, ` +
        `take two landings: first only the move, with nothing changed and nothing at the old place, then ${then}`
    );
}

function check(base: string | undefined): string[] {
    const list = readList();
    const files = rowsHere();
    const recent = changes(base ?? "HEAD");
    const moved = moves(recent);
    const update = `Run: ${RECIPES} update${base === undefined ? "" : ` ${base}`}`;
    const wrong: string[] = [];
    for (const [path, counts] of files) {
        const listed = list.get(path);
        const from = moved.get(path);
        const grown = listed ? more(counts, listed) : [];
        if (!listed && from !== undefined) wrong.push(`${path}: moved from ${from}. ${update}`);
        else if (!listed) wrong.push(refuse(path, counts, recent));
        else if (grown.length) wrong.push(...grown.map((line) => `${path}: more than the list allows, ${line}`));
        else if (more(listed, counts).length) wrong.push(`${path}: better than the list says, now ${show(counts)}. ${update}`);
    }
    for (const path of list.keys()) if (!files.has(path)) wrong.push(`${path}: on the list, but no longer Python here. ${update}`);
    if (base === undefined) {
        if (wrong.length) wrong.push("After a move that is already committed, name the commit before it for check and update");
        return wrong;
    }
    // The list is not asked here. Somebody who adds a file can add its line too.
    for (const [path, { counts }] of recent.now) {
        const was = recent.old.get(path);
        if (was) wrong.push(...more(counts, was.counts).map((line) => `${path}: more than in ${base}, ${line}`));
        else if (!moved.has(path) && list.has(path)) wrong.push(refuse(path, counts, recent, base));
    }
    return wrong;
}

function update(base: string): string[] {
    const list = readList();
    const recent = changes(base);
    const moved = moves(recent);
    const kept: Rows = new Map();
    const refused: string[] = [];
    for (const [path, counts] of rowsHere()) {
        const listed = list.get(path) ?? list.get(moved.get(path) ?? "");
        if (listed) refused.push(...more(counts, listed).map((line) => `${path}: ${line}`));
        else refused.push(refuse(path, counts, recent));
        kept.set(path, counts);
    }
    if (!refused.length) write(kept);
    else refused.push("The list was not changed. Update never adds");
    return refused;
}

function start(): string[] {
    if (names(git(["ls-tree", "--name-only", "-z", "HEAD", "--", LIST])).length)
        throw new CannotRun("HEAD already has a list. It can only get shorter, use update");
    write(rowsHere());
    return [];
}

function main([what, ...rest]: string[]): string[] {
    process.chdir(join(dirname(fileURLToPath(import.meta.url)), "../.."));
    const [option, base] = rest;
    if (option === "--base" && !base?.trim()) throw new CannotRun("the base is empty. Name a commit, or give no base at all");
    if (!rest.length || (option === "--base" && rest.length === 2)) {
        if (what === "check") return check(base);
        if (what === "update") return update(base ?? "HEAD");
        if (what === "start" && !rest.length) return start();
    }
    throw new CannotRun("use: check [--base REV], update [--base REV] or start");
}

try {
    const wrong = main(process.argv.slice(2));
    for (const line of wrong) console.error(line);
    if (wrong.length) process.exitCode = 1;
    else {
        const rows = [...readList().values()];
        const hidden = rows.filter((counts) => [...counts.keys()].some((name) => !ADVICE.has(name))).length;
        console.log(`python ratchet: ${rows.length} files with Python, ${hidden} of them with hidden imports`);
    }
} catch (error) {
    if (!(error instanceof CannotRun)) throw error;
    console.error(`python ratchet cannot run: ${error.message}`);
    process.exitCode = 2;
}
