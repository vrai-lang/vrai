import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { copyFileSync, cpSync, existsSync, mkdirSync, mkdtempSync, lstatSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { gzipSync } from "node:zlib";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { object, read, sha } from "./cases.ts";
import type { Limits } from "./observe.ts";

export function positive(value: string, maximum = 2147483647) {
    const n = Number(value);
    assert(/^[1-9]\d*$/.test(value) && Number.isSafeInteger(n) && n <= maximum, "invalid limit " + value);
    return n;
}

// Isolate both modes from the invoking git environment, including replacement refs.
const gitArgs = ["--no-replace-objects", "-c", "core.fileMode=true", "-c", "core.autocrlf=false",
    "-c", "core.fsmonitor=false", "-c", "core.untrackedCache=false"];
function gitEnv() {
    return { PATH: process.env.PATH, GIT_CONFIG_NOSYSTEM: "1", GIT_CONFIG_GLOBAL: "/dev/null",
        GIT_ATTR_NOSYSTEM: "1", GIT_OPTIONAL_LOCKS: "0" };
}

// Hash every file, even ignored ones, except for untracked content in these
// build directories. Never recurse through a symlink or a warm build cache.
const caches = new Set(["target", ".lake", "__pycache__"]);

function sourceFiles(cwd: string, tracked: string[]) {
    const paths = new Set<string>(), skipped: string[] = [];
    const visit = (dir: string) => {
        for (const item of readdirSync(join(cwd, dir), { withFileTypes: true })) {
            const path = dir + item.name;
            if (path === ".git") continue;
            assert(item.name.toLowerCase() !== ".git", "nested repository " + path);
            if (item.isDirectory()) {
                if (caches.has(item.name)) skipped.push(path + "/");
                else visit(path + "/");
            } else {
                assert(item.isFile() || item.isSymbolicLink(), "unexpected file " + path);
                paths.add(path);
            }
        }
    };
    visit("");
    // A tracked file remains an input, even if a later ignore rule covers it.
    for (const path of tracked) {
        if (skipped.some(prefix => path.startsWith(prefix)) && lstatSync(join(cwd, path), { throwIfNoEntry: false }))
            paths.add(path);
    }
    if (skipped.length) console.log("pruned build directories", skipped.length, skipped.slice(0, 20));
    return [...paths];
}

function entries(list: string) {
    const result = new Map<string, string>();
    for (const row of list.split("\0").filter(Boolean)) {
        const sep = row.indexOf("\t");
        assert(sep > 0);
        result.set(row.slice(sep + 1), row.slice(0, sep));
    }
    return result;
}

export function differences(expected: string, actual: string) {
    const a = entries(expected), b = entries(actual);
    return [...new Set([...a.keys(), ...b.keys()])].sort().filter(p => a.get(p) !== b.get(p)).slice(0, 20);
}

export type Revision = Readonly<{commit: string, tree: string}>;

export function verifyBinding(binding: Record<string, unknown>, rev: Revision) {
    assert.equal(binding.commit, rev.commit, "build commit");
    assert.equal(binding.tree, rev.tree, "build tree");
}

// A synced export has no commit objects. Its index is useful for diagnostics,
// never for accepting an input. Recompute every blob ID in a fresh repo.
export function revision(cwd = process.cwd(), pins: NodeJS.ProcessEnv = process.env, stage?: string) {
    const commit = pins.SWEEP_COMMIT, tree = pins.SWEEP_TREE;
    const oid = /^[0-9a-f]{40}$/;
    assert(commit && oid.test(commit), "missing or malformed SWEEP_COMMIT");
    assert(tree && oid.test(tree), "missing or malformed SWEEP_TREE");
    const deadline = Date.now() + 60_000;
    function timeout() {
        const ms = deadline - Date.now();
        assert(ms > 0, "tree check timed out");
        return ms;
    }
    const git = (args: string[], env = gitEnv(), input?: string) => execFileSync("git", [...gitArgs, ...args],
        { cwd, env, input, encoding: "utf8", timeout: timeout(), killSignal: "SIGKILL", maxBuffer: 16 << 20 });
    let index = "", committed = false;
    if (existsSync(join(cwd, ".git"))) {
        const head = spawnSync("git", [...gitArgs, "rev-parse", "--verify", "--quiet", "HEAD"],
            { cwd, env: gitEnv(), encoding: "utf8", timeout: timeout(), killSignal: "SIGKILL" });
        if (head.error) throw head.error;
        committed = head.status === 0;
        if (committed) {
            assert.equal(head.stdout.trim(), commit, "commit mismatch");
            assert.equal(git(["rev-parse", "HEAD^{tree}"]).trim(), tree, "checkout tree mismatch");
            const staged = git(["diff", "--cached", "--name-only", "-z", "HEAD"]).split("\0").filter(Boolean);
            assert(!staged.length, "dirty checkout " + JSON.stringify(staged.slice(0, 20)));
        } else {
            assert.equal(head.status, 1, "cannot verify HEAD");
            const branch = git(["symbolic-ref", "HEAD"]).trim();
            assert.equal(spawnSync("git", [...gitArgs, "show-ref", "--verify", "--quiet", branch],
                { cwd, env: gitEnv(), timeout: timeout(), killSignal: "SIGKILL" }).status, 1, "expected an unborn branch");
        }
        index = git(["ls-files", "--stage", "-z"]);
    }
    const tmp = mkdtempSync(join(tmpdir(), "index-"));
    try {
        git(["init", "--quiet", "--template=", tmp]);
        const env = { ...gitEnv(), GIT_DIR: join(tmp, ".git"), GIT_WORK_TREE: cwd, GIT_INDEX_FILE: join(tmp, "index") };
        const paths = sourceFiles(cwd, [...entries(index).keys()]);
        // Only checkout-index needs stored blobs. On rechecks --info-only hashes
        // the same bytes and modes into a fresh index without copying the blobs.
        // The temporary object store is discarded even on failure.
        const scratch = ["-c", "core.fsync=none"];
        git([...scratch, "update-index", "--add", ...(stage ? [] : ["--info-only"]), "-z", "--stdin"],
            env, paths.join("\0") + "\0");
        const actual = git([...scratch, "write-tree", ...(stage ? [] : ["--missing-ok"])], env).trim();
        if (actual !== tree) {
            const files = git(["ls-files", "--stage", "-z"], env);
            const why = committed ? "dirty checkout" : "synced tree mismatch";
            // When the sync index already drifted, the submitting host compares
            // the same manifest to the pinned tree (unavailable on Boat).
            if (stage && !committed) console.error("SWEEP_INDEX " + gzipSync(files).toString("base64"));
            assert.fail(why + " " + actual + " expected " + tree + " paths vs index " +
                JSON.stringify(differences(index, files)));
        }
        if (stage) {
            mkdirSync(stage);
            git(["checkout-index", "--all", "--prefix=" + resolve(stage) + "/"], env);
        }
        timeout();
        return { commit, tree };
    } finally { rmSync(tmp, { recursive: true, force: true }); }
}

// The connected caller accepts four positional arguments and no limit flags. Configure
// only its request constants in a private build copy, before request_id is derived.
// Never relax an observed verdict or approximate a search bound from a returned trace.
const original = [
    "                max_states: 100_000,",
    "                max_steps: 100_000,",
    "                budget: REQUEST,",
    "                timeout_ms: 30_000,",
].join("\n");

export function configure(source: string, limits: Limits) {
    // The connected v3–6, v8 and v9 requests cap both dimensions. Refuse a policy that
    // would record different bounds from those hashed by these routes.
    assert(limits.states <= 10000 && limits.steps <= 10000 && limits.ms <= 30000, "nonuniform policy");
    assert.equal(source.split(original).length, 2, "connected caller limits drift");
    return source.replace(original, [
        "                max_states: " + limits.states + ",",
        "                max_steps: " + limits.steps + ",",
        "                budget: " + limits.bytes + ",",
        "                timeout_ms: " + limits.ms + ",",
    ].join("\n"));
}

// Bind each source path as well as its contents. These files are the
// caller and its transitive local modules, including the shared graph exporter.
// Only a trailing, top-level test module is outside the reviewed interface.
export const callerInputs = [
    "spock/crates/spock/examples/compiled_source.rs",
    "spock/crates/spock/examples/compiled_native/joint.rs",
    "spock/crates/spock/examples/compiled_native/refine.rs",
    "spock/crates/spock/examples/compiled_native/violation.rs",
    "spock/crates/spock/examples/compiled_native/projected.rs",
    "spock/crates/spock/examples/compiled_native/projected_controls.rs",
    "spock/crates/spock/examples/compiled_native/filtered.rs",
    "spock/crates/spock/examples/compiled_native/filtered_imports.rs",
    "spock/crates/spock/examples/compiled_native/odds.rs",
    "spock/crates/spock/examples/compiled_refine_join/main.rs",
    "spock/crates/spock/examples/compiled_route/route.rs",
    "spock/crates/spock/examples/compiled_family/main.rs",
    "spock/crates/spock/examples/compiled_family/plan.rs",
    "spock/crates/spock/examples/compiled_family/replay.rs",
    "spock/crates/spock/examples/compiled_step/step.rs",
    "spock/crates/spock/examples/compiled_type_join/main.rs",
    "spock/crates/spock/examples/trace_values/collections.rs",
    "spock/crates/spock_types/examples/graph/mod.rs",
];
export const callerPin = "c8d0b3ecc0b73dc295521d7355fd1d014032f4a3b94101cce0bf85970c51101f";

export function callerDigest(load: (path: string) => string, production = false) {
    return sha(callerInputs.map(path => {
        const source = load(path);
        const prefix = production ? source.split(/^#\[cfg\((?:test|all\(test, unix\))\)\]\n(?:#\[path = "tests.rs"\]\n)?mod (?:tests|controls)\b/m)[0] : source;
        return sha(prefix) + "  " + path + "\n";
    }).join(""));
}

function checkCaller() {
    assert.equal(callerDigest(read, true), callerPin,
        "connected caller changed, check its interface before measuring");
}

export function build(out: string, rev: Revision, values: string[]) {
    assert.equal(values.length, 4);
    const limits = { states: positive(values[0]), steps: positive(values[1]),
        bytes: positive(values[2], 67108864), ms: positive(values[3]) };
    const file = "crates/spock/examples/compiled_source.rs";
    const source = read("spock/" + file);
    checkCaller();
    const snapshot = callerDigest(read);
    const configured = configure(source, limits);
    const scratch = mkdtempSync(join(tmpdir(), "sweep-"));
    try {
        const cwd = join(scratch, "spock");
        mkdirSync(cwd);
        for (const part of ["crates", ".cargo", "Cargo.toml", "Cargo.lock", "rust-toolchain.toml"]) {
            cpSync(join("spock", part), join(cwd, part), { recursive: true });
        }
        writeFileSync(join(cwd, file), configured);
        const configuredDigest = callerDigest(path => read(join(scratch, path)));
        assert.equal(configuredDigest, configuredCaller(configured), "copied caller drift");
        const target = resolve(scratch, "target");
        // Match CUTWIRE's dev profile: retain overflow checks, optimize the binary hash.
        const hashCrates = ["sha2", "digest", "block-buffer", "crypto-common", "generic-array"];
        execFileSync("cargo", ["build", "--jobs", "3", "--locked", "-p", "spock-cli",
            "--features", "experimental-compat-profile", "--example", "compiled_source", "--config", 'profile.dev.package."*".opt-level=0',
            ...hashCrates.flatMap(c => ["--config", "profile.dev.package." + c + ".opt-level=3"])], {
            cwd, stdio: "inherit", env: { ...process.env, CARGO_TARGET_DIR: target,
                CARGO_INCREMENTAL: "0", CARGO_PROFILE_DEV_DEBUG: "0" },
        });
        mkdirSync(out);
        const caller = join(out, "compiled_source");
        copyFileSync(join(target, "debug/examples/compiled_source"), caller);
        const binding = { ...rev, limits, pin: callerPin, original: snapshot,
            configured: configuredDigest, caller: sha(readFileSync(caller)) };
        writeFileSync(join(out, "binding.json"), JSON.stringify(binding) + "\n", { flag: "wx" });
        console.log(binding);
    } finally {
        rmSync(scratch, { recursive: true, force: true });
    }
}

export function configuredCaller(source: string) {
    return callerDigest(path => path === callerInputs[0] ? source : read(path));
}

export function prebuilt(out: string, checker: string, rev: Revision) {
    const binding = object(JSON.parse(read(join(out, "binding.json"))));
    const caller = resolve(out, "compiled_source");
    verifyBinding(binding, rev);
    assert.equal(binding.caller, sha(readFileSync(caller)), "caller digest");
    const raw = object(binding.limits);
    const limits = { states: positive(String(raw.states)), steps: positive(String(raw.steps)),
        bytes: positive(String(raw.bytes), 67108864), ms: positive(String(raw.ms)) };
    assert.deepEqual(limits, raw);
    const source = read("spock/crates/spock/examples/compiled_source.rs");
    checkCaller();
    assert.equal(binding.pin, callerPin, "caller pin");
    assert.equal(binding.original, callerDigest(read), "caller sources");
    assert.equal(binding.configured, configuredCaller(configure(source, limits)), "build policy");
    return { caller, checker: resolve(checker), limits, digest: sha(readFileSync(checker)) };
}
