// Measurement only. "plan" and "join" run offline with immutable evidence.
// "refresh" runs ordinary Spock only. No phase invokes the compiled checker.
import assert from "node:assert/strict";
import { execFile, execFileSync } from "node:child_process";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { gzipSync, gunzipSync } from "node:zlib";
import { positive } from "./binding.ts";
import { array, inventory, object, read, sha, str } from "./cases.ts";

const limits = { states: 5_000_000, seconds: 600 };
const digest = (value: unknown) => sha(JSON.stringify(value));
const corpus = () => inventory().filter(u => u.suite === "corpus").map(u => u.requests[0]);
type Target = { row: number, entry: string, model: string };
type FileHash = { path: string, hash: string };
type Subject = Target & { files: FileHash[], deadlock: boolean };
type Modifiers = Record<string, string>;
type Scope = Subject & {
    duties: string[], filters: string[], omitted: string[], settings: string[],
    fairness: number, modifiers?: Modifiers, ir: string, graph: string,
};
type Build = { commit: string, tree: string, binary: string, exporter: string, version: string, memory: string };
type Call = { args: string[], limits: typeof limits, exit: number | null, stdout: string,
    stderr: string, ms: number, problem: string };
type Receipt = { scope: Scope, call: Call, build: Build };
type Decision = { verdict: string, states: number, failed: string, reason: string };
const hashFile = (path: string) => sha(readFileSync(path));
const localFile = (path: string) => hashFile(join("spock", path));
const graphHash = (files: FileHash[]) => digest(files.map(f => [f.path, f.hash]));
const shortPath = (entry: string) => {
    assert(/^spock\/(specs|examples)\/[\w./-]+\.spock$/.test(entry) && !entry.includes(".."));
    return entry.slice("spock/".length);
};

export function sameSubject(actual: Subject, expected: Subject) {
    assert.equal(actual.row, expected.row, "wrong row");
    assert.equal(actual.entry, expected.entry, "entry");
    assert.equal(actual.model, expected.model, "wrong model");
    assert.deepEqual(actual.files[0], expected.files[0], "changed source");
    assert.deepEqual(actual.files.slice(1), expected.files.slice(1), "changed import");
    assert.equal(actual.deadlock, expected.deadlock, "deadlock");
}

export function options(t: Target) {
    return ["check", "--json", "--no-cache", "--ignore-expect", "--workers", "1",
        "--max-distinct", String(limits.states), "--local", "--no-config", "--model", t.model, shortPath(t.entry)];
}

function natural(x: unknown) {
    assert(typeof x === "number" && Number.isSafeInteger(x) && x >= 0, "invalid count");
    return x;
}
const ident = (x: unknown) => str(object(x).text);
const pathName = (x: unknown) => array(object(x).segments).map(ident).join("::");

// Preserve author order and duplicate occurrences, replacing inherited entries
// in place. A spec contributes init, next and possibly fairness at its slot.
function settings(files: unknown[], name: string) {
    const models = new Map<string, unknown>(), specs = new Map<string, unknown>();
    for (const file of files) for (const item of array(object(object(file).ast).items)) {
        const { Model, Spec } = object(item);
        const pairs: [unknown, Map<string, unknown>][] = [[Model, models], [Spec, specs]];
        for (const [node, table] of pairs) {
            if (!node) continue;
            const key = ident(object(node).name);
            if (!table.has(key)) table.set(key, node);
        }
    }
    const entries = new Map<string, unknown>();
    const seen = new Set<string>();
    function visit(model: string) {
        assert(!seen.has(model), "base cycle");
        seen.add(model);
        const m = object(models.get(model));
        if (m.base !== null) visit(ident(m.base));
        for (const entry of array(m.entries)) {
            const { Set: setting, Spec, Refines } = object(entry);
            if (setting) entries.set(ident(object(setting).key), object(setting).value);
            if (Spec) entries.set("spec", pathName(object(Spec).spec));
            if (Refines) entries.set("refines", array(object(Refines).refinements));
        }
    }
    visit(name);
    const result: string[] = [];
    for (const [key, value] of entries) {
        if (key !== "spec") result.push(key);
        else for (const part of array(object(specs.get(str(value))).entries)) {
            result.push(ident(object(object(part).Set).key));
        }
    }
    return [...new Set(result)];
}

// Preserve the complete IR value (including binders, arguments and order).
// Even a declared empty list is different from an absent setting. Unknown
// active settings must not silently become a plain v4 question.
const plain = ["init", "next", "deadlock", "assumptions", "invariants", "expect"];
function modifiers(keys: string[], model: Record<string, unknown>): Modifiers {
    const result = new Map<string,string>();
    for (const name of keys) {
        if (!plain.includes(name)) result.set(name, JSON.stringify(model[name] ?? null));
    }
    for (const [name,value] of Object.entries(model)) {
        if (plain.includes(name) || ["name","span"].includes(name)) continue;
        if (value === null || value === false || (Array.isArray(value) && !value.length)) continue;
        result.set(name, JSON.stringify(value));
    }
    return Object.fromEntries(result);
}

export function describe(t: Target, dump: string, ir: string): Scope {
    const graph = object(JSON.parse(dump));
    const path = shortPath(t.entry);
    assert.equal(graph.entry, path);
    assert.equal(object(graph.lowered)[t.model], null, "lowering");
    const files = array(graph.files).map(f => {
        const file = str(object(f).path);
        assert(!file.startsWith("/") && !file.includes(".."), "import path");
        return { path: file, hash: localFile(file) };
    });
    assert.equal(files[0].path, path);
    const keys = settings(array(graph.files), t.model);
    const p = object(JSON.parse(ir)), m = object(p.model);
    assert.equal(m.name, t.model, "IR model");
    assert(typeof m.deadlock === "boolean");
    const fns = array(p.fns);
    assert.equal(new Set(files.map(f => f.path)).size, files.length, "duplicate graph path");
    const methods = (key: string) => array(m[key]).map(i => str(object(fns[natural(i)]).name));
    const names = (key: string) => array(m[key] ?? []).map(x => str(object(x).name));
    const groups = new Map<string, string[]>([
        ["assumptions", methods("assumptions")], ["invariants", methods("invariants")],
        ["step_properties", methods("step_properties")], ["properties", names("properties")],
        ["refines", names("refinements")], ["constraints", methods("constraints")],
        ["step_constraints", methods("step_constraints")],
    ]);
    const rows = array(graph.inventory).map(object).filter(r => r.model === t.model);
    assert.equal(rows.length, 1);
    const fairness = array(m.fairness).length;
    assert.deepEqual(rows[0], { model: t.model, invariant: groups.get("invariants"),
        step_property: groups.get("step_properties"), temporal: groups.get("properties"),
        refinement: groups.get("refines"), fairness }, "ordered IR inventory");
    const filters: string[] = [], duties: string[] = [], omitted: string[] = [];
    for (const key of ["constraints", "step_constraints"]) {
        assert(!array(m[key]).length || keys.includes(key), "filter setting " + key);
    }
    for (const key of new Set([...keys, ...groups.keys()])) {
        const dest = key === "constraints" || key === "step_constraints" ? filters : duties;
        groups.get(key)?.forEach((name, i) => dest.push(key + "[" + i + "]:" + name));
        // check does not discharge prove's obligations, even when unchecked=[].
        if (key === "inductive" || key === "rankings") {
            if (array(m[key] ?? []).length === 0) omitted.push(key);
            else array(m[key]).forEach((_, i) => omitted.push(key + "[" + i + "]"));
        }
    }
    return { ...t, files, duties, filters, omitted, deadlock: m.deadlock, settings: keys,
        fairness, modifiers: modifiers(keys, m), ir: sha(ir), graph: sha(dump) };
}

export function checkReceipt(receipt: Receipt, scope: Scope, build: Build): Decision {
    sameSubject(receipt.scope, scope);
    assert.deepEqual(receipt.scope.duties, scope.duties, "ordered duties");
    assert.deepEqual(receipt.scope.filters, scope.filters, "filter scope");
    assert.deepEqual(receipt.scope.omitted, scope.omitted, "omission scope");
    assert.deepEqual(receipt.scope, scope, "settings or export changed");
    assert.deepEqual(receipt.build, build, "engine identity");
    const c = receipt.call;
    assert.deepEqual(c.args, options(scope), "ordinary options");
    assert.deepEqual(c.limits, limits, "ordinary limits");
    const hold = (reason: string, states = 0): Decision => ({ verdict: "held", states, failed: "", reason });
    if (c.problem) return hold(c.problem);
    if (c.ms >= limits.seconds * 1000) return hold("timeout");
    const report = object(JSON.parse(c.stdout));
    const stack: Set<string>[] = [];
    for (const [token,key] of c.stdout.matchAll(/("(?:[^"\\]|\\.)*")\s*:|"(?:[^"\\]|\\.)*"|[{}]/g)) {
        if (token === "{") stack.push(new Set());
        else if (token === "}") stack.pop();
        else if (key) {
            const field = str(JSON.parse(key)), seen = stack.at(-1);
            assert(seen && !seen.has(field), "duplicate report field " + field);
            seen.add(field);
        }
    }
    const allowed = "version spec model outcome distinct generated depth seconds unchecked seen_set distinct_by_depth trace witnesses trace_kind back_to back_step expected expectation_matched passed warnings".split(" ");
    for (const name of Object.keys(report)) assert(allowed.includes(name), "unknown report field " + name);
    assert.equal(report.version, 1);
    assert.equal(report.spec, shortPath(scope.entry), "report path");
    assert.equal(report.model, scope.model, "wrong model");
    const result = object(report.outcome), kind = str(result.kind);
    const states = natural(report.distinct);
    if (states > limits.states) return hold("state limit", states);
    if (kind === "error") {
        assert(c.exit === 20 || c.exit === 150, "error exit");
        return hold("ordinary error " + c.exit, states);
    }
    const codes = new Map([["ok", 0], ["assumption", 10], ["deadlock", 11], ["invariant", 12], ["property", 13], ["step_property", 13]]);
    assert(codes.has(kind), "unrecognized outcome " + kind);
    assert.equal(c.exit, codes.get(kind), "raw exit (graded expect?)");
    assert.equal(report.passed, kind === "ok", "graded expect");
    const missing = [...scope.omitted, ...array(report.unchecked).map(str)];
    if (missing.length) return hold("unchecked " + missing.join(","), states);
    const trace = array(report.trace);
    if (kind === "ok") {
        assert.deepEqual(result, {kind: "ok"});
        assert.equal(trace.length, 0);
    }
    if (!states && kind === "ok" && scope.modifiers?.assumptions_only !== "true") return hold("no states", states);
    let failed = "";
    if (kind !== "ok") {
        if (!trace.length) return hold("no witness", states);
        if (kind === "deadlock") {
            assert(scope.deadlock, "disabled deadlock");
            failed = "deadlock";
        } else {
            const name = str(result.name);
            const families = kind === "property" ? ["properties", "refines"] :
                kind === "step_property" ? ["step_properties"] :
                [kind === "assumption" ? "assumptions" : "invariants"];
            const choices = scope.duties.filter(d => families.some(f => d.startsWith(f + "[")) && d.endsWith("]:" + name));
            if (choices.length !== 1) return hold("ambiguous or missing duty " + name, states);
            failed = choices[0];
        }
    }
    return { verdict: kind === "ok" ? "safe" : "violation", states, failed, reason: "" };
}

// Bind a v4 journal to its original run, inventory, task assignment, binaries
// and limits. Never use a report spreadsheet in place of a shard.
type Native = { verdict: string, scope: string, exit: string, reason: string, states: string };
function sealed(path: string, expected: string) {
    const bytes = readFileSync(path);
    assert.equal(sha(bytes), expected, "unsealed input " + path);
    return bytes.toString("utf8");
}
export function unique<K,V>(rows: Map<K,V>, key: K, value: V) {
    assert(!rows.has(key), "duplicate receipt " + key);
    rows.set(key, value);
}

export function compiled(log: string) {
    const units = inventory(), key = digest(units);
    const records = new Map<string, Native>();
    const shards = new Set<number>();
    let binding = "", commit = "";
    // stderr was multiplexed into a base64 line by the queue. Only a
    // byte-exact match to the original shard digest can restore it.
    const stream = log.replace(/complete with \d+ tool errors\n(?:error: recipe [^\n]+\n)+/g, "");
    for (const line of stream.split("\n")) {
        const match = /^ARTIFACT full shard-(\d+)\.tsv (\w+) (\S+)$/.exec(line);
        if (!match) continue;
        const index = Number(match[1]);
        assert(index < 16 && !shards.has(index), "duplicate shard");
        shards.add(index);
        const data = Buffer.from(match[3], "base64");
        assert.equal(sha(data), match[2], "compiled shard seal");
        const lines = data.toString().split("\n");
        assert.equal(lines.pop(), "");
        const header = str(lines.shift());
        assert(header.startsWith("# "));
        const h = object(JSON.parse(header.slice(2)));
        assert.equal(h.version, 4);
        assert.equal(h.inventory, key);
        assert.equal(h.index, index);
        assert.equal(h.count, 16);
        assert.deepEqual(h.limits, { states: 10000, steps: 10000, bytes: 67108864, ms: 30000 });
        commit = str(h.commit);
        assert.match(commit, /^[0-9a-f]{40}$/);
        for (const hash of [h.caller,h.checker]) assert.match(str(hash), /^[0-9a-f]{64}$/);
        const pin = JSON.stringify({ ...h, index: 0 });
        binding ||= pin;
        assert.equal(pin, binding, "mixed checker builds");
        assert.equal(lines.shift(), "suite id side entry model expected basis verdict category reason_json exit states ms comparison scope request_bytes checksum".replaceAll(" ", "\t"));
        const tasks = units.filter((_, i) => i % 16 === index).flatMap(u =>
            u.requests.map((r, i) => [u.suite,u.id,String(i+1),r.entry,r.model,r.expected,r.basis]));
        assert.equal(lines.length, tasks.length, "unfinished shard");
        lines.forEach((line, i) => {
            const fields = line.split("\t");
            assert.equal(fields.length, 17);
            const checksum = fields.pop();
            assert.equal(checksum, sha(fields.join("\t")), "journal checksum");
            assert.deepEqual(fields.slice(0,7), tasks[i], "wrong task");
            const [verdict,,reason,exit,states,,marker,scope] = fields.slice(7);
            const id = fields[0] + " " + fields[1];
            assert(verdict !== "wrong answer" && marker !== "CONTRADICTION", "CONTRADICTION " + id);
            assert(verdict !== "changed input", "changed input " + id);
            assert(["safe","safe under filters","violation","refusal","missing","timeout","crash",
                "garbage","lost reply","source error","error as expected","not replayable","unclassified"]
                .includes(verdict), "unknown compiled verdict " + id);
            const answer = verdict === "safe under filters" ? "safe" : verdict;
            const definite = (s: string) => s === "safe" || s === "violation";
            const paired = definite(answer) && definite(fields[5]);
            if (paired) assert.equal(answer, fields[5], "CONTRADICTION " + id);
            assert.equal(marker, paired ? "match" : "-", "comparison marker " + id);
            if (fields[0] !== "corpus") return;
            if (verdict === "safe" || verdict === "safe under filters") {
                assert.equal(exit, "0", "compiled exit");
                assert.equal(scope, verdict === "safe" ? "full" : "filtered");
                positive(states);
            } else if (verdict === "violation") assert.equal(exit, "1", "compiled exit");
            else if (verdict === "refusal") assert.equal(exit, "15", "refusal exit");
            unique(records, fields[1], { verdict, scope, exit, states, reason: str(JSON.parse(reason)) });
        });
    }
    assert.equal(shards.size, 16);
    assert.equal(records.size, 294);
    return {records, commit, binding};
}

// A full v4 safe receipt lacks a separate duty list. Reconstruct it only
// for plain state requests on the exact same graph with unchanged lowering.
type Comparable = Scope & { verdict: string, failed: string };
export function compare(left: Comparable, right: Comparable) {
    sameSubject(left, right);
    assert(left.modifiers && right.modifiers, "missing effective settings");
    for (const name of new Set([...Object.keys(left.modifiers), ...Object.keys(right.modifiers)]))
        assert.equal(left.modifiers[name], right.modifiers[name], "not comparable: " + name);
    assert.equal(left.fairness, right.fairness, "not comparable: fairness");
    assert.deepEqual(left.settings, right.settings, "declared settings");
    assert.equal(left.ir, right.ir, "resolved IR");
    assert.equal(left.graph, right.graph, "graph");
    assert.deepEqual(left.filters, right.filters, "filter scope");
    assert.deepEqual(left.omitted, right.omitted, "omission scope");
    assert.equal(left.deadlock, right.deadlock, "deadlock");
    assert.deepEqual(left.duties, right.duties, "ordered duties");
    assert(["safe","violation"].includes(left.verdict), "incomplete observation");
    assert.equal(left.verdict, right.verdict, "CONTRADICTION verdict");
    assert.equal(left.failed, right.failed, "CONTRADICTION failed duty");
}

function git(...args: string[]) {
    return execFileSync("git", ["--no-replace-objects", ...args], {maxBuffer: 64 << 20});
}

function plan(list: string, log: string) {
    const native = compiled(log);
    const all = corpus();
    const archive = array(object(JSON.parse(read("ci/baseline/snapshots/current.json"))).identities).map(object);
    const [header,...lines] = list.trimEnd().split("\n");
    const fields = header.split("\t");
    assert.equal(lines.length, 87);
    const selected = new Map<number, {subject: Subject, oldSeconds: number, changed: boolean}>();
    // Reproduce the historical checkpoint seal only. This is never an
    // eligibility list. Eligibility requires the resolved exports below.
    const checkpointRows = new Map<number, unknown>();
    const seen = new Set<number>();
    for (const line of lines) {
        const values = line.split("\t");
        const get = (key: string) => str(values[fields.indexOf(key)]);
        const row = positive(get("row"), all.length);
        const {entry, model, expected} = all[row-1];
        assert(!seen.has(row) && expected === "unknown", "cohort drift");
        seen.add(row);
        assert.equal(entry, get("entry"));
        assert.equal(model, get("model"));
        if (!["67","changed source"].includes(get("group"))) continue;
        const changed = get("current_graph_sha256") !== get("old_graph_sha256");
        assert.equal(changed, get("group") === "changed source");
        const path = shortPath(entry);
        assert.equal(get("options"), "check --json --no-cache --ignore-expect --workers 1 --max-distinct 5000000 --model " +
            model + " $OUT/src/" + entry, "archive options");
        assert.equal(get("wall_limit_s"), String(limits.seconds));
        const a = archive.find(v => v.entry === path && v.model === model);
        assert(a);
        const old = array(a.graph).map(object);
        const files = old.map(f => ({ path: str(f.path), hash: localFile(str(f.path)) }));
        assert.equal(graphHash(files), get("current_graph_sha256"), "current graph " + row);
        assert.equal(graphHash(files) !== a.source_sha256, changed, "archive drift " + row);
        assert.equal(a.source_sha256, get("old_graph_sha256"));
        const subject = {row, entry, model, files, deadlock: get("deadlock") === "true"};
        unique(selected, row, {subject, oldSeconds: Number(get("old_wall_s")), changed});
        const record = native.records.get(entry + "#" + model);
        assert(record);
        if (!["safe", "violation", "safe under filters"].includes(record.verdict)) continue;
        // A v4 refusal or a filtered result without exact labels is never a full reference.
        assert.equal(record.scope, "full", "unbound filtered result");
        assert(!changed && record.verdict === "safe", "need a complete compiled failure receipt");
        const duties = array(a.requests).map(str);
        assert(duties.every(d => d.startsWith("invariants[")));
        assert(!array(a.settings).map(object).some(s => ["constraints","step_constraints","fairness"].includes(str(s.name))));
        for (const f of files) assert.equal(sha(git("show", native.commit + ":spock/" + f.path)), f.hash, "compiled input");
        unique(checkpointRows, row, { verdict: record.verdict, failed: "", duties, filters: [], omitted: [], deadlock: subject.deadlock });
    }
    assert.equal(selected.size, 68);
    assert.equal(checkpointRows.size, 3, "checkpoint size");
    assert.equal(git("diff", "--name-only", native.commit, "HEAD", "--",
        "spock/crates/spock_types", "spock/crates/spock_syntax", "spock/crates/spock_ir").length, 0, "lowering drift");
    const pilot = [...checkpointRows.keys()];
    const others = [...selected.values()].filter(x => !checkpointRows.has(x.subject.row))
        .sort((a,b) => Number(a.changed) - Number(b.changed) || b.oldSeconds - a.oldSeconds).map(x => x.subject.row);
    const order = [...pilot,...others];
    const subjects = order.map(i => {
        const p = selected.get(i);
        assert(p);
        return p.subject;
    });
    const oldEngines = new Set(lines.map(line => line.split("\t")[fields.indexOf("spock_sha256")]));
    return {order, subjects, native, archive, selected, pilot, oldEngines, input: digest(subjects), checkpoint: digest([...checkpointRows.values()])};
}

function execute(bin: string, scope: Scope): Promise<Call> {
    const args = options(scope);
    const start = performance.now();
    return new Promise(resolve => {
        execFile(bin, args, {cwd: "spock", encoding: "utf8", timeout: limits.seconds * 1000,
            killSignal: "SIGKILL", maxBuffer: 64 << 20}, (error, stdout, stderr) => {
            const ms = Math.ceil(performance.now() - start);
            const exit = !error ? 0 : typeof error.code === "number" ? error.code : null;
            const problem = ms >= limits.seconds * 1000 ? "timeout" :
                exit === null ? "process " + (error?.signal ?? error?.code) : !stdout.trim() ? "missing stdout" : "";
            resolve({args, limits, exit, stdout, stderr, ms, problem});
        });
    });
}

// Emit a separate, content-addressed envelope per attempt. A truncated
// phase keeps its original individual outputs but never supplies answers.
function emit(tag: string, data: unknown) {
    const bytes = Buffer.from(JSON.stringify(data));
    const hash = sha(bytes);
    console.log("REFERENCE", tag, hash, gzipSync(bytes).toString("base64"));
    return hash;
}

function ledgerRows() {
    const ids = corpus().flatMap((r,i) => r.expected === "unknown" ? [] : [i+1]);
    assert.equal(ids.length, 207, "ledger cohort drift");
    return ids;
}

// Default profile: reproduce exports without searching. Compat profile:
// export and run only rows with verdict notes but no ordinary run settings.
async function collect(mode: string, [bin, exporter, dir, selection]: string[]) {
    const order = ledgerRows();
    if (mode === "resolve") {
        const archived = selection.split(",").map(n => positive(n,294));
        assert.equal(archived.length, 68);
        order.push(...archived);
    }
    assert.equal(new Set(order).size, order.length);
    const build = { commit: str(process.env.SWEEP_COMMIT), tree: str(process.env.SWEEP_TREE),
        binary: hashFile(bin), exporter: hashFile(exporter),
        version: execFileSync(bin, ["--version"], {encoding:"utf8"}).trim(),
        memory: str(process.env.SPOCK_MAX_MEMORY) };
    console.log("ORDINARY BUILD", JSON.stringify(build));
    const all = corpus();
    const scopes = new Map<number, Scope>();
    const invoke = (command: string, args: string[]) => execFileSync(command, args, {
        cwd: "spock", timeout: 30000, killSignal: "SIGKILL", maxBuffer: 64 << 20, encoding: "utf8" });
    const missing: {row:number, reason:string}[] = [];
    for (const row of order) {
        const { entry, model } = all[row - 1];
        const t = { row, entry, model };
        const file = join(dir, mode + row + ".ir");
        console.log("INVENTORY", row, entry, model);
        try {
            const dump = invoke(exporter, ["--inventory", shortPath(entry)]);
            invoke(bin, [...options(t).filter(arg => arg !== "--json"), "--ir-json", file]);
            scopes.set(row, describe(t, dump, read(file)));
        } catch (error) {
            const reason = String(error).split("\n")[0].slice(0,300);
            console.error("NO EXPORT", mode, row, reason);
            missing.push({row,reason});
        }
    }
    const verify = () => {
        assert.equal(hashFile(bin), build.binary, "engine changed");
        assert.equal(hashFile(exporter), build.exporter, "exporter changed");
        for (const s of scopes.values()) for (const f of s.files)
            assert.equal(localFile(f.path), f.hash, "changed source/import");
    };
    verify();
    const meta = emit(mode, {build, scopes:[...scopes.values()], missing});
    if (mode === "resolve") return;
    assert.equal(missing.length, 0, "missing ordinary settings");
    async function phase(name: string, ids: number[], width: number) {
        const queue = ids.slice();
        const results = new Map<number, {hash: string, d: Decision, scope: Scope}>();
        let stopped = false;
        async function worker() {
            while (!stopped) {
                const row = queue.shift();
                if (!row) return;
                const scope = scopes.get(row);
                assert(scope);
                console.log("START", name, row, new Date().toISOString());
                const call = await execute(bin, scope);
                const receipt = {scope, build, call};
                const hash = emit(name + "-" + row, receipt);
                try {
                    const d = checkReceipt(receipt, scope, build);
                    console.log("OBSERVED", name, row, call.exit, d.verdict, d.states, call.ms, d.failed, d.reason);
                    unique(results, row, {hash, d, scope});
                } catch (error) {
                    stopped = true;
                    console.error("INVALID", row, error);
                }
            }
        }
        await Promise.all(Array.from({length: width}, worker));
        assert(!stopped, "invalid ordinary receipt");
        verify();
        const rows = ids.map(id => {
            const r = results.get(id);
            assert(r);
            return r;
        });
        emit(name + "-seal", {meta, ids, width, hashes: rows.map(r => r.hash)});
        return rows;
    }
    await phase("ledger", order, 4);
}

type Plan = ReturnType<typeof plan>;

export function openJournal(text: string) {
    const data = new Map<string, {hash:string, value:unknown}>();
    for (const line of text.split("\n")) {
        if (!line.startsWith("REFERENCE ")) continue;
        const [,tag,hash,payload,...rest] = line.split(" ");
        assert(!rest.length, "unexpected receipt fields");
        const raw = gunzipSync(Buffer.from(payload, "base64"));
        assert.equal(sha(raw), hash, "receipt checksum");
        unique(data, tag, {hash, value:JSON.parse(raw)});
    }
    return data;
}

function readBuild(value: unknown): Build {
    const {commit,tree,binary,exporter,version,memory} = object(value);
    return {commit:str(commit),tree:str(tree),binary:str(binary),exporter:str(exporter),version:str(version),memory:str(memory)};
}
function strings(x: unknown) { return array(x).map(str); }
function readScope(value: unknown): Scope {
    const s = object(value);
    const files = array(s.files).map(object).map(f => ({path:str(f.path),hash:str(f.hash)}));
    assert(typeof s.deadlock === "boolean");
    return {row:natural(s.row), entry:str(s.entry), model:str(s.model), files, deadlock:s.deadlock,
        duties:strings(s.duties), filters:strings(s.filters), omitted:strings(s.omitted),
        settings:strings(s.settings), fairness:natural(s.fairness),
        ...(s.modifiers === undefined ? {} : {modifiers:Object.fromEntries(
            Object.entries(object(s.modifiers)).map(([k,v]) => [k,str(v)]))}), ir:str(s.ir), graph:str(s.graph)};
}
function readReceipt(value: unknown): Receipt {
    const receipt = object(value), c = object(receipt.call);
    assert.deepEqual(c.limits, limits, "wrong limits");
    return {build:readBuild(receipt.build),scope:readScope(receipt.scope),call:{
        args:strings(c.args),limits, exit:c.exit === null ? null : natural(c.exit),
        stdout:str(c.stdout), stderr:str(c.stderr), problem:str(c.problem), ms:natural(c.ms)
    }};
}

// Only a plain v4 safe answer has enough information to reconstruct its
// question. Default-profile exports use the unchanged v4 frontend, without
// invoking the checker. Never infer unsupported settings from the other side.
export function restrictions(scope: Scope) {
    assert(scope.modifiers, "missing effective settings");
    return [...new Set([...Object.keys(scope.modifiers),
        ...scope.settings.filter(k => !plain.includes(k)),
        ...(scope.fairness ? ["fairness"] : []), ...scope.omitted,
        ...scope.filters.map(f => f.split("[")[0])])];
}

function compareRow(p: Plan, native: Native, ordinary: Scope, resolved: Scope | undefined, d: Decision) {
    const reasons = new Set(restrictions(ordinary));
    if (resolved) {
        if (ordinary.deadlock !== resolved.deadlock) reasons.add("deadlock");
        else sameSubject(ordinary,resolved);
        for (const key of restrictions(resolved)) reasons.add(key);
        for (const key of new Set([...ordinary.settings,...resolved.settings])) {
            if (ordinary.settings.includes(key) !== resolved.settings.includes(key)) reasons.add(key);
        }
        if (ordinary.ir !== resolved.ir) reasons.add("resolved IR");
        if (ordinary.graph !== resolved.graph) reasons.add("exported graph");
    } else reasons.add("missing default export");
    if (native.verdict !== "safe") reasons.add(native.verdict === "violation" ?
        "v4 missing failure slot and witness" : native.verdict === "safe under filters" ?
        "v4 missing filter labels" : "compiled " + native.verdict);
    if (d.verdict === "held") reasons.add(d.reason);
    if (!resolved || reasons.size) return "not comparable: " + [...reasons].join(", ");
    assert.equal(native.scope,"full");
    // Validate declared inputs against both source revisions and the
    // independently recorded ordered requests. Never rely on an unexpanded
    // Spec entry for fairness. Its resolved settings have passed above.
    const a = p.archive.find(v => v.entry === shortPath(resolved.entry) && v.model === resolved.model);
    assert(a);
    for (const f of resolved.files)
        assert.equal(sha(git("show", p.native.commit + ":spock/" + f.path)), f.hash, "compiled input");
    if (graphHash(resolved.files) !== a.source_sha256) return "not comparable: archived graph drift";
    const declared = array(a.settings).map(object).filter(s => s.entry === "Set");
    for (const s of declared) if (!plain.includes(str(s.name)) || !resolved.settings.includes(str(s.name)))
        return "not comparable: " + s.name;
    const deadlock = declared.find(s => s.name === "deadlock")?.value ?? "true";
    assert(deadlock === "true" || deadlock === "false");
    if (resolved.deadlock !== (deadlock === "true")) return "not comparable: archived deadlock";
    const requests = strings(a.requests);
    if (JSON.stringify(resolved.duties) !== JSON.stringify(requests))
        return "not comparable: ordered duties " + [...new Set([...requests,...resolved.duties])].join(", ");
    compare({...ordinary,...d}, {...resolved, verdict:native.verdict, failed:""});
    return "agree";
}

function bind(build: Build, commit: string, binary: string, p: Plan) {
    assert(!p.oldEngines.has(build.binary), "old engine");
    assert.match(binary, /^[0-9a-f]{64}$/);
    assert.equal(build.binary, binary, "binary digest");
    assert.match(build.exporter, /^[0-9a-f]{64}$/);
    assert.equal(build.memory, "2560M");
    assert.equal(build.commit, git("rev-parse",commit).toString().trim(), "ordinary revision");
    assert.equal(build.tree, git("rev-parse",commit+"^{tree}").toString().trim(), "ordinary tree");
}

function joinResults(p: Plan, [file, fileSha, binary, refresh, refreshSha, originalBin, compatBin, output]: string[]) {
    const journal = openJournal(sealed(file, fileSha));
    const meta = journal.get("setup");
    assert(meta, "missing setup");
    const setup = object(meta.value);
    const build = readBuild(setup.build);
    const historic = "938644ca7a89435498fbd79b74f85772506978c0";
    bind(build,historic,binary,p);
    assert.equal(git("diff","--name-only",historic,"HEAD","--","spock").length,0,"engine source drift");
    assert.equal(setup.inputs, p.input);
    assert.equal(setup.gate, p.checkpoint);
    const scopes = array(setup.scopes).map(readScope);
    assert.equal(scopes.length, p.subjects.length);
    const subjects = new Map<number, Scope>();
    scopes.forEach((scope,i) => {
        sameSubject(scope,p.subjects[i]);
        unique(subjects, scope.row, scope);
    });

    const fresh = new Map<number, {d:Decision, scope:Scope, call:Call}>();
    const pending = new Set<number>();
    const all = corpus();
    const resolved = new Map<number, Scope>();
    const current = openJournal(sealed(refresh,refreshSha));
    const ledger = ledgerRows();
    function exportsFor(tag:string, bin:string, target:Map<number,Scope>, ids:number[]) {
        const envelope = current.get(tag);
        assert(envelope, "missing " + tag);
        const data = object(envelope.value);
        const engine = readBuild(data.build);
        bind(engine,"HEAD",bin,p);
        const expected = new Set(ids);
        for (const s of array(data.scopes).map(readScope)) {
            assert(expected.delete(s.row) && s.modifiers, "missing/duplicate scope");
            const task = all[s.row-1];
            assert.equal(task.entry,s.entry);
            assert.equal(task.model,s.model);
            assert.equal(s.files[0].path,shortPath(s.entry));
            for (const f of s.files) assert.equal(localFile(f.path), f.hash, "source/import drift");
            unique(target,s.row,s);
        }
        for (const m of array(data.missing).map(object)) {
            const row = natural(m.row);
            assert(tag === "resolve" && ledger.includes(row) && expected.delete(row), "missing ordinary export");
            console.error("MISSING DEFAULT EXPORT", row, str(m.reason));
        }
        assert.equal(expected.size,0);
        return {engine, hash:envelope.hash};
    }
    exportsFor("resolve",originalBin,resolved,[...ledger,...p.order]);
    const compat = exportsFor("refresh",compatBin,subjects,ledger);
    for (const row of p.order) {
        const scope = resolved.get(row);
        assert(scope);
        const {modifiers:_, ...historical} = scope;
        assert.deepEqual(historical,subjects.get(row),"historical IR or graph drift " + row);
    }
    const setupHash = meta.hash;
    const historicalTags = new Set(["setup"]);
    const extra = new Set(["resolve","refresh"]);
    const use = (phase:string, ids:number[], width:number) => {
        const {log,allowed,engine,hash} = phase === "ledger" ?
            {log:current,allowed:extra,engine:compat.engine,hash:compat.hash} :
            {log:journal,allowed:historicalTags,engine:build,hash:setupHash};
        allowed.add(phase + "-seal");
        for (const row of ids) allowed.add(phase + "-" + row);
        const seal = log.get(phase + "-seal");
        const rows = ids.map(i => log.get(phase + "-" + i));
        if (!seal || rows.some(r => !r)) {
            console.error("UNSEALED", phase, ids.join(","));
            ids.forEach(i => pending.add(i));
            return;
        }
        assert.deepEqual(seal.value, {meta:hash, ids, width, hashes:rows.map(r => r?.hash)}, "phase seal");
        ids.forEach((i,j) => {
            const r = readReceipt(rows[j]?.value);
            const scope = subjects.get(i);
            assert(scope);
            const d = checkReceipt(r, scope, engine);
            const expected = all[i-1].expected;
            if (expected !== "unknown" && !r.call.problem) {
                const kind = str(object(object(JSON.parse(r.call.stdout)).outcome).kind);
                if (kind !== "error") assert.equal(kind === "ok" ? "safe" : "violation",
                    expected, "CONTRADICTION ledger row " + i);
            }
            if (phase === "calibration") assert.deepEqual(d, fresh.get(i)?.d, "parallel drift");
            else unique(fresh,i,{d,scope,call:r.call});
        });
    };
    use("pilot",p.pilot,1);
    use("calibration",p.pilot,3);
    use("main",p.order.slice(3,-1),4);
    use("changed",p.order.slice(-1),1);
    use("ledger",ledger,4);
    for (const tag of current.keys()) assert(extra.has(tag), "unexpected refresh receipt " + tag);
    for (const tag of journal.keys()) assert(historicalTags.has(tag), "unexpected receipt " + tag);
    let known = 0, added = 0, matched = 0, complete = 0;
    const table = ["row\tentry\tmodel\tbasis\toutcome\tstates\twall_ms\tscope\tdeadlock\texit\tfailed_duty\tcompiled\tcomparison\tcomment\tordinary_kind"];
    all.forEach((r,i) => {
        const row = i+1;
        const prior = r.expected !== "unknown";
        const x = fresh.get(row);
        const s = prior ? subjects.get(row) : resolved.get(row);
        const full = x && x.d.verdict !== "held" && !pending.has(row);
        const verdict = full ? x.d.verdict : "unknown";
        if (prior) known++;
        if (full) complete++;
        if (full && !prior) added++;
        const native = p.native.records.get(r.entry + "#" + r.model);
        assert(native);
        const comparison = pending.has(row) ? "not comparable: unsealed phase" : s && x ? compareRow(p,native,s,resolved.get(row),x.d) : "not comparable: no sealed answer";
        if (comparison === "agree") matched++;
        const report: Record<string,unknown> = x && !x.call.problem ? object(JSON.parse(x.call.stdout)) : {};
        const warnings = array(report.warnings ?? []).map(w => str(object(w).code));
        const scope = !s ? "unbound" : [
            s.filters.length ? "filtered " + s.filters.join(",") : "unfiltered",
            ...restrictions(s), ...new Set(warnings),
            s.omitted.length ? "partial" : full ? "complete" : "incomplete",
        ].join(" ");
        const comment = pending.has(row) ? "unsealed phase" : x ? x.d.reason || x.d.verdict : "held by plan";
        table.push([row,r.entry,r.model,prior ? "ledger refresh" : !s ? "held" :
            p.selected.get(row)?.changed ? "changed source" : "fresh",
            verdict,x?.d.states ?? "-",x?.call.ms ?? "-",scope,s?.deadlock ?? "-",x?.call.exit ?? "-",
            x?.d.failed || "-",native.verdict,comparison,comment,report.outcome ? str(object(report.outcome).kind) : "-"].join("\t"));
        if (s && !full) console.error("SET ASIDE",row,comment);
    });
    writeFileSync(output, table.join("\n") + "\n", {flag:"wx"});
    console.log("NATIVE", p.native.binding);
    console.log("ORDINARY", build);
    console.log({known,added,complete,matched,table:hashFile(output)});
    if (pending.size) process.exitCode = 2;
}

if (import.meta.main) {
    const [mode, ...args] = process.argv.slice(2);
    if (mode === "resolve" || mode === "refresh") await collect(mode, args);
    else {
        const [list, listSha, log, logSha, ...rest] = args;
        const p = plan(sealed(list, listSha), sealed(log, logSha));
        if (mode === "plan") console.log(p.order.join(","), p.input, p.checkpoint);
        else {
            assert.equal(mode, "join");
            joinResults(p, rest);
        }
    }
}
