// Release differential for plain and filtered finite safety. No fixture enters the checker as a hint.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";

const here = "ci/compiled_check";
const ids = ["empty_set_ok", "empty_set_bad", "counter_ok", "counter_bad", "renamed_ok", "import_bad"];
const duties = ["step", ["invariant", 0], "deadlock"];
const limits = { max_states: 8192, max_steps: 8191, budget: 67108864, timeout_ms: 120000 };
const replyCap = 16777216;

function record(x: unknown): x is Record<string, unknown> {
    return typeof x === "object" && x !== null && !Array.isArray(x);
}
function obj(x: unknown, keys?: string[]) {
    assert(record(x), "expected object");
    if (keys) assert.deepEqual(Object.keys(x).sort(), keys.toSorted(), "unexpected fields");
    return x;
}
function list(x: unknown): unknown[] {
    assert(Array.isArray(x), "expected array");
    return x;
}
function text(x: unknown) {
    assert(typeof x === "string");
    return x;
}
function nat(x: unknown) {
    assert(typeof x === "number" && Number.isSafeInteger(x) && x >= 0, "expected natural");
    return x;
}
function single(xs: unknown[]) {
    assert.equal(xs.length, 1, "expected exactly one match");
    return xs[0];
}
function sha(data: Buffer | string) {
    return createHash("sha256").update(data).digest("hex");
}

function expectations(value: unknown) {
    const data = obj(value, ["scope", "duties", "initial", "cases"]);
    assert.equal(data.scope, "full");
    assert.deepEqual(data.duties, duties);
    assert.equal(data.initial, 0);
    const rows = list(data.cases).map(x => obj(x));
    assert.deepEqual(rows.map(c => c.id), ids, "missing or reordered case");
    return rows.map(c => {
        const id = text(c.id);
        const imported = id === "renamed_ok" || id === "import_bad";
        const counter = id.startsWith("counter");
        assert.equal(c.entry, imported ? "imported.spock" : counter ? "counter.spock" : "sets.spock");
        assert.equal(c.model, imported ? "renamed" : id);
        assert.equal(c.rule, imported ? "import" : counter ? "counter" : "reflect");
        assert.equal(c.limit, counter ? 1024 : id.endsWith("_ok") ? 1 : 2);
        assert.equal(c.test, counter ? (id === "counter_ok" ? "Le" : "Lt") : "member");
        return {
            id, imported, counter, model: text(c.model), entry: text(c.entry), base: c.base,
            type: text(c.type), init: text(c.init), next: text(c.next), predicate: text(c.predicate),
            test: text(c.test), limit: nat(c.limit), states: nat(c.states), first: c.first,
            verdict: text(c.verdict), violated: c.violated,
            ordinaryExit: nat(c.ordinaryExit), compiledExit: nat(c.compiledExit),
        };
    });
}
type Case = ReturnType<typeof expectations>[number];

function next(c: Case, n: number) {
    if (!c.counter) return [c.limit - n];
    return n < c.limit ? [n, n + 1] : [n];
}
function holds(c: Case, n: number) {
    if (c.test === "member") return n === 0 || n === 1;
    return c.test === "Le" ? n <= c.limit : n < c.limit;
}
function enumerate(c: Case) {
    const seen = new Set([0]);
    const failures = [];
    for (const n of seen) {
        if (!holds(c, n)) failures.push(n);
        for (const m of next(c, n)) seen.add(m);
    }
    assert.equal(seen.size, c.states, "reachable state count");
    assert.equal(c.verdict, failures.length ? "violation" : "safe", "swapped expectation");
    assert.deepEqual(failures, c.first === null ? [] : [c.first]);
    assert.deepEqual(c.violated, failures.length ? duties[1] : null);
    assert.deepEqual([c.ordinaryExit, c.compiledExit], failures.length ? [12, 1] : [0, 0]);
}
function replay(c: Case, path: number[]) {
    assert.equal(path[0], 0, "initial state");
    for (let i = 1; i < path.length; i++) {
        assert(holds(c, path[i - 1]), "continued after failure");
        assert(next(c, path[i - 1]).includes(path[i]), "invalid edge at " + i);
    }
    assert.equal(path.at(-1), c.first, "wrong failing state");
    assert.equal(new Set(path).size, c.states, "incomplete witness");
}

// Compare the actual surface tree, independently of the lowered inventory.
// Ignore locations only. Keep operators, argument order, guard and override structure.
function ident(x: unknown) { return text(obj(x).text); }
function named(items: unknown[], name: string) {
    return obj(single(items.filter(x => ident(obj(x).name) === name)));
}
function variants(items: unknown[], tag: string) {
    return items.flatMap(x => Object.hasOwn(obj(x), tag) ? [obj(obj(x, [tag])[tag])] : []);
}
function graphFacts(c: Case, raw: unknown, paths: string[]) {
    const dump = obj(raw, ["entry", "root", "files", "models", "lowered", "inventory"]);
    assert.equal(dump.entry, c.entry);
    assert.equal(dump.root, ".");
    assert.equal(list(dump.models).filter(m => m === c.model).length, 1);
    assert.equal(obj(dump.lowered)[c.model], null);
    assert.deepEqual(list(dump.inventory).filter(x => obj(x).model === c.model), [{
        model: c.model, invariant: [c.type + "::" + c.predicate], step_property: [],
        temporal: [], refinement: [], fairness: 0,
    }], "resolved duties");
    const files = list(dump.files).map(f => obj(f, ["path", "module", "ast"]));
    assert.deepEqual(files.map(f => [f.path, f.module]), paths.map(p => [p, p.slice(0, -6)]));
    const items = files.map(f => list(obj(f.ast).items));
    const entry = items[0];
    const models = variants(entry, "Model");

    const name = (text: string) => ({ text });
    const path = (...parts: string[]) => ({ segments: parts.map(name) });
    const ref = (...parts: string[]) => ({ kind: { Path: path(...parts) } });
    const ty = (t: string) => ({ kind: { Path: [path(t), []] } });
    const int = (n: number) => ({ kind: { Int: n } });
    const binary = (op: string, lhs: unknown, rhs: unknown) => ({ kind: { Binary: { op, lhs, rhs } } });
    const block = (tail: unknown, stmts: unknown[] = []) => ({ stmts, tail });
    const self = { kind: "SelfValue" };
    const n = { kind: { Field: { base: self, field: name("n") } } };
    const state = (value: unknown) => ({ kind: { Struct: {
        path: path(c.type), type_args: [], fields: [[name("n"), value]], base: null,
    } } });
    const setting = (key: string, value: unknown) => ({ Set: { key: name(key), value } });
    const inv = (fn: string) => setting("invariants", { kind: { Seq: [ref(c.type, fn)] } });
    const step = (fn: string) => setting("next", ref(c.type, fn));
    const model = named(models, c.model);
    assert.deepEqual(model.base, c.base === null ? null : name(text(c.base)));
    const parent = c.base === null ? model : named(models, text(c.base));
    assert.equal(parent.base, null);
    assert.deepEqual(parent.entries, [
        setting("init", ref(c.type, c.init)), step(c.base && !c.counter ? "toggle" : c.next),
        inv(c.base && c.counter ? "inclusive" : c.predicate),
    ]);
    if (c.base) assert.deepEqual(model.entries, [c.counter ? inv(c.predicate) : step(c.next)]);

    const struct = named(variants(entry, "Struct"), c.type);
    assert.deepEqual(struct.fields, [{ name: name("n"), ty: ty("Int") }]);
    assert.deepEqual(struct.derived, []);
    const impl = obj(single(variants(entry, "Impl")));
    assert.deepEqual(impl.ty, name(c.type));
    const methods = list(impl.items);
    function checkFn(fn: Record<string, unknown>, kind: string, ret: string, body: unknown) {
        assert.equal(fn.kind, kind);
        assert.deepEqual(fn.ret, ty(ret));
        assert.deepEqual(fn.body, block(body), "graph body " + ident(fn.name));
    }
    checkFn(named(methods, c.init), "Action", c.type, state(int(0)));
    const uses = variants(entry, "Use");
    if (c.imported) {
        assert.deepEqual(uses, [{ module: { dirs: [], file: name("step") }, alias: null, imports: "Path", givens: [] }]);
        const fn = obj(obj(single(items[1]), ["Fn"]).Fn);
        assert.deepEqual(fn.name, name("advance"));
        assert.deepEqual(fn.params, [{ name: name("n"), ty: ty("Int") }]);
        checkFn(fn, "Fn", "Int", binary("Sub", int(c.limit), ref("n")));
    } else assert.deepEqual(uses, []);
    const increase = block(state(binary("Add", n, int(1))), [{ Require: { cond: binary("Lt", n, int(c.limit)) } }]);
    const transition = c.counter
        ? { kind: { Any: { binders: [], body: { Arms: [self, { kind: { Block: increase } }] } } } }
        : state(c.imported ? { kind: { Call: { callee: ref("step", "advance"), args: [{ name: null, value: n }] } } }
            : binary("Sub", int(c.limit), n));
    checkFn(named(methods, c.next), "Action", c.type, transition);
    const set = (...xs: unknown[]) => ({ kind: { Set: xs } });
    const member = { kind: { Method: {
        receiver: binary("Sub", set(n), set(int(0), int(1))), method: name("is_empty"), args: [],
    } } };
    checkFn(named(methods, c.predicate), "Fn", "Bool", c.counter ? binary(c.test, n, int(c.limit)) : member);
}

type Run = { status: number, stdout: Buffer, stderr: Buffer };
function invoke(bin: string, args: string[], cwd: string, input?: Buffer, timeout = limits.timeout_ms): Run {
    const start = Date.now();
    const p = spawnSync(bin, args, {
        cwd, input, timeout, killSignal: "SIGKILL", maxBuffer: replyCap + 4,
    });
    if (p.error) throw p.error;
    assert(p.status !== null, "child signal " + p.signal);
    console.log(bin, args.join(" "), "exit", p.status, Date.now() - start, "ms");
    if (p.stderr.length) console.error(p.stderr.toString("utf8").slice(0, 1500));
    return { status: p.status, stdout: p.stdout, stderr: p.stderr };
}

// JSON.parse enforces syntax but erases duplicate keys and number spellings.
// Scan valid tokens separately, decoding escaped keys before comparison.
function parse(bytes: Buffer, integers = false) {
    const src = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes);
    const value: unknown = JSON.parse(src);
    const stack: Set<string>[] = [];
    for (const [token, key] of src.matchAll(/("(?:[^"\\]|\\.)*")\s*:|"(?:[^"\\]|\\.)*"|[{}]|-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?/g)) {
        if (token === "{") stack.push(new Set());
        else if (token === "}") stack.pop();
        else if (key) {
            const name = text(JSON.parse(key));
            const fields = stack.at(-1);
            assert(fields && !fields.has(name), "duplicate field " + name);
            fields.add(name);
        } else if (integers && !token.startsWith('"')) {
            assert(/^\d+$/.test(token), "expected unsigned integer token");
        }
    }
    return obj(value);
}
function frame(payload: Buffer) {
    assert(payload.length <= 67108864);
    const size = Buffer.alloc(4);
    size.writeUInt32BE(payload.length);
    return Buffer.concat([size, payload]);
}
function ordinaryArgs(c: { entry: string, model: string }) {
    return ["check", c.entry, "--model", c.model, "--json", "--no-cache", "--ignore-expect",
        "--workers", "1", "--local", "--no-config"];
}
function requireRawGrading(args: string[]) {
    assert(args.includes("--ignore-expect"), "missing --ignore-expect");
}
function ordinaryReport(c: Case | FilterCase, run: Run) {
    const r = parse(run.stdout);
    assert.equal(r.version, 1);
    assert.equal(r.spec, c.entry);
    assert.equal(r.model, c.model);
    // Ordinary check has no scope field. Bind the report to the checked
    // graph, local invocation and (for v2) the separately exported IR.
    assert.deepEqual(r.unchecked, [], "unchecked duties");
    const fields = ["version", "spec", "model", "outcome", "distinct", "generated", "depth", "seconds",
        "unchecked", "seen_set", "distinct_by_depth", "trace", "expected", "expectation_matched", "passed", "warnings"];
    for (const key of Object.keys(r)) {
        assert(fields.includes(key), "unexpected ordinary field " + key);
    }
    assert.equal(r.distinct, c.states, "ordinary state count");
    return r;
}
function ordinary(c: Case, run: Run) {
    const r = ordinaryReport(c, run);
    const outcome = obj(r.outcome);
    const trace = list(r.trace);
    if (outcome.kind === "ok") {
        assert.deepEqual(outcome, { kind: "ok" });
        assert.deepEqual(trace, []);
        assert.equal(run.status, 0, "ordinary exit");
        return "safe";
    }
    assert.deepEqual(outcome, { kind: "invariant", name: c.type + "::" + c.predicate }, "ordinary duty");
    assert.equal(run.status, 12, "ordinary exit");
    replay(c, trace.map((x, i) => {
        const s = obj(x, ["action", "args", "state"]);
        assert.equal(s.action, i === 0 ? null : c.type + "::" + c.next);
        assert.deepEqual(s.args, []);
        return nat(obj(s.state, ["n"]).n);
    }));
    console.log("replayed ordinary witness", c.id, trace.length - 1, "edges");
    return "violation";
}
function envelope(c: { model: string }, id: string, run: Run, version: number) {
    const b = run.stdout;
    assert(b.length >= 4 && b.length <= replyCap + 4 && b.readUInt32BE() === b.length - 4, "reply framing");
    const r = obj(parse(b.subarray(4), true), ["schema_version", "request_id", "model", "statement", "outcome"]);
    assert.equal(r.schema_version, version);
    assert.equal(r.request_id, id, "request binding");
    assert.equal(r.model, c.model);
    assert.equal(r.statement, "SourceStatementV11.Claim");
    return obj(r.outcome);
}
function compiled(c: Case, id: string, run: Run) {
    const outcome = envelope(c, id, run, 1);
    const tag = text(single(Object.keys(outcome)));
    if (tag === "refused") {
        const refusal = obj(outcome[tag], ["kind", "reason"]);
        assert(["unsupported", "invalid", "exhausted"].includes(text(refusal.kind)));
        assert.equal(run.status, 15, "refusal exit");
        throw new Error("required case refused " + text(refusal.reason));
    }
    assert(tag === "accepted_safe" || tag === "accepted_violation", "unknown reply");
    assert.equal(run.stderr.length, 0, "verdict with stderr");
    const safe = tag === "accepted_safe";
    assert.equal(run.status, safe ? 0 : 1, "compiled exit");
    const result = obj(outcome[tag], safe ? ["scope", "duties", "states"]
        : ["scope", "duties", "trace", "failure", "slot"]);
    assert.equal(result.scope, "full", "partial scope");
    assert.deepEqual(result.duties, duties, "wrong duties");
    if (safe) {
        // Checked tree nodes can outnumber distinct reachable states.
        const nodes = nat(result.states);
        assert(nodes >= c.states && nodes <= limits.max_states, "tree node count");
        return "safe";
    }
    assert.equal(result.failure, "false");
    assert.deepEqual(["invariant", result.slot], c.violated, "compiled duty");
    const trace = list(result.trace);
    assert(trace.length <= limits.max_states && trace.length - 1 <= limits.max_steps);
    replay(c, trace.map(x => {
        const state = obj(x, ["k", "a"]);
        assert.equal(state.k, 0);
        return nat(single(list(state.a)));
    }));
    return "violation";
}

function confirm(c: Case, plain: string, native: string) {
    assert.equal(native, plain, "program disagreement");
    assert.equal(plain, c.verdict, "disagreement with handwritten verdict");
}

function controls(cases: Case[], data: Record<string, unknown>) {
    function rejects(label: string, why: RegExp, test: () => unknown) {
        assert.throws(test, why);
        console.log("rejected", label, String(why));
    }
    const [good, bad, , counter] = cases;
    for (const c of cases) requireRawGrading(ordinaryArgs(c));
    rejects("missing raw grading", /missing --ignore-expect/, () =>
        requireRawGrading(ordinaryArgs(bad).filter(arg => arg !== "--ignore-expect")));
    rejects("missing case", /missing or reordered/, () => expectations({ ...data, cases: list(data.cases).slice(1) }));
    rejects("swapped expectation", /swapped expectation/, () => enumerate({ ...good, verdict: bad.verdict }));
    rejects("absent executable", /ENOENT/, () => invoke(join(process.cwd(), "absent-checker"), [], "."));
    rejects("timeout", /ETIMEDOUT/, () => invoke(process.execPath, ["-e", "setInterval(() => {}, 1000)"], ".", undefined, 100));
    const id = "0".repeat(64);
    const envelope = { schema_version: 1, model: bad.model, request_id: id, statement: "SourceStatementV11.Claim" };
    const safe = { accepted_safe: { scope: "full", duties, states: 2 } };
    const violation = { scope: "full", duties, failure: "false", slot: 0, trace: [0, 2].map(n => ({ k: 0, a: [n] })) };
    function reply(outcome: unknown, status = 1, extra = {}) {
        const payload = JSON.stringify({ ...envelope, outcome, ...extra });
        return { stdout: frame(Buffer.from(payload)), status, stderr: Buffer.alloc(0) };
    }
    const valid = reply({ accepted_violation: violation });
    assert.equal(compiled(bad, id, valid), "violation");
    rejects("refusal", /required case refused/, () => compiled(bad, id,
        reply({ refused: { kind: "unsupported", reason: "fixture" } }, 15)));
    rejects("unknown field", /unexpected fields/, () => compiled(bad, id, reply(safe, 0, { surplus: true })));
    rejects("exit", /compiled exit/, () => compiled(bad, id, { ...valid, status: 0 }));
    rejects("request", /request binding/, () => compiled(bad, "1".repeat(64), valid));
    rejects("duplicate", /duplicate field/, () => parse(Buffer.from('{"slot":1,"\\u0073lot":0}')));
    rejects("trailing frame", /framing/, () => compiled(bad, id,
        { ...valid, stdout: Buffer.concat([valid.stdout, valid.stdout]) }));
    for (const [label, field, reason] of [
        ["scope", { scope: "partial" }, /partial scope/],
        ["duties", { duties: ["step"] }, /wrong duties/],
        ["duty", { slot: 1 }, /compiled duty/],
        ["path", { trace: [{ k: 0, a: [0] }, { k: 0, a: [1] }] }, /invalid edge/],
    ] satisfies [string, Record<string, unknown>, RegExp][]) {
        rejects(label, reason, () => compiled(bad, id, reply({ accepted_violation: { ...violation, ...field } })));
    }
    const wrong = { version: 1, spec: bad.entry, model: bad.model, outcome: { kind: "ok" },
        distinct: 2, unchecked: [], trace: [] };
    rejects("unchecked", /unchecked duties/, () => ordinary(bad, { status: 0, stderr: Buffer.alloc(0),
        stdout: Buffer.from(JSON.stringify({ ...wrong, unchecked: ["deadlock"] })) }));
    const plain = ordinary(bad, { status: 0, stdout: Buffer.from(JSON.stringify(wrong)), stderr: Buffer.alloc(0) });
    const native = compiled(bad, id, reply(safe, 0));
    rejects("both wrongly safe", /handwritten verdict/, () => confirm(bad, plain, native));
    const direct = Array.from({ length: 1025 }, (_, i) => i);
    replay(counter, direct);
    replay(counter, [0, ...direct]);
    console.log("controls only, no checker comparison");
}

function prepare(c: Case, scratch: string, exporter: string, spock: string) {
    const cwd = join(scratch, c.id);
    mkdirSync(cwd);
    const paths = c.imported ? [c.entry, "step.spock"] : [c.entry];
    const files = paths.map(path => {
        const source = join(c.entry === "sets.spock" ? "ci/language_coverage" : here, path);
        let bytes = readFileSync(source);
        if (path === "step.spock" && c.id === "import_bad") {
            const changed = bytes.toString("utf8").replace("1 - n", "2 - n");
            assert.notEqual(changed, bytes.toString("utf8"));
            bytes = Buffer.from(changed);
        }
        writeFileSync(join(cwd, path), bytes, { flag: "wx", mode: 0o400 });
        return { path, bytes_sha256: sha(bytes), bytes_b64: bytes.toString("base64") };
    });
    const verify = () => {
        for (const file of files) assert.equal(sha(readFileSync(join(cwd, file.path))), file.bytes_sha256);
    };
    const exported = invoke(exporter, ["--inventory", c.entry], cwd);
    assert.equal(exported.status, 0);
    verify();
    const dump = parse(exported.stdout);
    assert(!Object.hasOwn(dump, "error"), String(dump.error));
    const facts: unknown = JSON.parse(JSON.stringify(dump, (k, v: unknown) => k === "span" ? undefined : v));
    graphFacts(c, facts, paths);
    if (c.imported) {
        assert.throws(() => graphFacts({ ...c, limit: 3 - c.limit }, facts, paths), /graph body advance/);
        console.log("rejected opposite import graph");
    }
    const { entry, model } = c;
    const graph = { entry, root: dump.root, files: dump.files, models: dump.models, lowered: {} };
    const pairs = files.map(f => [f.path, f.bytes_sha256]);
    const request_id = sha(JSON.stringify([1, entry, pairs, model, {}, Object.values(limits)]));
    console.log("graph checked", c.id, request_id, "graph sha256", sha(JSON.stringify(graph)));
    const request = { schema_version: 1, request_id, entry, files, model, graph, options: {}, limits };
    const args = ordinaryArgs(c);
    requireRawGrading(args);
    const run = invoke(spock, args, cwd);
    verify();
    console.log("ordinary report prefix", run.stdout.toString("utf8", 0, 400));
    const plain = ordinary(c, run);
    assert.equal(plain, c.verdict, "ordinary disagreement");
    assert.equal(run.status, c.ordinaryExit);
    if (plain === "violation") {
        // Keep the real report intact and change only its exit to the default graded mismatch.
        assert.throws(() => ordinary(c, { ...run, status: 1 }), /ordinary exit/);
        console.log("rejected ordinary exit 1", c.id);
    }
    console.log("ordinary checked", c.id, plain, "full", c.states, "states", c.first, "first failure",
        "report sha256", sha(run.stdout));
    return { c, cwd, request, plain, verify };
}

// Scope on ordinary Spock is implicit. Bind its IR to the same immutable
// source and resolve the declaration positions on the exported surface tree.
// These fixtures only extend with fresh keys, never replace inherited settings.
const sources = {
    cuts: "ci/language_pairs/last/cuts.spock",
    constrained: "formal/experimental/f0/frontend/v11/controls/constrained.spock",
    ordered: join(here, "ordered.spock"),
    mc: "spock/specs/find_highest.spock",
    telemetry: "spock/examples/protocol_frames.spock",
    fifo: "spock/specs/fifo.spock",
    river: "spock/specs/missionaries_and_cannibals.spock",
};
const groups = {
    cuts: ["state_cut_ok", "state_cut_bad", "step_cut_ok", "step_cut_bad"],
    boundary: ["good", "cut_off", "masked_deadlock", "hidden_start", "ordered"],
    corpus: ["mc", "bounded_telemetry", "three_messages", "three_each"],
};
function filteredCases(value: unknown) {
    const rows = list(value).map(x => obj(x));
    assert.deepEqual(rows.map(r => r.model), Object.values(groups).flat(), "filtered case inventory");
    return rows.map(r => {
        const source = text(r.source);
        const file = text(obj(sources)[source]);
        const filters = list(r.filters).map(x => {
            const [key, position, method] = list(x);
            assert(key === "constraints" || key === "step_constraints");
            return { key, position: nat(position), method: text(method) };
        });
        assert(filters.length > 0);
        const invariants = list(r.invariants).map(text);
        const range = r.range === true ? ["range"] : [];
        const slots = invariants.map((_, i) => ["invariant", range.length + i]);
        const duties = ["step", ...range, ...slots, "deadlock"];
        const model = text(r.model);
        const entry = file.slice(file.lastIndexOf("/") + 1);
        return { model, entry, file, source, filters, invariants, duties, outcome: obj(r.outcome),
            exit: nat(r.exit), states: nat(r.states) };
    });
}
type FilterCase = ReturnType<typeof filteredCases>[number];

function ordinaryScope(c: FilterCase, ir: Record<string, unknown>, dump: Record<string, unknown>) {
    const model = obj(ir.model);
    assert.equal(model.name, c.model);
    const functions = list(ir.fns);
    const methods = (key: string) => list(model[key]).map(id => text(obj(functions[nat(id)]).name));
    assert.deepEqual(methods("invariants"), c.invariants.map(m => "State::" + m));
    assert.equal(model.deadlock, true);
    for (const k of ["properties", "step_properties", "fairness", "symmetry"]) assert.deepEqual(model[k], []);
    assert.equal(model.view, null);
    assert.equal(model.terminal, undefined);
    assert.deepEqual(model.refinements ?? [], []);

    const file = obj(single(list(dump.files)));
    assert.equal(file.path, c.entry);
    const models = variants(list(obj(file.ast).items), "Model");
    const child = named(models, c.model);
    const entries = list(child.entries).slice();
    if (child.base !== null) {
        const parent = named(models, ident(child.base));
        assert.equal(parent.base, null);
        entries.unshift(...list(parent.entries));
    }
    const keys = new Set<string>();
    const filters = entries.flatMap((item, position) => {
        const setting = obj(item).Set;
        if (!setting) return [];
        const key = ident(obj(setting).key);
        assert(!keys.has(key), "unexpected setting override");
        keys.add(key);
        if (key !== "constraints" && key !== "step_constraints") return [];
        const seq = list(obj(obj(obj(setting).value).kind).Seq);
        return seq.map(x => {
            const path = obj(obj(obj(x).kind).Path);
            const segments = list(path.segments).map(ident);
            assert.equal(segments.length, 2);
            assert.equal(segments[0], "State");
            return { key, position, method: segments[1] };
        });
    });
    assert.deepEqual(filters, c.filters, "source filter positions");
    for (const k of ["constraints", "step_constraints"]) {
        assert.deepEqual(methods(k), filters.filter(f => f.key === k).map(f => "State::" + f.method),
            "ordinary IR filter binding " + k);
    }
    return { kind: "full_constrained", filters };
}

function fieldsOf(x: unknown, arity: number, tag = 0) {
    const con = obj(x, ["k", "a"]);
    assert.equal(con.k, tag);
    const fields = list(con.a);
    assert.equal(fields.length, arity);
    return fields;
}

const banks = ["East", "West"];
const people = ["m1", "m2", "m3", "c1", "c2", "c3"];
function atom(x: unknown, names: string[]) {
    const i = nat(obj(x).k);
    fieldsOf(x, 0, i);
    return text(names[i]);
}
function riverState(x: unknown, native: boolean) {
    const state = native ? fieldsOf(x, 2) : obj(x, ["bank_of_boat", "who_is_on_bank"]);
    const [boat, map] = Array.isArray(state) ? state : [state.bank_of_boat, state.who_is_on_bank];
    const side = banks.indexOf(native ? atom(boat, banks) : text(boat));
    assert(side >= 0);
    const locations = list(map).map((item, i) => {
        const pair = native ? fieldsOf(item, 2) : list(item);
        assert.equal(pair.length, 2);
        assert.equal(native ? atom(pair[0], banks) : text(pair[0]), banks[i]);
        const occupants = list(pair[1]).map(p => native ? atom(p, people) : text(p));
        const missionaries = occupants.filter(p => p.startsWith("m")).length;
        assert(!missionaries || missionaries * 2 >= occupants.length, "unsafe bank");
        return occupants;
    });
    assert.equal(locations.length, 2);
    assert.deepEqual(locations.flat().sort(), people.toSorted(), "population");
    assert(locations[0].length <= 6, "capacity");
    return { side, locations };
}

function replayRiver(trace: unknown[], native: boolean) {
    const states = trace.map(x => riverState(native ? x : obj(x).state, native));
    assert.equal(states[0].side, 0);
    assert.equal(states[0].locations[0].length, 6);
    for (let i = 1; i < states.length; i++) {
        const before = states[i - 1], after = states[i];
        assert(before.locations[0].length > 0, "continued past solution");
        assert.equal(after.side, 1 - before.side);
        const old = before.locations[before.side], left = after.locations[before.side];
        assert(left.every(p => old.includes(p)), "passenger on wrong bank");
        assert([1, 2].includes(old.length - left.length), "boat size");
        if (!native) {
            const passengers = old.filter(p => !left.includes(p));
            assert.deepEqual(obj(trace[i]).args, [passengers, banks[before.side]], "cross arguments");
        }
    }
    assert.equal(states.at(-1)?.locations[0].length, 0, "solution must fail");
}

function replayFiltered(c: FilterCase, trace: unknown[], native: boolean) {
    assert(trace.length > 0 && trace.length <= limits.max_states && trace.length - 1 <= limits.max_steps);
    if (c.source === "river") return replayRiver(trace, native);
    const field = c.source === "cuts" ? "n" : "x";
    const values = trace.map(x => nat(native ? fieldsOf(x, 1)[0] : obj(obj(x).state, [field])[field]));
    if (c.model === "hidden_start") {
        assert(!native);
        assert.deepEqual(values, [9], "excluded initial failure");
        return;
    }
    assert.equal(values[0], 0, "filtered start");
    for (let i = 1; i < values.length; i++) {
        const n = values[i - 1], after = values[i];
        assert(n < 2 && after === n + 1, "invalid raw edge");
        assert(after <= 2, "excluded edge");
    }
    // Both wide cuts admit 0, 1, 2. At 2 small is false. For stop the
    // invariant holds but the sole raw action requires x < 2.
    assert.equal(values.at(-1), 2, "wrong failure endpoint");
}

function ordinaryFiltered(c: FilterCase, run: Run) {
    const r = ordinaryReport(c, run);
    assert.deepEqual(r.outcome, c.outcome, "ordinary outcome");
    assert.equal(run.status, c.exit);
    const trace = list(r.trace);
    if (c.outcome.kind === "ok") {
        assert.deepEqual(trace, []);
        return null;
    }
    const action = c.source === "river" ? "cross" : c.model === "masked_deadlock" ? "stop" : "next";
    trace.forEach((x, i) => {
        const step = obj(x, ["action", "args", "state"]);
        assert.equal(step.action, i ? "State::" + action : null);
        if (!i || c.source !== "river") assert.deepEqual(step.args, []);
    });
    replayFiltered(c, trace, false);
    if (c.outcome.kind === "deadlock") return { failure: "deadlock", slot: null };
    assert.equal(c.outcome.kind, "invariant");
    const index = single(c.invariants.flatMap((m, i) => "State::" + m === c.outcome.name ? [i] : []));
    return { failure: "false", slot: nat(index) + Number(c.duties.includes("range")) };
}

function compareFiltered(c: FilterCase, id: string, run: Run, scope: ReturnType<typeof ordinaryScope>,
    failure: ReturnType<typeof ordinaryFiltered>) {
    const outcome = envelope(c, id, run, 2);
    // Ordinary checks the raw 9 even though small excludes it. Such an
    // endpoint cannot witness an admitted path. No verdict is allowed.
    if (c.model === "hidden_start") {
        assert.deepEqual(failure, { failure: "false", slot: 0 });
        assert.deepEqual(outcome, { refused: { kind: "unsupported", reason: "excluded failure" } });
        assert.equal(run.status, 15);
        return;
    }
    const tag = failure ? "accepted_violation" : "accepted_safe";
    assert.deepEqual(Object.keys(outcome), [tag], "filtered verdict disagreement");
    assert.equal(run.status, failure ? 1 : 0);
    assert.equal(run.stderr.length, 0);
    const result = obj(outcome[tag], failure ? ["scope", "duties", "trace", "failure", "slot"]
        : ["scope", "duties", "states"]);
    assert.deepEqual(result.scope, scope, "ordered filter scope");
    assert.deepEqual(result.duties, c.duties, "physical duties");
    if (!failure) {
        assert.equal(result.states, c.states, "admitted states");
    } else {
        assert.deepEqual({ failure: result.failure, slot: result.slot }, failure, "filtered failure slot");
        replayFiltered(c, list(result.trace), true);
    }
}

function filterControls(c: FilterCase, id: string, run: Run, scope: ReturnType<typeof ordinaryScope>) {
    const [a, b, d] = scope.filters;
    const reply = parse(run.stdout.subarray(4), true);
    const result = obj(obj(reply.outcome).accepted_safe);
    // Mutate the real framed reply, preserving its answer, ID, duties and exit.
    function reject(label: string, replacement: unknown) {
        const stdout = frame(Buffer.from(JSON.stringify({ ...reply, outcome: {
            accepted_safe: { ...result, scope: replacement },
        } })));
        assert.throws(() => compareFiltered(c, id, { ...run, stdout }, scope, null), /ordered filter scope/);
        console.log("rejected", label);
    }
    reject("full without filters", "full");
    reject("removed filter", { ...scope, filters: [a, b] });
    reject("swapped step filters", { ...scope, filters: [a, d, b] });
    reject("same-answer replacement", { ...scope, filters: [a, b, { ...d, method: b.method }] });
    reject("wrong step position", { ...scope, filters: [a, b, { ...d, position: a.position }] });
}

function filtered(c: FilterCase, scratch: string, spock: string, exporter: string, checker: string) {
    const { entry, model } = c;
    const cwd = join(scratch, model);
    mkdirSync(cwd);
    let bytes = readFileSync(c.file);
    if (c.source === "river") {
        bytes = Buffer.from(bytes.toString("utf8")
            .replace("impl State {", "impl State {\n fn capacity(self) -> Bool { self.who_is_on_bank[East].len() <= 6 }")
            .replace("model three_each {", "model three_each {\n constraints = [State::capacity];"));
    }
    const path = join(cwd, entry);
    writeFileSync(path, bytes, { flag: "wx", mode: 0o400 });
    const exported = invoke(exporter, ["--inventory", entry], cwd);
    assert.equal(exported.status, 0);
    const dump = parse(exported.stdout);
    assert.equal(dump.entry, entry);
    assert.equal(dump.root, ".");
    assert.equal(obj(dump.lowered)[model], null);
    const args = ordinaryArgs(c);
    requireRawGrading(args);
    const ir = invoke(spock, [...args.filter(a => a !== "--json"), "--ir-json", "model.ir"], cwd);
    assert.equal(ir.status, 0);
    const scope = ordinaryScope(c, parse(readFileSync(join(cwd, "model.ir"))), dump);
    const ordinaryRun = invoke(spock, args, cwd);
    assert.deepEqual(readFileSync(path), bytes);
    const graph = { entry, root: dump.root, files: dump.files, models: dump.models, lowered: {} };
    const files = [{ path: entry, bytes_sha256: sha(bytes), bytes_b64: bytes.toString("base64") }];
    const request_id = sha(JSON.stringify([2, entry, [[entry, sha(bytes)]], model, {}, Object.values(limits)]));
    const request = { schema_version: 2, request_id, entry, files, model, graph, options: {}, limits };
    const run = invoke(checker, [], cwd, frame(Buffer.from(JSON.stringify(request))));
    try {
        assert.deepEqual(readFileSync(path), bytes);
        const failure = ordinaryFiltered(c, ordinaryRun);
        compareFiltered(c, request_id, run, scope, failure);
        console.log(model === "hidden_start" ? "excluded start refusal" : "compared", model,
            JSON.stringify(scope), JSON.stringify(failure ?? "safe"), "ordinary/native sha256",
            sha(ordinaryRun.stdout), sha(run.stdout));
        if (model === "hidden_start") {
            console.log("excluded raw failure", ordinaryRun.stdout.toString(), run.stdout.subarray(4).toString());
        }
        if (model === "ordered") filterControls(c, request_id, run, scope);
        if (model === "masked_deadlock") {
            const reply = parse(run.stdout.subarray(4), true);
            const result = obj(obj(reply.outcome).accepted_violation);
            result.failure = "false";
            result.slot = 0;
            const stdout = frame(Buffer.from(JSON.stringify(reply)));
            assert.throws(() => compareFiltered(c, request_id, { ...run, stdout }, scope, failure),
                /filtered failure slot/);
            console.log("rejected another named duty");
        }
    } catch (error) {
        for (const [label, r] of [["ordinary", ordinaryRun], ["compiled", run]] satisfies [string, Run][]) {
            console.error(model, label, r.status, "stdout/stderr base64", r.stdout.toString("base64"),
                r.stderr.toString("base64"));
        }
        throw error;
    }
}

function main() {
    const { filtered: extra, ...data } = parse(readFileSync(join(here, "expected.json")), true);
    const cases = expectations(data);
    cases.forEach(enumerate);
    const rows = filteredCases(extra);
    const [scratch, spock, exporter, checker, group] = process.argv.slice(2);
    if (scratch === "--controls" && process.argv.length === 3) return controls(cases, data);
    assert(scratch && spock && exporter && process.argv.length === 7, "expected scratch, Spock, exporter and checker");
    for (const bin of [spock, exporter]) console.log(bin, "sha256", sha(readFileSync(bin)));
    if (group !== "plain") {
        const selected = list(obj(groups)[group]).map(text);
        assert(checker, "missing compiled checker path");
        const binary = resolve(checker);
        const digest = sha(readFileSync(binary));
        assert.notEqual(digest, sha(readFileSync(spock)));
        for (const model of selected) {
            const c = rows.find(r => r.model === model);
            assert(c);
            filtered(c, scratch, resolve(spock), resolve(exporter), binary);
            assert.equal(sha(readFileSync(binary)), digest, "checker changed");
        }
        console.log("CHECKED", group, selected.length, digest);
        return;
    }
    const prepared = cases.map(c => {
        console.log(new Date().toISOString(), "preparing", c.id);
        return prepare(c, scratch, resolve(exporter), resolve(spock));
    });
    const [a, b] = prepared.filter(p => p.c.imported).map(p => p.request);
    assert.deepEqual(a.files[0], b.files[0]);
    assert.notEqual(a.files[1].bytes_sha256, b.files[1].bytes_sha256);
    assert.notEqual(a.request_id, b.request_id);
    console.log("ordinary and graph checks complete", prepared.length);
    assert(checker, "missing compiled checker path");
    const binary = resolve(checker);
    const digest = sha(readFileSync(binary));
    assert.notEqual(digest, sha(readFileSync(spock)), "ordinary Spock supplied as checker");
    console.log("compiled sha256", digest);
    for (const { c, cwd, request, plain, verify } of prepared) {
        verify();
        assert.equal(sha(readFileSync(binary)), digest, "checker changed");
        const run = invoke(binary, [], cwd, frame(Buffer.from(JSON.stringify(request))));
        verify();
        assert.equal(sha(readFileSync(binary)), digest, "checker changed");
        const native = compiled(c, request.request_id, run);
        confirm(c, plain, native);
        assert.equal(run.status, c.compiledExit);
        console.log("compared", c.id, native, "reply sha256", sha(run.stdout));
    }
    console.log("COMPARED", prepared.length);
}

try {
    main();
} catch (error) {
    console.error("NOT COMPARED", error);
    process.exitCode = 2;
}
