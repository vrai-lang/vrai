// The recipe exposes the existing differential's typed parsers, graph checks
// and witness replayers as a private module. No native output is a reference.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { copyFileSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import {
    obj, list, nat, text, single, sha, parse, invoke, frame, named, variants, fieldsOf,
    expectations, filteredCases, ordinaryArgs, enumerate, prepare, compiled, confirm,
    ordinaryScope, ordinaryFiltered, compareFiltered, type Run, type FilterCase,
} from "./baseline.ts";

class Incomplete extends Error {}
function requireAll(condition: boolean, message: string) {
    if (!condition) throw new Incomplete(message);
}
process.on("uncaughtException", error => {
    const incomplete = error instanceof Incomplete ||
        (error instanceof Error && "code" in error && ["ENOENT","EACCES","ETIMEDOUT","ENOSPC","ENOTDIR","EISDIR"].includes(String(error.code)));
    console.error(incomplete ? "INCOMPLETE:" : "REJECTED:", error);
    process.exitCode = incomplete ? 2 : 1;
});
const [scratch, ordinary, exporter, mode, packageDir, spockPin, checkerPin, revision, version] =
    process.argv.slice(2);
const rustFixture = mode === "rust-fixtures";
const live = mode === "installed" || rustFixture;
// Only the test ELF knows this file. Supply a wire reply, never CLI output.
function supply(reply: unknown, exit: number) {
    if (rustFixture) writeFileSync(join(scratch,"response"),
        Buffer.concat([Buffer.of(exit),frame(Buffer.from(JSON.stringify(reply)))]));
}
requireAll(live || mode === "fixtures","missing comparison mode");
const answers = { text: new Set<string>(), plain: new Set<string>(), filtered: new Set<string>() };
const refusals = new Set<string>();
let completed = 0;
const home = "ci/proof_integrity/installed";
const oracle = parse(readFileSync(join(home, "oracle.json")), true);
assert.equal(oracle.schema, 1);
const trust = text(oracle.trust);
const policy = [100000, 100000, 67108864, 30000];
const statement = "SourceStatementV11.Claim";
const basic = ["step", ["invariant", 0], "deadlock"];
const bin = join(scratch, "bin");
mkdirSync(bin);
const cli = join(bin, "spock");
const checker = join(bin, "vrai-checker");
const build = live ? { version, revision, checker_sha256: checkerPin }
    : { version: "stand-in", revision: "fixture", checker_sha256: sha("fixture") };
if (live) {
    requireAll(Boolean(packageDir && spockPin && checkerPin && version && revision),"release pins required");
    assert.equal(new Set([sha(readFileSync(ordinary)),spockPin,checkerPin]).size,3,"distinct binaries");
    assert.match(revision, /^[a-f0-9]{40}$/);
    assert(version);
    for (const [name, pin] of [["spock", spockPin], ["vrai-checker", checkerPin]]) {
        const path = join(bin, name);
        copyFileSync(join(packageDir, name), path);
        const bytes = readFileSync(path);
        assert.equal(sha(bytes), pin, name + " pin");
        console.log("package", name, pin, "bytes", bytes.length);
    }
}
console.log("ordinary", sha(readFileSync(ordinary)), "exporter", sha(readFileSync(exporter)));
const control = (name: string, fn: () => void, why: RegExp) => {
    assert.throws(fn, why, name);
    console.log("PASS rejected", name);
};
function filesAt(cwd: string, paths: string[]) {
    return paths.map(p => [p, sha(readFileSync(join(cwd, p)))]);
}
function request(cwd: string, entry: string, model: string, graph: unknown, schema: number) {
    const paths = list(obj(graph).files).map(f => text(obj(f).path));
    assert.equal(paths[0], entry);
    const files = filesAt(cwd, paths);
    const graphDigest = sha(JSON.stringify(graph));
    const id = sha(JSON.stringify([schema, entry, files, model, {}, policy, graphDigest]));
    const verify = () => assert.deepEqual(filesAt(cwd, paths), files, "source changed");
    return { cwd, entry, model, id, schema, verify };
}
type Input = ReturnType<typeof request>;
function stage(name: string, entry: string, bytes: Buffer) {
    const cwd = join(scratch, name);
    mkdirSync(cwd);
    writeFileSync(join(cwd, entry), bytes, { flag: "wx", mode: 0o400 });
    return cwd;
}
function inventory(cwd: string, entry: string, model: string, schema: number) {
    const exported = invoke(exporter, ["--inventory", entry], cwd);
    assert.equal(exported.status, 0);
    const dump = parse(exported.stdout);
    assert.equal(dump.entry, entry);
    assert.equal(dump.root, ".");
    assert.equal(obj(dump.lowered)[model], null);
    // serde_json's default map order is lexical for these ASCII graph keys.
    const graph = { entry, files: dump.files, lowered: {}, models: dump.models, root: dump.root };
    return { dump, input: request(cwd, entry, model, graph, schema) };
}

// Only the two copied binaries, fresh case directory and model arguments reach
// the installed process. The test harness and timing utility run outside it.
type Invocation = "normal" | "text" | "missing model" | "override";
function command(entry: string, model: string, invocation: Invocation) {
    const args = ["experimental-compiled",entry];
    if (invocation !== "missing model") args.push("--model",model);
    if (invocation !== "text") args.push("--json");
    if (invocation === "override") args.push("--checker-sha256","0".repeat(64));
    return args;
}
function execute(cwd: string, entry: string, model: string, phase: string,
    invocation: Invocation, executable: string): Run {
    assert(live);
    const output = join(scratch, "time");
    rmSync(output,{ force: true });
    const start = performance.now();
    const args = command(entry,model,invocation);
    const p = spawnSync(rustFixture ? executable : "/usr/bin/time", rustFixture ? args :
        ["-f", "%M", "-o", output, executable, ...args], {
        cwd, env: { PATH: "", HOME: cwd, LC_ALL: "C" }, timeout: 45000,
        killSignal: "SIGKILL", maxBuffer: 64 << 20,
    });
    const ms = performance.now() - start;
    if (p.error) throw p.error;
    if (p.status === null || p.status === 126 || p.status === 127) throw new Incomplete("installed process unavailable");
    const rss = rustFixture ? undefined : Number(readFileSync(output, "utf8").trim().split("\n").at(-1));
    if (!rustFixture) assert(nat(rss) > 0);
    console.log(JSON.stringify({ entry, model, phase, invocation, executable, ms, peakKiB: rss, stdoutBytes: p.stdout.length,
        exit: p.status, sha256: sha(p.stdout), diagnostic: p.stderr.toString() }));
    return { status: p.status, stdout: p.stdout, stderr: p.stderr };
}
// Separate process at the shipping interface, deliberately untrusted. Only
// this fixture gets canned output. Installed children have no stdin payload.
function standIn(cwd: string, entry: string, model: string, fixture: Run, invocation: Invocation = "normal"): Run {
    const args = command(entry,model,invocation);
    const p = spawnSync(process.execPath, ["--input-type=module","-e", fixtureScript, ...args], {
        cwd, env: { PATH: "", HOME: cwd }, timeout: 5000, maxBuffer: 64 << 20,
        input: JSON.stringify({ entry, model, invocation, code: fixture.status, out: fixture.stdout.toString("base64"),
            err: fixture.stderr.toString("base64") }),
    });
    if (p.error) throw p.error;
    assert(p.status !== null);
    assert.equal(p.status,fixture.status);
    assert.deepEqual(p.stdout,fixture.stdout);
    assert.deepEqual(p.stderr,fixture.stderr);
    return { status: p.status, stdout: p.stdout, stderr: p.stderr };
}
const fixtureScript = `import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
const f = JSON.parse(readFileSync(0,"utf8"));
const normal = ["experimental-compiled",f.entry,"--model",f.model,"--json"];
const expected = f.invocation === "override" ? [...normal,"--checker-sha256","0".repeat(64)]
    : f.invocation === "text" ? normal.slice(0,-1)
    : f.invocation === "missing model" ? ["experimental-compiled",f.entry,"--json"] : normal;
assert.deepEqual(process.argv.slice(1),expected);
readFileSync(f.entry);
process.stdout.write(Buffer.from(f.out,"base64"));
process.stderr.write(Buffer.from(f.err,"base64"));
process.exitCode = f.code;`;
function observe(cwd: string, entry: string, model: string, fixture: Run, check: (r: Run) => void,
    invocation: Invocation = "normal", executable = cli) {
    const phases = !live ? ["stand-in"] : rustFixture ? ["rust-fixture"] :
        invocation === "text" ? ["text"] : ["cold", "warm1", "warm2", "warm3"];
    for (const phase of phases) {
        const r = live ? execute(cwd,entry,model,phase,invocation,executable)
            : standIn(cwd,entry,model,fixture,invocation);
        try { check(r); } catch (err) {
            console.error("MISMATCH", model, r.status, r.stdout.toString(), r.stderr.toString());
            throw err;
        }
    }
    completed++;
}
type Expected = { scope: unknown, duties: unknown[], safe: boolean };
const jsonRun = (value: unknown, status: number): Run => ({
    stdout: Buffer.from(JSON.stringify(value) + "\n"), status, stderr: Buffer.alloc(0),
});
function sample(c: Input, e: Expected, fields: Record<string, unknown>) {
    const { scope, duties, safe } = e;
    const exit = safe ? 0 : 1;
    const coverage = { build, experimental: true, unsigned: true, trust, schema_version: 1,
        request_id: c.id, model: c.model, scope, duties, verdict: safe ? "safe" : "violation", exit };
    const data = { scope, duties, ...fields };
    const outcome = safe ? { accepted_safe: data } : { accepted_violation: data };
    const reply = { schema_version: c.schema, request_id: c.id, model: c.model, statement, outcome };
    return { coverage, reply };
}
function validate(c: Input, e: Expected, r: Run) {
    assert.equal(r.status, e.safe ? 0 : 1, "installed exit");
    assert.equal(r.stderr.length, 0, "diagnostic with verdict");
    assert.match(r.stdout.toString(), /^[^\r\n]+\n$/, "single record");
    const json = obj(parse(r.stdout, true), ["coverage", "reply"]);
    const coverage = obj(json.coverage, ["build","experimental","unsigned","trust","schema_version",
        "request_id","model","scope","duties","verdict","exit"]);
    assert.deepEqual(coverage.build, build, "build identity");
    assert.equal(coverage.experimental, true,"experimental marker");
    assert.equal(coverage.unsigned, true,"unsigned marker");
    assert.equal(coverage.trust, trust, "trust label");
    assert.equal(coverage.schema_version, 1,"coverage schema");
    assert.equal(coverage.exit, r.status,"coverage exit");
    assert.equal(coverage.verdict, e.safe ? "safe" : "violation","coverage verdict");
    const reply = obj(json.reply, ["schema_version","request_id","model","statement","outcome"]);
    assert.equal(reply.schema_version, c.schema,"reply schema");
    assert.equal(reply.statement, statement,"wrong statement");
    for (const part of [coverage, reply]) {
        assert.equal(part.request_id, c.id, "request identity");
        assert.equal(part.model, c.model, "model identity");
    }
    const key = e.safe ? "accepted_safe" : "accepted_violation";
    const answer = obj(obj(reply.outcome, [key])[key], e.safe ? ["states","scope","duties"]
        : ["scope","duties","trace","slot","failure"]);
    for (const part of [coverage, answer]) {
        assert.deepEqual(part.scope, e.scope, "wrong scope");
        assert.deepEqual(part.duties, e.duties, "wrong duties");
    }
    if (e.safe) assert(nat(answer.states) > 0 && nat(answer.states) <= policy[0], "empty cover");
    else assert(list(answer.trace).length > 0 && list(answer.trace).length <= policy[0], "empty witness");
    if (live) console.log("delivered bytes", c.model, JSON.stringify({
        reply: Buffer.byteLength(JSON.stringify(reply)),
        witness: e.safe ? 0 : Buffer.byteLength(JSON.stringify(answer.trace)),
        internalProposal: "not exposed",
    }));
    // Preserve the validated ID and witness. Reframe for the existing replayers.
    return { status: r.status, stdout: frame(Buffer.from(JSON.stringify(reply))), stderr: r.stderr };
}
// The last line is a second human-readable verdict. Check it against the
// validated embedded reply, including the actual witness length and slot.
function textSummary(c: Input, reply: Record<string, unknown>, safe: boolean) {
    const result = obj(obj(reply.outcome)[safe ? "accepted_safe" : "accepted_violation"]);
    const slot = result.slot == null ? "" : ", slot " + nat(result.slot);
    const detail = safe ? nat(result.states) + " states"
        : text(result.failure) + slot + ", " + list(result.trace).length + " trace states";
    return "compiled checker: " + (safe ? "safe" : "violation") + " for " + c.model +
        " (exit " + (safe ? 0 : 1) + ") " + detail;
}
function textAnswer(c: Input, example: ReturnType<typeof sample>, check: (r: Run) => void) {
    const { coverage, reply } = example;
    const safe = coverage.exit === 0;
    const lines = [
        "experimental=true unsigned=true",
        "scope " + JSON.stringify(coverage.scope),
        "duties " + JSON.stringify(coverage.duties),
        "Spock " + build.version + " (" + build.revision + ") checker SHA-256 " + build.checker_sha256,
        "coverage schema 1 reply schema " + c.schema + " request " + c.id,
        trust,
        "reply " + JSON.stringify(reply),
        textSummary(c,reply,safe),
        "",
    ];
    const render = (rows: string[]) => ({
        stdout: Buffer.from(rows.join("\n")), status: coverage.exit, stderr: Buffer.alloc(0),
    });
    const validateText = (r: Run) => {
        const rows = new TextDecoder("utf-8",{ fatal: true }).decode(r.stdout).split("\n");
        assert.equal(rows.length, lines.length, "single text record");
        for (const i of [0,2,3,4,5,8]) assert.equal(rows[i],lines[i],"text header or terminator");
        assert(rows[1].startsWith("scope ") && rows[6].startsWith("reply "), "text labels");
        // Object key order can differ between Rust's scope and the wire.
        const scope = parse(Buffer.from('{"scope":' + rows[1].slice(6) + '}'),true);
        assert.deepEqual(scope, { scope: coverage.scope }, "text scope");
        const embedded = parse(Buffer.from(rows[6].slice(6)),true);
        check({ ...r, stdout: jsonRun({ coverage, reply: embedded },r.status).stdout });
        assert.equal(rows[7],textSummary(c,embedded,safe),"text verdict");
    };
    observe(c.cwd,c.entry,c.model,render(lines),validateText,"text");
    const changed = (i: number, line: string) => validateText(render(lines.with(i,line)));
    control("wrong text verdict", () => changed(7,lines[7].replace(coverage.verdict,safe ? "violation" : "safe")), /text verdict/);
    control("wrong text scope", () => changed(1,'scope "partial"'), /text scope/);
    control("foreign text reply", () => changed(6,lines[6].replace(c.id,sha("foreign"))), /request identity/);
    control("two text verdicts", () => changed(7,lines[7] + "\n" + lines[7]), /single text record/);
    if (lines[7].includes("slot 1,")) {
        control("unshifted text slot", () => changed(7,lines[7].replace("slot 1,", "slot 0,")), /text verdict/);
    }
    answers.text.add(c.id);
}
function answer(c: Input, e: Expected, fields: Record<string, unknown>, replay: (r: Run) => void) {
    const example = sample(c, e, fields);
    const check = (r: Run) => replay(validate(c, e, r));
    const fixture = jsonRun(example, e.safe ? 0 : 1);
    c.verify();
    supply(example.reply,fixture.status);
    observe(c.cwd, c.entry, c.model, fixture, check);
    c.verify();
    textAnswer(c,example,check);
    c.verify();
    (c.schema === 1 ? answers.plain : answers.filtered).add(c.id);
    console.log(mode, c.model, c.id, example.coverage.verdict, JSON.stringify(e.scope));
    // Every outcome on both routes passes through the same command boundary.
    // Mutate each copy alone as well as self-consistent pairs.
    const via = (r: Run) => check(standIn(c.cwd,c.entry,c.model,r));
    const patch = (fields: object) => via(jsonRun({ ...example, reply: { ...example.reply, ...fields } },
        fixture.status));
    control("reply schema", () => patch({ schema_version: 3 - c.schema }), /reply schema/);
    control("statement", () => patch({ statement: "Other.Claim" }), /wrong statement/);
    control("reply request", () => patch({ request_id: sha("foreign") }), /request identity/);
    control("reply model", () => patch({ model: "foreign" }), /model identity/);
    control("coverage request", () => via(jsonRun({ ...example, coverage: { ...example.coverage,
        request_id: sha("foreign") } },fixture.status)), /request identity/);
    control("coverage model", () => via(jsonRun({ ...example, coverage: { ...example.coverage,
        model: "foreign" } },fixture.status)), /model identity/);
    control("rebound grade", () => via({ ...fixture, status: 1 - fixture.status }), /installed exit/);
    if (e.safe) {
        const zero = sample(c,e,{ states: 0 });
        control("wrong safe obligations", () => via(jsonRun(sample(c, { ...e, duties: e.duties.slice(1) }, fields),0)), /wrong duties/);
        control("empty cover", () => via(jsonRun(zero,0)), /empty cover/);
    } else {
        const skip = sample(c,e,{ ...fields, trace: [] });
        control("absent violation", () => via(jsonRun(skip,1)), /empty witness/);
    }
    return { example, check: via, fixture };
}
function diagnostic(r: Run, status: number, kind: string, reason: string) {
    assert.equal(r.stdout.length, 0, "verdict record on refusal");
    assert.equal(r.status, status, "diagnostic exit");
    assert.equal(r.stderr.toString(),"refused (" + kind + "): " + reason + "\n",
        "unexpected diagnostic");
}
function refused(input: Input, kind: string, reason: string) {
    const {cwd,entry,model} = input;
    supply({ schema_version: input.schema, request_id: input.id, model, statement,
        outcome: { refused: { kind, reason } } },15);
    const r = { status: 15, stdout: Buffer.alloc(0), stderr: Buffer.from("refused (" + kind + "): " + reason + "\n") };
    const check = (x: Run) => diagnostic(x, 15, kind, reason);
    observe(cwd, entry, model, r, check);
    refusals.add(model);
    console.log(mode, model, 15, kind, reason, "NO CREDIT");
    const via = (x: Run) => check(standIn(cwd,entry,model,x));
    control("refusal graded as success", () => via({ ...r, status: 0 }), /diagnostic exit/);
    control("unexpected prefix", () => via({ ...r, stderr: Buffer.from("experimental-compiled: " + r.stderr) }), /unexpected diagnostic/);
    control("old refusal format", () => via({ ...r, stderr: Buffer.from(kind + ": " + reason + "\n") }), /diagnostic/);
    return { r, check: via };
}

// Hand-derived surface facts. The only changing token is the left operand
// of subtraction in mirror.spock. Check the call site as well as its target.
function mirrorGraph(dump: Record<string, unknown>, sum: number) {
    const clean = obj(JSON.parse(JSON.stringify(dump, (k,v: unknown) => k === "span" ? undefined : v)));
    const items = list(clean.files).map(f => list(obj(obj(f).ast).items));
    assert.deepEqual(list(clean.files).map(f => [obj(f).path,obj(f).module]),
        [["independent.spock","independent"],["mirror.spock","mirror"]]);
    assert.deepEqual(clean.models, ["dial"]);
    assert.deepEqual(clean.inventory, [{ model: "dial", invariant: ["Dial::within"],
        step_property: [], temporal: [], refinement: [], fairness: 0 }]);
    const id = (text: string) => ({ text });
    const path = (...parts: string[]) => ({ segments: parts.map(id) });
    const ref = (...parts: string[]) => ({ kind: { Path: path(...parts) } });
    const int = (Int: number) => ({ kind: { Int } });
    const ty = (name: string) => ({ kind: { Path: [path(name), []] } });
    const mark = { kind: { Field: { base: { kind: "SelfValue" }, field: id("mark") } } };
    const dial = (x: unknown) => ({ kind: { Struct: { path: path("Dial"), type_args: [],
        base: null, fields: [[id("mark"), x]] } } });
    const body = (tail: unknown) => ({ stmts: [], tail });
    const setting = (key: string, value: unknown) => ({ Set: { key: id(key), value } });
    const [entry, imported] = items;
    assert.deepEqual(variants(entry, "Use"), [{ module: { dirs: [], file: id("mirror") },
        alias: null, imports: "Path", givens: [] }]);
    assert.deepEqual(named(variants(entry,"Struct"),"Dial").fields, [{ name: id("mark"), ty: ty("Int") }]);
    const model = named(variants(entry, "Model"), "dial");
    assert.equal(model.base, null);
    assert.deepEqual(model.entries, [setting("init", ref("Dial","begin")), setting("next", ref("Dial","turn")),
        setting("invariants", { kind: { Seq: [ref("Dial","within")] } })]);
    const impl = obj(single(variants(entry, "Impl")));
    assert.deepEqual(impl.ty, id("Dial"));
    const methods = list(impl.items);
    assert.deepEqual(named(methods,"begin").body, body(dial(int(1))));
    assert.deepEqual(named(methods,"turn").body, body(dial({ kind: {
        Call: { callee: ref("mirror","reflect"), args: [{ name: null, value: mark }] } } })));
    assert.deepEqual(named(methods,"within").body,
        body({ kind: { Binary: { op: "Le", lhs: mark, rhs: int(3) } } }));
    const f = obj(obj(single(imported), ["Fn"]).Fn);
    assert.deepEqual(f.name, id("reflect"));
    assert.deepEqual(f.params, [{ name: id("x"), ty: ty("Int") }]);
    assert.deepEqual(f.ret, ty("Int"));
    assert.deepEqual(f.body, body({ kind: { Binary: { op: "Sub", lhs: int(sum), rhs: ref("x") } } }),
        "shared translation changed");
}
const state = (n: number) => ({ k: 0, a: [n] });
const trail = (xs: number[]) => ({ failure: "false", slot: 0, trace: xs.map(state) });
function independent(row: Record<string, unknown>) {
    const sum = nat(row.sum), next = sum - 1, safe = next <= 3;
    assert.deepEqual([row.initial, row.next, row.states, row.outcome, row.ordinaryExit, row.exit],
        [1, next, 2, safe ? "safe" : "violation", safe ? 0 : 12, safe ? 0 : 1]);
    const entry = "independent.spock", model = "dial";
    const cwd = stage("mirror" + sum, entry, readFileSync(join(home,entry)));
    writeFileSync(join(cwd, "mirror.spock"), text(row.source), { mode: 0o400, flag: "wx" });
    const { dump, input } = inventory(cwd, entry, model, 1);
    mirrorGraph(dump, sum);
    const r = invoke(ordinary, ordinaryArgs(input), cwd);
    const report = parse(r.stdout);
    assert.equal(r.status, row.ordinaryExit);
    assert.equal(report.version, 1);
    assert.equal(report.spec, entry);
    assert.equal(report.model, model);
    assert.equal(report.distinct, 2);
    assert.deepEqual(report.unchecked, []);
    assert.deepEqual(report.outcome, safe ? { kind: "ok" } : { kind: "invariant", name: "Dial::within" });
    assert.deepEqual(report.trace, safe ? [] : [
        { action: null, args: [], state: { mark: 1 } },
        { action: "Dial::turn", args: [], state: { mark: next } },
    ]);
    console.log("ordinary mirror", sum, r.status, sha(r.stdout));
    const fields = safe ? { states: 2 } : trail([1,next]);
    const { fixture, example, check } = answer(input, { safe, scope: "full", duties: basic }, fields, run => {
        const outcome = obj(parse(run.stdout.subarray(4)).outcome);
        const result = obj(outcome[safe ? "accepted_safe" : "accepted_violation"]);
        if (safe) assert.equal(result.states, 2);
        else {
            assert.deepEqual([result.failure,result.slot], ["false",0],"wrong failure");
            assert.deepEqual(list(result.trace).map(x => fieldsOf(x, 1)[0]), [1,next], "wrong witness");
        }
    });
    const change = (v: object) => check(jsonRun({ ...example, coverage: { ...example.coverage,...v } }, fixture.status));
    control("wrong checker", () => change({ build: { ...build, checker_sha256: sha("other checker") } }), /build identity/);
    control("wrong revision", () => change({ build: { ...build, revision: sha("other revision").slice(0,40) } }), /build identity/);
    control("unsigned", () => change({ unsigned: false }), /unsigned marker/);
    control("experimental", () => change({ experimental: false }), /experimental marker/);
    control("coverage schema", () => change({ schema_version: 2 }), /coverage schema/);
    control("coverage exit", () => change({ exit: 1 - fixture.status }), /coverage exit/);
    control("coverage verdict", () => change({ verdict: safe ? "violation" : "safe" }), /coverage verdict/);
    const duplicate = fixture.stdout.toString().replace('"scope":"full"', '"scope":"partial","scope":"full"');
    control("duplicate field", () => check({ ...fixture, stdout: Buffer.from(duplicate) }), /duplicate field scope/);
    control("trailing line", () => check({ ...fixture, stdout: Buffer.concat([fixture.stdout,fixture.stdout]) }),
        /single record/);
    control("stderr with verdict", () => check({ ...fixture, stderr: Buffer.from("diagnostic\n") }), /diagnostic with verdict/);
    control("partial scope", () => change({ scope: "projection" }), /wrong scope/);
    control("missing duty", () => change({ duties: basic.slice(1) }), /wrong duties/);
    control("missing qualification", () => change({ trust: "" }), /trust label/);
    if (!safe) {
        const wrongKind = sample(input,{ safe, scope: "full", duties: basic },{ ...fields,failure:"deadlock" });
        control("wrong failure kind", () => check(jsonRun(wrongKind,1)), /wrong failure/);
        const wrong = sample(input, { safe, scope: "full", duties: basic }, trail([1,5]));
        control("illegal edge", () => check(jsonRun(wrong,1)), /wrong witness/);
    }
    return { dump, input, example, check, status: fixture.status };
}

function riverFixture() {
    const atom = (k: number) => ({ k, a: [] });
    const east = new Set([0,1,2,3,4,5]);
    const bank = (b: number) => ({ k: 0, a: [atom(b),
        [0,1,2,3,4,5].filter(i => east.has(i) === (b === 0)).map(atom)] });
    const snapshot = (b: number) => ({ k: 0, a: [atom(b), [bank(0),bank(1)]] });
    return [snapshot(0), ...list(oracle.riverMoves).map((move,i) => {
        for (const person of list(move).map(nat)) {
            if (i % 2) east.add(person);
            else east.delete(person);
        }
        return snapshot((i+1)%2);
    })];
}
// Each of these small systems has just one raw path up to its first
// failure. At 2, halt has no successor. In cuts, small fails inside 0..3.
const rangeDuties = ["step","range",["invariant",1],"deadlock"];
function plainViolation(entry: string, model: string, source: Buffer, deadlock: boolean) {
    const cwd = stage(model,entry,source);
    const { input } = inventory(cwd,entry,model,1);
    const r = invoke(ordinary,ordinaryArgs(input),cwd);
    const report = parse(r.stdout);
    assert.equal(r.status,deadlock ? 11 : 12);
    assert.deepEqual([report.version,report.spec,report.model,report.distinct,report.unchecked],
        [1,entry,model,3,[]]);
    assert.deepEqual(report.outcome,deadlock ? { kind: "deadlock" } : { kind: "invariant", name: "State::small" });
    const path = [0,1,2];
    assert.deepEqual(report.trace,path.map(n => ({
        action: n ? "State::next" : null, args: [], state: deadlock ? { x: n } : { n },
    })));
    const fields = { trace: path.map(state), failure: deadlock ? "deadlock" : "false", slot: deadlock ? null : 1 };
    console.log("ordinary plain",model,r.status,sha(r.stdout),fields.failure,fields.slot);
    const e = { safe: false, scope: "full", duties: deadlock ? basic : rangeDuties };
    const {check} = answer(input,e,fields,run => {
        const outcome = obj(parse(run.stdout.subarray(4)).outcome);
        const result = obj(outcome.accepted_violation,["scope","duties","trace","failure","slot"]);
        assert.deepEqual([result.failure,result.slot],[fields.failure,fields.slot],"plain failure slot");
        assert.deepEqual(result.trace,fields.trace,"plain failure path");
    });
    const wrong = (change: object) => check(jsonRun(sample(input,e,{ ...fields,...change }),1));
    control("wrong plain slot", () => wrong({ slot: 0 }), /plain failure slot/);
    control("wrong plain failure", () => wrong({ failure: deadlock ? "false" : "deadlock" }), /plain failure slot/);
    control("skipped plain edge", () => wrong({ trace: [0,2].map(state) }), /plain failure path/);
}
function filteredRow(c: FilterCase, bounded?: Buffer) {
    let bytes = bounded ?? readFileSync(c.file);
    if (c.source === "river") {
        bytes = Buffer.from(bytes.toString()
            .replace("impl State {", "impl State {\n fn capacity(self) -> Bool { self.who_is_on_bank[East].len() <= 6 }")
            .replace("model three_each {", "model three_each {\n constraints = [State::capacity];"));
    }
    const cwd = stage(bounded ? "bounded-cut" : c.model, c.entry, bytes);
    const {dump,input} = inventory(cwd,c.entry,c.model,2);
    const args = ordinaryArgs(c);
    const ir = invoke(ordinary, [...args.filter(a => a !== "--json"), "--ir-json", "model.ir"], cwd);
    assert.equal(ir.status, 0);
    const scope = ordinaryScope(c, parse(readFileSync(join(cwd,"model.ir"))), dump);
    const result = invoke(ordinary,args,cwd);
    const failure = ordinaryFiltered(c,result);
    if (bounded) assert.deepEqual(failure,{ failure: "false", slot: 1 });
    input.verify();
    console.log("ordinary filtered", c.model, result.status, sha(result.stdout), JSON.stringify(failure));
    const gap = obj(oracle.excluded);
    if (c.model === gap.model) {
        const report = parse(result.stdout);
        assert.deepEqual([result.status, obj(report.outcome).name, obj(obj(single(list(report.trace))).state).x],
            [12,"State::below_nine",9]);
        assert.deepEqual(gap, { model: "hidden_start", ordinaryExit: 12, name: "State::below_nine",
            x: 9, exit: 15, kind: "unsupported", reason: "excluded failure" });
        console.log("GAP", result.stdout.toString());
        const {r,check} = refused(input,"unsupported","excluded failure");
        control("credited excluded start", () => check(jsonRun({},1)), /verdict record/);
        control("generic refusal", () => check({ ...r, stderr: Buffer.from("refused (unsupported): other\n") }), /diagnostic/);
        input.verify();
        return;
    }
    const fields = failure ? { ...failure, trace: c.source === "river" ? riverFixture() : [0,1,2].map(state) }
        : { states: c.states };
    const e = { safe: !failure, scope, duties: c.duties };
    const {check,fixture,example} = answer(input,e,fields,r => compareFiltered(c,input.id,r,scope,failure));
    const promoted = sample(input, { ...e, scope: "full" }, fields);
    control("promoted filters", () => check(jsonRun(promoted, fixture.status)), /wrong scope/);
    if (failure?.failure === "deadlock") {
        if (!live) console.log("validated fixture reply", JSON.stringify(example.reply));
        const path = (xs: number[]) => check(jsonRun(sample(input,e,{ ...fields,trace: xs.map(state) }),1));
        control("deadlock skipped edge", () => path([0,2]), /invalid raw edge/);
        control("deadlock premature end", () => path([0,1]), /wrong failure endpoint/);
        const unnamed = { ...scope, filters: scope.filters.map(({ key, position }) => ({ key, position })) };
        control("deadlock missing filter name", () => check(jsonRun(sample(input,{ ...e,scope: unnamed },fields),1)),
            /wrong scope/);
        control("deadlock as invariant", () => check(jsonRun(sample(input,e,trail([0,1,2])),1)),
            /filtered failure slot/);
        control("deadlock with slot", () => check(jsonRun(sample(input,e,{ ...fields,slot: 0 }),1)),
            /filtered failure slot/);
        control("deadlock exit 70", () => check({ status: 70, stdout: Buffer.alloc(0),
            stderr: Buffer.from("checker transport failed\n") }), /installed exit/);
        const safe = sample(input,{ ...e,safe: true },{ states: c.states });
        control("deadlock exit 0", () => check(jsonRun(safe,0)), /installed exit/);
        control("second deadlock reply", () => check({ ...fixture,stdout: Buffer.concat([fixture.stdout,fixture.stdout]) }),
            /single record/);
    }
    if (failure && c.source === "cuts") {
        for (const [name,xs,why] of [
            ["bad start",[1,2], /filtered start/],
            ["missing closing edge",[0,2], /invalid raw edge/],
            ["premature end",[0,1], /wrong failure endpoint/],
        ] satisfies [string,number[],RegExp][]) {
            control(name, () => check(jsonRun(sample(input,e,{ ...fields,trace: xs.map(state) }),1)), why);
        }
        control("changed slot", () => check(jsonRun(sample(input,e,{...fields,slot: bounded ? 0 : 1}),1)), /filtered failure slot/);
    }
    if (c.model === "ordered") {
        const wrong = { ...scope, filters: scope.filters.toReversed() };
        control("reordered filters", () => check(jsonRun(sample(input,{ ...e,scope:wrong },fields),0)), /wrong scope/);
    }
}

// There is no admissible start for reject_all. check_filter divides by
// zero at the start. Unbounded growth needs more than 100000 distinct states.
const negative = `struct Counter { n: Int }
impl Counter {
    action init() -> Counter { Counter { n: 0 } }
    action grow(self) -> Counter { Counter { n: self.n + 1 } }
    fn successor(self, after: Counter) -> Bool { after.n == self.n + 1 }
    fn ok(self) -> Bool { self.n >= 0 }
    fn reject_all(self) -> Bool { self.n < 0 }
    fn check_filter(self) -> Bool { 1 / self.n == 1 }
}
model unbounded {
    init = Counter::init;
    next = Counter::grow;
    invariants = [Counter::ok];
}
model reserved_steps { ..unbounded; step_properties = [Counter::successor]; }
model none { ..unbounded; constraints = [Counter::reject_all]; }
model broken { ..unbounded; constraints = [Counter::check_filter]; }
`;

requireAll(Array.isArray(oracle.mirror) && oracle.mirror.length === 2 && Array.isArray(oracle.refusals)
    && oracle.refusals.length === 3 && Boolean(oracle.excluded), "missing oracle case");
const mirrors = list(oracle.mirror).map(x => obj(x));
assert.deepEqual(mirrors.map(m => m.sum), [4,5]);
const [left,right] = mirrors.map(independent);
assert.notEqual(left.input.id,right.input.id);
for (const [a,b] of [[left,right],[right,left]]) {
    control("crossed valid replies", () => a.check(jsonRun({ ...a.example, reply: b.example.reply },a.status)),
        /request identity/);
}
control("both readers use the other import", () => mirrorGraph(right.dump,4), /shared translation/);
control("reverse import swap", () => mirrorGraph(left.dump,5), /shared translation/);
console.log("CHECKPOINT independent pair and falsifiers", mode);

const { filtered, ...plain } = parse(readFileSync("ci/compiled_check/expected.json"),true);
requireAll(Array.isArray(plain.cases) && plain.cases.length === 6 && Array.isArray(filtered)
    && filtered.length === 13, "missing baseline case");
for (const c of expectations(plain)) {
    enumerate(c);
    const p = prepare(c,scratch,exporter,ordinary);
    const { entry, files, lowered, models, root } = p.request.graph;
    const input = request(p.cwd,c.entry,c.model,{ entry, files, lowered, models, root },1);
    const safe = p.plain === "safe";
    const path = c.counter ? Array.from({length: c.states}, (_,i) => i) : [0,c.limit];
    answer(input,{ safe, scope: "full", duties: basic },safe ? { states: c.states } : trail(path),
        r => confirm(c,p.plain,compiled(c,input.id,r)));
    p.verify();
}
const cuts = filteredCases(filtered);
for (const c of cuts) filteredRow(c);
plainViolation("halt.spock","halt",readFileSync("formal/experimental/deadlock/halt.spock"),true);
const wide = cuts.find(c => c.model === "state_cut_bad");
assert(wide);
const source = readFileSync(wide.file,"utf8");
const bounded = Buffer.from(source.replace("n: Int","n: 0..3"));
assert.notEqual(bounded.toString(),source,"missing range mutation");
plainViolation(wide.entry,"base",bounded,false);
filteredRow({ ...wide,duties: rangeDuties },bounded);
const negatives = list(oracle.refusals).map(x => obj(x));
assert.deepEqual(negatives.map(x => [x.model,x.kind,x.reason]), [
    ["none","unsupported","no admitted start"], ["broken","unsupported","filter fault"],
    ["unbounded","exhausted","states"],
]);
const entry = "boundary.spock";
const cwd = stage("negative",entry,Buffer.from(negative));
for (const row of negatives) {
    const model = text(row.model);
    const { input } = inventory(cwd,entry,model,model === "unbounded" ? 1 : 2);
    refused(input,text(row.kind),text(row.reason));
    input.verify();
}
const reserved = "reserved_steps";
inventory(cwd,entry,reserved,1).input.verify();
const unsupported = "refused (unsupported): reserved step properties";
const reservedCheck = failureCase(cwd,entry,reserved,"pre-launch unsupported",15,unsupported,
    /^refused \(unsupported\): reserved step properties(?: \([^\r\n]+\))?\n$/);
control("unsupported as transport", () => reservedCheck({ status: 70 }), /diagnostic exit/);
control("prefixed unsupported", () => reservedCheck({
    stderr: Buffer.from("experimental-compiled: " + unsupported + "\n"),
}), /wrong diagnostic/);
control("generic unsupported", () => reservedCheck({
    stderr: Buffer.from("refused (unsupported): other\n"),
}), /wrong diagnostic/);
const invalid = stage("invalid",entry,Buffer.from("model unfinished {\n"));

// Exercise failure exits as processes too. Supply one intentionally changed
// sibling to a fresh copy of spock. Keep both original package files intact.
const changed = join(scratch,"changed");
mkdirSync(changed);
const second = join(changed,"spock");
if (live) {
    copyFileSync(cli,second);
    assert.equal(sha(readFileSync(second)),spockPin);
    const altered = join(changed,"vrai-checker");
    // An appended byte preserves the executable image on Linux.
    writeFileSync(altered,Buffer.concat([readFileSync(checker),Buffer.of(0)]),{ flag: "wx", mode: 0o700 });
    assert.notEqual(sha(readFileSync(altered)),checkerPin);
}
function failureCase(dir: string, entry: string, model: string, name: string, status: number,
    message: string, pattern: RegExp, invocation: Invocation = "normal", executable = cli) {
    const fixture = { status, stdout: Buffer.alloc(0), stderr: Buffer.from(message + "\n") };
    const check = (r: Run) => {
        assert.equal(r.status,status,"diagnostic exit");
        assert.equal(r.stdout.length,0,"verdict record");
        assert.match(r.stderr.toString(),pattern,"wrong diagnostic");
    };
    observe(dir,entry,model,fixture,check,invocation,executable);
    const via = (changes: Partial<Run>) => check(standIn(dir,entry,model,{ ...fixture,...changes },invocation));
    control(name + " success", () => via({ status: 0 }), /diagnostic exit/);
    control(name + " verdict", () => via({ stdout: Buffer.from("{}\n") }), /verdict record/);
    control(name + " diagnostic", () => via({ stderr: Buffer.alloc(0) }), /wrong diagnostic/);
    control(name + " unrelated error", () => via({ stderr: Buffer.from("other error\n") }), /wrong diagnostic/);
    console.log(mode,name,"exit",status,"NO CREDIT");
    return via;
}
const invalidMessage = "invalid specification: unfinished";
const invalidCheck = failureCase(invalid,entry,"unfinished","invalid source",150,invalidMessage,
    /^invalid specification: \S[^\r\n]*\n$/);
control("unterminated invalid source", () => invalidCheck({ stderr: Buffer.from(invalidMessage) }), /wrong diagnostic/);
control("multiline invalid source", () => invalidCheck({ stderr: Buffer.from(invalidMessage + "\nother\n") }),
    /wrong diagnostic/);
// Use the plain mirror that already delivered a safe answer with the original sibling.
left.input.verify();
failureCase(left.input.cwd,left.input.entry,left.input.model,"wrong sibling",70,"checker identity mismatch",
    /^checker identity mismatch\n$/,"normal",second);
left.input.verify();
failureCase(cwd,entry,"none","missing model",2,"missing --model",/--model\b/,"missing model");
failureCase(cwd,entry,"none","pin override",2,"unexpected --checker-sha256",/--checker-sha256\b/,"override");
// 23 JSON and 23 text answers + 1 named gap + 3 checker refusals + pre-launch
// unsupported + invalid source + sibling mismatch + 2 usage checks.
requireAll(answers.plain.size === 10 && answers.filtered.size === 13 && answers.text.size === 23 &&
    refusals.size === 4 && refusals.has("hidden_start") && completed === 55, "missing comparison or diagnostic");
assert.deepEqual(answers.text,new Set([...answers.plain,...answers.filtered]),"missing text comparison");
if (live) {
    assert.equal(sha(readFileSync(cli)),spockPin);
    assert.equal(sha(readFileSync(checker)),checkerPin);
}
if (mode === "installed") {
    console.log("INSTALLED comparison passed 10 plain and 13 filtered in JSON and text, NO CREDIT for hidden_start, three checker refusals, pre-launch unsupported, invalid source, identity and usage");
} else {
    console.error("INCOMPLETE:",mode,"ordinary 24, stand-in answers 23 in JSON and text, NO CREDIT for hidden_start, three checker refusals, pre-launch unsupported, invalid source, identity and usage. INSTALLED NOT COMPARED.");
    process.exitCode = 2;
}
