// Exercise the real journals and CLIs at the caller boundary, without a build.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, mkdirSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { callerDigest, callerPin, configure, configuredCaller, prebuilt } from "./binding.ts";
import { inventory, measurementOrder, object, read, sha, type Expected, type Unit } from "./cases.ts";
import { batch, measure, tasks, runCallbacks, requireCallbacks, shardCount, summary, sweep } from "./journal.ts";
import { observe } from "./observe.ts";

const root = mkdtempSync(join(tmpdir(), "sweep-tests-"));
after(() => rmSync(root, { recursive: true, force: true }));
const checker = join(root, "checker");
writeFileSync(checker, "stand-in");
const limits = { states: 10000, steps: 10000, bytes: 67108864, ms: 30000 };
const caller = join(root, "caller.mjs");
const program = { caller, checker, digest: sha("stand-in"), limits };
const {SWEEP_COMMIT: commit, SWEEP_TREE: tree} = process.env;
assert(commit && tree);
const rev = {commit, tree};
const replies = [
    [0, "safe reply contradicts initial behavior"], [1, "foreign trace start"],
    [1, "route mismatch: Scope"], [0, "duty mismatch"], [1, "wrong failure slot"],
    [1, "unconfirmed admitted edge"], [0, "cover smaller than admitted behavior"],
    [1, "cannot open trace validator"], [0, "cannot open trace validator"],
];
const fake = [
    "#!/usr/bin/env node",
    'import {createHash} from "node:crypto";',
    'const [, , checker, digest, entry, model] = process.argv;',
    'const request_id = createHash("sha256").update(model).digest("hex");',
    'const replies = ' + JSON.stringify(replies) + ';',
    'const diag = msg => console.error(msg);',
    'if (model.startsWith("source")) { diag("specification error: unsupported source"); process.exit(150); }',
    'if (model.startsWith("disk")) { diag("transport refused: permission denied at /scratch/"+model+"/x (os error 13)"); process.exit(15); }',
    'diag("checker bytes=8 sha256="+digest);',
    'diag("request_id="+request_id+" model="+model+" files=1 bytes=80 timeout_ms=30000");',
    'if (model.startsWith("reject")) { const [code,why]=replies[Number(model.slice(6))];',
    '  diag("exit="+code); diag("validation_us=5"); diag("transport refused: "+why); process.exit(15); }',
    'if (model.startsWith("broken")) { console.log("{"); process.exit(Number(model.at(-1))); }',
    'if (model === "silent") process.exit(0);',
    'if (model === "noise") { diag("unexpected"); console.log("{}"); process.exit(1); }',
    'const filtered = model==="filtered" || model==="boundary" || model==="step_cut_bad";',
    'const scope = filtered ? {kind:"full_constrained",filters:[{key:"constraints",position:2,method:"low"}]} : "full";',
    'const common = {scope,duties:["step",["invariant",0]]};',
    'const fail = ["step_cut_bad","empty_set_bad"].includes(model);',
    'const outcome = fail ? {accepted_violation:{...common,trace:[{k:0,a:[0]}],failure:"false",slot:0}} : {accepted_safe:{...common,states:1}};',
    'let exit = fail ? 1 : 0;',
    'if (model==="counter_ok") {delete outcome.accepted_safe; outcome.refused={kind:"exhausted",reason:"states"};exit=15;}',
    'if (process.env.SWEEP_TEST_PROBES && !["empty_set_ok","empty_set_bad","boundary","step_cut_bad","visits_ok","counter_ok"].includes(model)) {',
    '  if (model===process.env.SWEEP_TEST_PROBES) { console.log("broken");process.exit(15); }',
    '  diag("transport refused: request too large");process.exit(15); }',
    'console.log(JSON.stringify({schema_version:filtered||model.startsWith("badScope")?2:1,model,request_id,statement:"SourceStatementV11.Claim",outcome}));',
    'process.exitCode=exit;',
].join("\n");
writeFileSync(caller, fake, { mode: 0o700 });
function unit(model: string, expected: Expected = "unknown"): Unit {
    return { suite: "corpus", id: model, requests: [{ entry: checker, model, expected, basis: "fixture" }] };
}

// V3 publications at the Rust caller boundary. A loop can refute the property
// even when the request also lists invariant duties and has full scope.
const warning = "unproved_by_refutation";
const state = {k: 0, a: []};
const loop = {loop: {slot: 0, path: [state], back: 0}};
const start = {start: {slot: 0, state}};
const path = {path: {slot: 0, states: [state]}};
const publications = [
    ["loop", loop, warning, "violation"],
    ["missing", loop, undefined, "garbage"],
    ["wrong", loop, "proved", "garbage"],
    ["null", loop, null, "garbage"],
    ["list", loop, [warning], "garbage"],
    ["hold", "holds", undefined, "safe"],
    ["hold-field", "holds", warning, "garbage"],
    ["start", start, undefined, "violation"],
    ["start-field", start, warning, "garbage"],
    ["path", path, undefined, "violation"],
    ["path-field", path, warning, "garbage"],
] as const;
for (const [model, finding, base_safety, verdict] of publications) test("v3 base safety " + model, async () => {
    const branch = finding === start || finding === path;
    const reply = {
        schema_version: 3, request_id: sha(model), model, scope: "full", finding,
        statement: branch ? "BranchStatementV11.Claim" : "TemporalStatementV11.Claim",
        description: branch ? {branch: {asked: "unsupported"}} : {temporal: {parts: ["live"]}},
        labels: [{key: "properties", position: 0, methods: ["goal"]}],
        place: {position: 0, index: 0}, duties: ["step", ["invariant", 0]],
    };
    const replay = branch ? "closed_graph_by_proved_checker" : "replayed_completely";
    const result = finding === "holds" ? {held: {...reply, base_safety}} : {failed: {reply, replay, base_safety}};
    const out = join(root, "v3-" + model);
    const fixture = out + ".mjs";
    writeFileSync(fixture, [
        "#!/usr/bin/env node",
        'console.error("checker bytes=8 sha256=' + program.digest + '");',
        'console.error("request_id=' + reply.request_id + ' model=' + model + ' files=1 bytes=80 timeout_ms=30000");',
        'console.log(JSON.stringify(' + JSON.stringify(result) + '));',
        'process.exitCode=' + (finding === "holds" ? 0 : 1),
    ].join("\n"), {mode: 0o700});
    const p = {...program, caller: fixture};
    const units = [unit(model)];
    const [report] = await sweep(out, units, p, rev, 1, 0);
    const row = read(join(out, "shard-0.tsv")).trimEnd().split("\n")[2].split("\t");
    assert.equal(row[7], verdict, row[9]);
    assert.equal(report.answered, verdict === "garbage" ? 0 : 1);
    assert.deepEqual(summary(out, units, p, rev, 1), [report]);
    if (verdict === "garbage") assert.match(JSON.parse(row[9]), /reply fields|base_safety/);
    else assert.equal(row[9].includes("base_safety=" + warning), finding === loop);
});

// Exercise damaged deliveries at the process boundary. The findings recipe
// separately drives the bound caller and checker on the actual source models.
const single = {
    schema_version: 6, request_id: sha("single"), model: "single", statement: "BehaviorStatementV11.Claim",
    scope: "one_occurrence", finding: "violation", base_safety: warning, other_requirements: "undecided",
    key: "properties", position: 2, index: 1, method: "State::absent", kind: "loop",
    trace: [{k: 0, a: [0]}, {k: 0, a: [1]}], back: 0,
};
const header = "request_id=" + single.request_id + " model=single files=1 bytes=2400 timeout_ms=30000";
function delivery(body: string, exit = 1, child = "exit=1", request = header) {
    const file = join(root, "finding-" + sha(JSON.stringify([body, exit, child, request])) + ".mjs");
    const diagnostics = ["checker bytes=8 sha256=" + program.digest, request, child, "validation_us=5"].filter(Boolean);
    writeFileSync(file, [
        "#!/usr/bin/env node",
        "console.error(" + JSON.stringify(diagnostics.join("\n")) + ");",
        "console.log(" + JSON.stringify(body) + ");",
        "process.exitCode=" + exit,
    ].join("\n"), {mode: 0o700});
    return {...program, caller: file};
}

test("joint failures reject crossed identities, claims, occurrences, witnesses and exits", async () => {
    const request = unit("single").requests[0];
    const body = JSON.stringify(single);
    const edge = {schema_version: 8, key: "step_properties", kind: "step", statement: "StepStatementV11.Claim", back: null};
    const branch = {schema_version: 8, kind: "path", statement: "BranchStatementV11.Claim", back: null};
    const changes = [
        {model: "other"}, {request_id: sha("other")}, {schema_version: 8}, {schema_version: 9},
        {finding: "holds"}, {scope: "full"}, {base_safety: "proved"}, {other_requirements: "holds"},
        {search_reported_states: 2}, {position: -1}, {position: 0.5}, {position: undefined}, {position: 2400},
        {index: -1}, {index: 32}, {method: ""}, {key: "step_properties"}, {trace: []}, {trace: [{k: 1, a: []}]},
        {back: undefined}, {back: null}, {back: -1}, {back: 2}, {...edge, trace: [state]},
        {...edge, statement: branch.statement}, {...branch, statement: edge.statement},
        {...branch, key: edge.key}, {...branch, kind: "start"}, {...branch, back: 0}, {...edge, back: 0},
    ];
    for (const p of [
        ...changes.map(change => delivery(JSON.stringify({...single, ...change}))),
        delivery(body.replace("{", '{"position":2,')), delivery(body, 0, "exit=0"), delivery(body, 15, "exit=15"),
        delivery(body, 1, "exit=0"), delivery(body, 1, ""), delivery(body, 1, "exit=1\nexit=1"),
        delivery(body, 1, "exit=1", header + "\n" + header),
        delivery(body, 1, "exit=1", header.replace("files=1", "files=0")),
        delivery(body, 1, "exit=1", header.replace("30000", "30001")),
        {...delivery(body), digest: sha("other checker")},
        {...delivery(body), limits: {...limits, steps: 1}},
    ]) {
        const observation = await observe(p, request);
        assert.equal(observation.verdict, "garbage", JSON.stringify(observation));
        assert.equal(observation.scope, undefined);
    }
});

test("one occurrence preserves the wire, earns no pair credit and stops contrary safety", async () => {
    const wide = (body: string) => body.replace("[1]", "[123456789012345678901234567890]");
    const body = wide(JSON.stringify(single));
    let calls = 0;
    const p = {...delivery(body), diagnostic: () => calls++};
    const failed = unit("single", "violation");
    const units: Unit[] = [{suite: "language", id: "pair", requests: [...failed.requests, ...failed.requests]}];
    const dir = join(root, "occurrence");
    const [report] = await sweep(dir, units, p, rev, 1, 0);
    assert.deepEqual(report.outcomes, {"one occurrence violation": 2});
    assert.deepEqual([report.finished, report.toolErrors, report.answered, report.allExpectedMatched], [2, 0, 0, 0]);
    assert.deepEqual([report.answeredProjected, report.answeredUnderFilters], [0, 0]);
    assert.deepEqual(summary(dir, units, p, rev, 1), [report]);
    const file = join(dir, "shard-0.tsv");
    const rows = read(file).split("\n");
    const original = rows[2].split("\t");
    assert.equal(object(JSON.parse(original[9])).wire, body + "\n");
    assert.deepEqual(original.slice(10, 12), ["1", "-"]);
    assert.deepEqual(original.slice(13, 17), ["-", "one_occurrence", "2400", "6"]);

    // Recompute the outer checksum so the replay checks must catch the damage.
    function corrupt(edit: (row: string[]) => void) {
        const row = original.slice();
        edit(row);
        assert.notDeepEqual(row, original);
        row[17] = sha(row.slice(0, -1).join("\t"));
        rows[2] = row.join("\t");
        writeFileSync(file, rows.join("\n"));
        assert.throws(() => summary(dir, units, p, rev, 1), assert.AssertionError);
    }
    corrupt(row => { row[10] = "0"; });
    corrupt(row => { row[11] = "2"; });
    corrupt(row => { row[7] = "safe"; });
    corrupt(row => { row[13] = "match"; });
    corrupt(row => { row[15] = "2401"; });
    corrupt(row => { row[16] = "8"; });
    corrupt(row => { row[14] = "full"; row[13] = "match"; row[8] = "violation"; });
    corrupt(row => { row[9] = row[9].replace("lasso", "edge_trace"); });
    for (const change of [{index: 0}, {position: 3}, {method: "other"}, {back: 1}, {request_id: sha("other")},
        {trace: [state]}, {trace: single.trace.toReversed()}]) {
        corrupt(row => {
            const record = object(JSON.parse(row[9]));
            record.wire = wide(JSON.stringify({...single, ...change})) + "\n";
            row[9] = JSON.stringify(record);
        });
    }
    await assert.rejects(sweep(dir, units, p, rev, 1, 0), /changed occurrence evidence/);
    assert.match(read(join(dir, "STOP")), /changed occurrence evidence/);
    const stopped = join(root, "opposite-occurrence");
    const opposite = [unit("single", "safe"), failed];
    const run = () => sweep(stopped, opposite, p, rev, 1, 0);
    await assert.rejects(run(), /CONTRADICTION/);
    assert.match(read(join(stopped, "STOP")), /one_occurrence/);
    assert.throws(() => summary(stopped, opposite, p, rev, 1), /CONTRADICTION/);
    await assert.rejects(run(), /CONTRADICTION/);
    assert.equal(calls, 3, "the contradiction must stop before the second case and stay stopped");
});

const contradictions: [string, Expected][] = [
    ["reject7", "safe"], ["reject8", "violation"], ["broken0", "violation"], ["broken1", "safe"],
    ["silent", "violation"], ["noise", "safe"], ["badScope", "violation"],
];
for (let i = 0; i < 7; i++) contradictions.push(["reject" + i, "unknown"]);
for (const [name, want] of contradictions) test("stop on refuted or opposite verdict " + name, async () => {
    const out = join(root, name);
    await assert.rejects(sweep(out, [unit(name, want), unit("unreached")], program, rev, 1, 0), /CONTRADICTION/);
    const stop = read(join(out, "STOP"));
    assert(stop.includes("CONTRADICTION " + checker + " " + name + " ordinary " + want));
    if (want !== "unknown") assert(stop.includes(want === "safe" ? "reported violation" : "reported safe"));
    const rows = read(join(out, "shard-0.tsv")).trimEnd().split("\n").slice(2);
    assert.equal(rows.length, 1);
    assert.equal(rows[0].split("\t")[7], "wrong answer");
});

test("report filtered pairs separately from full answers", async () => {
    const [limited] = await sweep(join(root, "limit"), [unit("counter_ok")], program, rev, 1, 0);
    assert.deepEqual(limited.byVersion, {v1: {limit: 1}});
    const pair = { ...unit("pair"), requests: [unit("filtered", "safe"), unit("step_cut_bad", "violation")].flatMap(u => u.requests) };
    const [row] = await sweep(join(root, "pair"), [unit("regular", "safe"), pair], program, rev, 1, 0);
    assert.deepEqual(row.byVersion, {v1: {"full safe": 1}, v2: {"filtered safe": 1, "filtered violation": 1}});
    assert.equal(row.answered, 1);
    assert.equal(row.allExpectedMatched, 1);
    assert.equal(row.answeredUnderFilters, 1);
    assert.equal(row.allExpectedMatchedUnderFilters, 1);
});

for (const kind of ["badScope", "disk", "interleaved"]) test("same failure across distinct requests " + kind, async () => {
    const out = join(root, "streak-" + kind);
    const units = Array.from({ length: 10 }, (_, i) => kind === "interleaved" ?
        [unit("badScope" + i), unit("source" + i)] : [unit(kind + i)]).flat();
    await assert.rejects(batch(out, units, program, rev, 4, kind === "interleaved" ? 4 : 1), /TEN IDENTICAL TOOL ERRORS/);
    assert.match(read(join(out, "STOP")), /TEN IDENTICAL TOOL ERRORS/);
});

function bound(dir: string, body: string) {
    mkdirSync(dir, { recursive: true });
    const source = read("spock/crates/spock/examples/compiled_source.rs");
    writeFileSync(join(dir, "compiled_source"), body, { mode: 0o700 });
    writeFileSync(join(dir, "binding.json"), JSON.stringify({ ...rev, limits, caller: sha(body),
        pin: callerPin, original: callerDigest(read), configured: configuredCaller(configure(source, limits)) }));
}
test("prebuilt rejects stale interface, source and policy digests independently", () => {
    const dir = join(root, "pin");
    bound(dir, fake);
    prebuilt(dir, checker, rev);
    const file = join(dir, "binding.json");
    const original = JSON.parse(read(file));
    for (const key of ["pin", "original", "configured"]) {
        writeFileSync(file, JSON.stringify({...original, [key]: sha("stale")}));
        assert.throws(() => prebuilt(dir, checker, rev), /caller pin|caller sources|build policy/);
    }
});
test("source scan reports one isolated tool error with exit 3", () => {
    const dir = join(root, "scan");
    bound(dir, '#!/bin/sh\nif [ "$3" = literal_arms_ok ]; then exit 127; fi\necho "source ready" >&2\nexit 2\n');
    const result = spawnSync(process.execPath, ["ci/compiled_check/sweep/scan.ts", dir], { encoding: "utf8" });
    assert.match(result.stdout, /scan tool errors 1\b/);
    assert.equal(result.status, 3, result.stderr);
    assert.match(result.stderr, /complete with 1 tool errors/);
});
test("trial exit includes errors in both probe batches", () => {
    const dir = join(root, "trial");
    bound(join(dir, "bound"), fake);
    const result = spawnSync(process.execPath, ["ci/compiled_check/sweep/trial.ts", dir, checker, "trial"],
        { encoding: "utf8", env: { ...process.env, SWEEP_TEST_PROBES: "residue_bad" }, maxBuffer: 8 << 20 });
    assert.match(result.stdout, /TRIAL complete/);
    const headers = result.stdout.split("\n").filter(line => line.startsWith("# {"));
    assert(headers.length >= 10);
    for (const line of headers) {
        const h = JSON.parse(line.slice(2));
        assert.deepEqual([h.commit, h.tree, h.version], [rev.commit, rev.tree, 7]);
    }
    assert.equal(result.status, 3, result.stderr);
    assert.match(result.stderr, /complete with 2 tool errors/);
});

test("reject missing and changed tree in a caller binding", () => {
    const dir = join(root, "tree");
    bound(dir, fake);
    const file = join(dir, "binding.json");
    const original = JSON.parse(read(file));
    for (const key of ["commit", "tree"]) {
        for (const value of ["0".repeat(40), undefined]) {
            writeFileSync(file, JSON.stringify({...original, [key]: value}));
            assert.throws(() => prebuilt(dir, checker, rev), new RegExp("build " + key));
        }
    }
});

test("bind every shard to the verified tree and journal version", async () => {
    const dir = join(root, "tree-shard");
    await sweep(dir, [unit("regular", "safe")], program, rev, 1, 0);
    const head = JSON.parse(read(join(dir, "shard-0.tsv")).split("\n")[0].slice(2));
    assert.equal(head.tree, process.env.SWEEP_TREE);
    assert.equal(head.version, 7);
    assert.equal(head.commit, rev.commit);
    const file = join(dir, "shard-0.tsv");
    const body = read(file).slice(read(file).indexOf("\n"));
    for (const edit of [{version: 5}, {version: 6}, {commit: undefined}, {tree: undefined}, {tree: "1".repeat(40)}]) {
        writeFileSync(file, "# " + JSON.stringify({...head, ...edit}) + body);
        assert.throws(() => summary(dir, [unit("regular", "safe")], program, rev, 1), /binding mismatch/);
    }
    writeFileSync(file, "# " + JSON.stringify({...head, version: 6}) + body);
    await assert.rejects(sweep(dir, [unit("regular", "safe")], program, rev, 1, 0), /binding mismatch/);
    const siblings = [unit("first"), unit("second")];
    const out = join(root, "siblings");
    await sweep(out, siblings, program, rev, 2, 0);
    await assert.rejects(sweep(out, siblings, program, {...rev, tree: "0".repeat(40)}, 2, 1), /binding mismatch/);
});

function callbackProgram(dir: string, fault = "") {
    mkdirSync(dir);
    const caller = join(dir, "probe.mjs");
    writeFileSync(caller, [
        "#!/usr/bin/env node",
        'import {appendFileSync} from "node:fs";',
        'const [, , checker, digest, entry, model] = process.argv;',
        'appendFileSync(' + JSON.stringify(join(dir, "calls")) + ', model+"\\n");',
        'const fault = ' + JSON.stringify(fault) + ';',
        'const id = "a".repeat(64);',
        'console.error("checker bytes=8 sha256="+digest);',
        'console.error("request_id="+id+" model="+model+" files=1 bytes=80 timeout_ms=30000");',
        'const head = [5,id,model,"full",[],["ComposeStatementV11.Claim",[],[]]];',
        'if (fault==="refusal") { console.error("transport refused: request too large"); process.exitCode=15; }',
        'else if (fault==="other") console.log(JSON.stringify({schema_version:1,request_id:id,model,statement:"SourceStatementV11.Claim",outcome:{accepted_safe:{scope:"full",duties:["step",["invariant",0]],states:2}}}));',
        'else if (model.endsWith("_bad") || fault==="opposite") {',
        '  console.log(JSON.stringify([head,["predicateFalse",0,[{k:0,a:[0]}]]])); process.exitCode=1;',
        '} else console.log(JSON.stringify([head,["safe",2]]));',
    ].join("\n"), {mode: 0o700});
    return {...program, caller};
}

test("serial callback gate binds all 18, then resumes 16 shards without repeats", async () => {
    const input = inventory();
    const ordered = measurementOrder(input);
    const prefix = ordered.slice(0, 9);
    assert.deepEqual(ordered.slice(9), input.filter(u => !prefix.includes(u)));
    assert.throws(() => measurementOrder(ordered.slice(1)), /callback pair/);
    const changed = structuredClone(ordered);
    changed[8].requests[1].model = "other";
    assert.throws(() => measurementOrder(changed), /callback inventory drift/);
    const keys = Array.from({length: 16}, (_, i) => tasks(ordered, i, shardCount)).flat().map(t => t.key);
    assert.equal(keys.length, 1204);
    assert.equal(new Set(keys).size, keys.length);
    const dir = join(root, "callbacks"), out = join(dir, "out");
    const p = callbackProgram(dir);
    // Exercise all lanes and one suffix on shard 0 without running 1,204 processes.
    const fixtures = ordered.slice(0, 17).map((u, i) => i < 9 ? u : {...u, requests: u.requests.map(r => ({...r, entry:""}))});
    assert.throws(() => requireCallbacks(out, fixtures, p, rev), /missing callback/);
    await runCallbacks(out, fixtures, p, rev);
    const calls = prefix.flatMap(u => u.requests.map(r => r.model)).join("\n") + "\n";
    assert.equal(read(join(dir, "calls")), calls);
    assert.equal(readdirSync(out).filter(n => n.endsWith(".tsv")).length, 9);
    assert.equal(read(join(out, "order")).trimEnd().split("\n").length, 18);
    const report = await measure(out, fixtures, p, rev, 4);
    assert.equal(report[0].finished, 34);
    assert.deepEqual(report[0].byVersion.v5, {"full safe": 9, "full violation": 9});
    assert.equal(report[0].allExpectedMatched, 9);
    assert.equal(readdirSync(out).filter(n => n.endsWith(".tsv")).length, 16);
    assert.equal(read(join(dir, "calls")), calls);
});

for (const fault of ["opposite", "refusal", "other"]) test("no fan-out after callback " + fault, async () => {
    const dir = join(root, "gate-" + fault), out = join(dir, "out");
    const p = callbackProgram(dir, fault);
    const run = () => measure(out, inventory(), p, rev, 4);
    const reason = fault === "opposite" ? /CONTRADICTION .*callbacks.spock optional_ok ordinary safe got violation/ : /callback gate failed/;
    await assert.rejects(run, reason);
    assert.match(read(join(out, "STOP")), reason);
    await assert.rejects(run, reason);
    assert.equal(read(join(dir, "calls")), "optional_ok\n");
});
