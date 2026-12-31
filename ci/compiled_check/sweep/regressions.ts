// Exercise the real journals and CLIs at the caller boundary, without a build.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, mkdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { callerDigest, callerPin, configure, configuredCaller, prebuilt } from "./binding.ts";
import { read, sha, type Expected, type Unit } from "./cases.ts";
import { batch, sweep } from "./journal.ts";

const root = mkdtempSync(join(tmpdir(), "sweep-tests-"));
after(() => rmSync(root, { recursive: true, force: true }));
const checker = join(root, "checker");
writeFileSync(checker, "stand-in");
const limits = { states: 10000, steps: 10000, bytes: 67108864, ms: 30000 };
const caller = join(root, "caller.mjs");
const program = { caller, checker, digest: sha("stand-in"), limits };
const commit = process.env.SWEEP_COMMIT;
assert(commit);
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

const contradictions: [string, Expected][] = [
    ["reject7", "safe"], ["reject8", "violation"], ["broken0", "violation"], ["broken1", "safe"],
    ["silent", "violation"], ["noise", "safe"], ["badScope", "violation"],
];
for (let i = 0; i < 7; i++) contradictions.push(["reject" + i, "unknown"]);
for (const [name, want] of contradictions) test("stop on refuted or opposite verdict " + name, async () => {
    const out = join(root, name);
    await assert.rejects(sweep(out, [unit(name, want), unit("unreached")], program, commit, 1, 0), /CONTRADICTION/);
    assert.match(read(join(out, "STOP")), /CONTRADICTION/);
    const rows = read(join(out, "shard-0.tsv")).trimEnd().split("\n").slice(2);
    assert.equal(rows.length, 1);
    assert.equal(rows[0].split("\t")[7], "wrong answer");
});

test("report filtered pairs separately from full answers", async () => {
    const pair = { ...unit("pair"), requests: [unit("filtered", "safe"), unit("step_cut_bad", "violation")].flatMap(u => u.requests) };
    const [row] = await sweep(join(root, "pair"), [unit("regular", "safe"), pair], program, commit, 1, 0);
    assert.equal(row.answered, 1);
    assert.equal(row.allExpectedMatched, 1);
    assert.equal(row.answeredUnderFilters, 1);
    assert.equal(row.allExpectedMatchedUnderFilters, 1);
});

for (const kind of ["badScope", "disk", "interleaved"]) test("same failure across distinct requests " + kind, async () => {
    const out = join(root, "streak-" + kind);
    const units = Array.from({ length: 10 }, (_, i) => kind === "interleaved" ?
        [unit("badScope" + i), unit("source" + i)] : [unit(kind + i)]).flat();
    await assert.rejects(batch(out, units, program, commit, 4, kind === "interleaved" ? 4 : 1), /TEN IDENTICAL TOOL ERRORS/);
    assert.match(read(join(out, "STOP")), /TEN IDENTICAL TOOL ERRORS/);
});

function bound(dir: string, body: string) {
    mkdirSync(dir, { recursive: true });
    const source = read("spock/crates/spock/examples/compiled_source.rs");
    writeFileSync(join(dir, "compiled_source"), body, { mode: 0o700 });
    writeFileSync(join(dir, "binding.json"), JSON.stringify({ commit, limits, caller: sha(body),
        pin: callerPin, original: callerDigest(read), configured: configuredCaller(configure(source, limits)) }));
}
test("prebuilt rejects stale interface, source and policy digests independently", () => {
    const dir = join(root, "pin");
    bound(dir, fake);
    prebuilt(dir, checker, commit);
    const file = join(dir, "binding.json");
    const original = JSON.parse(read(file));
    for (const key of ["pin", "original", "configured"]) {
        writeFileSync(file, JSON.stringify({...original, [key]: sha("stale")}));
        assert.throws(() => prebuilt(dir, checker, commit), /caller pin|caller sources|build policy/);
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
    assert.equal(result.status, 3, result.stderr);
    assert.match(result.stderr, /complete with 2 tool errors/);
});
