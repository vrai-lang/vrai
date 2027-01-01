// Exercise the bound Rust caller and native checker, including cold journal replay.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { writeFileSync } from "node:fs";
import { basename, join } from "node:path";
import { prebuilt, revision } from "./binding.ts";
import { object, read, sha, type Request, type Unit } from "./cases.ts";
import { finish, summary, sweep } from "./journal.ts";

const [dir, checker, scratch, phase] = process.argv.slice(2);
assert(phase === "write" || phase === "resume");
const rev = revision();
const program = prebuilt(dir, checker, rev);
const native = "formal/experimental/f0/frontend/compiled/native";
if (phase === "write") {
    for (const file of ["duties.spock", "paths.spock", "violations/joint.spock"])
        writeFileSync(join(scratch, basename(file)), read(join(native, file)), {flag: "wx"});
    writeFileSync(join(scratch, "refusals.spock"), read(join(native, "violations/joint.spock")) +
        "\nmodel refuse_duty { ..first_bad; invariants = [State::two]; }\n" +
        "model refuse_branch { ..bad_start; invariants = [State::two]; }\n", {flag: "wx"});
}
process.chdir(scratch);

type Answer = [0] | [15, string] | [1, "loop" | "step" | "start" | "path", number, number, string];
const samples: [entry: string, model: string, version: 6 | 8, ...answer: Answer][] = [
    ["joint.spock", "first_bad", 6, 1, "loop", 2, 0, "State::absent"],
    ["duties.spock", "repeated", 6, 0],
    ["refusals.spock", "refuse_duty", 6, 15, "state violation"],
    ["joint.spock", "broken_rule", 6, 1, "step", 2, 1, "stays"],
    ["joint.spock", "bad_start", 8, 1, "start", 0, 1, "State::can_two"],
    ["paths.spock", "three", 8, 0],
    ["refusals.spock", "refuse_branch", 8, 15, "closure"],
    ["joint.spock", "bad_path", 8, 1, "path", 0, 0, "State::no_one"],
    ["joint.spock", "branch_step", 8, 1, "step", 3, 1, "stays"],
    ["joint.spock", "middle_bad", 6, 1, "loop", 2, 1, "State::absent"],
    ["joint.spock", "last_bad", 6, 1, "loop", 2, 2, "State::absent"],
    ["joint.spock", "twice_bad", 6, 1, "loop", 2, 0, "State::absent"],
    ["joint.spock", "two_fail", 8, 1, "start", 0, 0, "State::can_two"],
    ["duties.spock", "impossible", 6, 1, "loop", 0, 1, "State::never_reached"],
    ["paths.spock", "unreachable", 8, 1, "start", 1, 2, "State::can_two"],
];
const units: Unit[] = samples.map(([entry, model, , code]) => ({suite: "corpus", id: model,
    requests: [{entry, model, basis: "control", expected: code === 0 ? "safe" : code === 1 ? "violation" : "unknown"}]}));

// A coherent substitution, e.g. the other copy of the same property in
// twice_bad, needs an independent original. Keep these bytes outside the journal.
if (phase === "write") for (const [entry, model, , code] of samples) {
    const {error, status, stdout, stderr} = spawnSync(program.caller, [program.checker, program.digest, entry, model],
        {encoding: "utf8", timeout: 35000, maxBuffer: 17 << 20});
    assert.ifError(error);
    assert.equal(status, code, stderr);
    assert(stderr.split("\n").includes("exit=" + code) && stderr.includes("sha256=" + program.digest));
    const id = stderr.match(/^request_id=([a-f0-9]{64}) /m)?.[1];
    assert(id);
    if (code === 15) assert.equal(stdout, "");
    else assert.equal(object(JSON.parse(stdout)).request_id, id);
    writeFileSync(model + ".stdout", stdout, {flag: "wx", mode: 0o400});
    console.log("CAPTURE", model, status, id, sha(read(entry)), sha(stdout));
}

const calls: string[] = [];
const live = {...program, diagnostic(r: Request) { calls.push(r.model); }};
const out = "results";
const cold = phase === "resume" ? summary(out, units, live, rev, 1) : undefined;
const reports = await sweep(out, units, live, rev, 1, 0);
assert.deepEqual(calls, cold ? [] : units.map(u => u.id));
assert.deepEqual(cold ?? summary(out, units, live, rev, 1), reports);
assert.equal(finish(reports), 0);
assert.deepEqual(reports, [{suite: "corpus", ids: 15, answered: 2, allExpectedMatched: 2,
    answeredUnderFilters: 0, allExpectedMatchedUnderFilters: 0, answeredProjected: 0, allExpectedMatchedProjected: 0,
    requests: 15, finished: 15, contradictions: 0, toolErrors: 0,
    outcomes: {"one occurrence violation": 11, safe: 2, "refusal/transport": 2},
    byVersion: {v6: {"one occurrence violation": 6, "full safe": 1},
        v8: {"one occurrence violation": 5, "full safe": 1}, "no reply": {unsupported: 2}}}]);

const tsv = read(join(out, "shard-0.tsv"));
const rows = tsv.trimEnd().split("\n").slice(2);
assert.equal(rows.length, samples.length);
for (const [i, line] of rows.entries()) {
    const [, model, version, code, kind, position, index, method] = samples[i];
    const row = line.split("\t");
    assert.deepEqual([row[4], row[10]], [model, String(code)]);
    if (code === 15) {
        assert.deepEqual([row[7], row[13], row[14], row[16]], ["refusal", "-", "-", "-"]);
        assert.equal(JSON.parse(row[9]), "transport refused: joint refusal Unsupported: " + kind);
    } else if (code === 0) {
        assert.deepEqual([row[7], row[11], row[13], row[14], row[16]], ["safe", "2", "match", "full", String(version)]);
    } else {
        assert.deepEqual([row[7], row[11], row[13], row[14], row[16]], ["violation", "-", "-", "one_occurrence", String(version)]);
        const record = object(JSON.parse(row[9]));
        const wire = read(model + ".stdout");
        assert.equal(record.wire, wire, "changed publication for " + model);
        assert.equal(record.basis, kind === "loop" ? "lasso" : kind === "step" ? "edge_trace" : "branch_closed");
        const trace = [{k: 0, a: [0]}];
        if (kind !== "start") trace.push({k: 0, a: [1]});
        const family = kind === "step" ? "Step" : kind === "loop" ? "Behavior" : "Branch";
        assert.deepEqual(JSON.parse(wire), {schema_version: version, model, request_id: record.id,
            statement: family + "StatementV11.Claim", scope: "one_occurrence", finding: "violation",
            base_safety: "unproved_by_refutation", other_requirements: "undecided",
            key: kind === "step" ? "step_properties" : "properties", position, index, method, kind, trace,
            back: kind === "loop" ? 0 : null});
    }
}
const receipt = JSON.stringify([sha(tsv), sha(read(join(out, "order"))), reports]);
if (cold) assert.equal(read("receipt"), receipt);
else writeFileSync("receipt", receipt, {flag: "wx"});
console.log("PASS findings", phase, "calls", calls.length, receipt);

// A partial failure still refutes an expected safe result. Stop before
// executing the second request and stay stopped across a process restart.
const first = units[0];
const contrary: Unit = {...first, requests: [{...first.requests[0], expected: "safe"}]};
const opposite = [contrary, units[1]];
calls.length = 0;
await assert.rejects(sweep("opposite", opposite, live, rev, 1, 0), /CONTRADICTION/);
assert.deepEqual(calls, cold ? [] : [first.id]);
assert.throws(() => summary("opposite", opposite, live, rev, 1), /CONTRADICTION/);
assert.match(read("opposite/STOP"), /CONTRADICTION.*one_occurrence/);
assert.equal(read("opposite/shard-0.tsv").trimEnd().split("\n").length, 3);
console.log("PASS contrary safety", phase, "calls", calls.length);
