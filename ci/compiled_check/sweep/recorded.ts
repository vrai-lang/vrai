// Capture actual caller publications in private scratch. Replay the recordings
// through the measurement path, including its durable stop on a contradiction.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { read, sha, type Unit } from "./cases.ts";
import { revision } from "./binding.ts";
import { summary, sweep } from "./journal.ts";
import { diagnosticVerdict } from "./observe.ts";

const [binary, checker, digest] = process.argv.slice(2);
const rev = revision();
assert(binary && checker && digest);
const dir = mkdtempSync(join(tmpdir(), "record-"));
const samples = [
    [1, "ci/language_coverage/sets.spock", "empty_set_ok", 0, "full"],
    [2, "ci/language_pairs/last/cuts.spock", "step_cut_bad", 1, "filtered"],
    [3, "ci/language_coverage/linear.spock", "arrives_ok", 0, "full"],
    [4, "ci/language_coverage/pilot.spock", "step", 0, "full"],
    [5, "ci/language_pairs/last/handler.spock", "binding_ok", 0, "full"],
    [3, "ci/language_coverage/linear.spock", "arrives_bad", 1, "full"],
    [3, "ci/language_coverage/visits.spock", "visits_ok", 0, "full"],
    [3, "ci/language_pairs/last/paths.spock", "can_visit_bad", 1, "full"],
    [3, "ci/language_coverage/history_pairs.spock", "seen_before_bad", 1, "full"],
    [4, "ci/language_coverage/pilot.spock", "skip", 1, "full"],
    [4, "spock/examples/sequence_window.spock", "clamped_sequence", 1, "projected"],
    [4, "spock/specs/history_idioms.spock", "skip_step", 1, "projected"],
    [5, "ci/language_pairs/last/handler.spock", "binding_bad", 1, "full"],
    [5, "formal/experimental/f0/frontend/v11/controls/imports/shared.spock", "both", 0, "full"],
    [6, "formal/experimental/f0/frontend/compiled/native/duties.spock", "repeated", 0, "full"],
    [8, "formal/experimental/f0/frontend/compiled/native/paths.spock", "three", 0, "full"],
    [9, "formal/experimental/f0/frontend/compiled/native/duties.spock", "mapped", 0, "full"],
    [10, "formal/experimental/f0/frontend/compiled/native/filtered.spock", "narrow", 0, "filtered"],
    [10, "formal/experimental/f0/frontend/compiled/native/filtered.spock", "wide", 1, "filtered"],
    [10, "formal/experimental/f0/frontend/v11_recurrence/controls.spock", "separate", 0, "filtered"],
    [9, "ci/language_pairs/first/fair_ref.spock", "fair_ref_bad", 1, "full"],
    [9, "formal/experimental/f0/frontend/compiled/native/fairloop.spock", "additional", 1, "projected"],
] as const;

const records = new Map<string, {stdout: string, stderr: string, status: number}>();
const units: Unit[] = [];
const loops = new Set<string>();
for (const [version, entry, model, code, scope] of samples) {
    console.log("EXPECT caller v" + version, model, code, scope);
    const {stdout, stderr, status, error} = spawnSync(binary, [checker, digest, entry, model],
        {encoding: "utf8", timeout: 35000, maxBuffer: 17 << 20});
    assert.ifError(error);
    assert.equal(status, code, stderr + stdout);
    const out = JSON.parse(stdout);
    assert.equal(out.held?.schema_version ?? out.failed?.reply.schema_version ??
        out.refuted?.schema_version ?? out.schema_version ?? out[0][0], version);
    if ((version === 3 && out.failed?.reply.finding.loop) || (version === 10 && out.finding.loop)) loops.add(model);
    assert(!records.has(model));
    records.set(model, {stdout, stderr, status: code});
    units.push({suite: "corpus", id: model, requests: [{entry, model, basis: "control", expected: code ? "violation" : "safe"}]});
    console.log("RECORDED v" + version, model, sha(stdout));
    if (records.size === 5) console.log("PASS five versions through caller and checker");
}

const caller = join(dir, "recorded.mjs");
writeFileSync(caller, [
    "#!/usr/bin/env node",
    "const {stdout,stderr,status} = new Map(" + JSON.stringify([...records]) + ").get(process.argv[5]);",
    "process.stdout.write(stdout); process.stderr.write(stderr); process.exitCode=status;",
].join("\n"), {mode: 0o700});
const limits = { states: 10000, steps: 10000, bytes: 67108864, ms: 30000 };
const program = {caller, checker, digest, limits};
const run = join(dir, "answers");
const [report] = await sweep(run, units, program, rev, 1, 0);
const lines = read(join(run, "shard-0.tsv")).trimEnd().split("\n").slice(2);
assert.equal(lines.length, samples.length);
assert.equal(loops.size, 3);
for (const [i, line] of lines.entries()) {
    const row = line.split("\t");
    const fair = samples[i][0] === 9 && samples[i][3] === 1;
    assert.equal(row[9].includes("base_safety=unproved_by_refutation"), fair || loops.has(samples[i][2]), line);
    if (fair) {
        assert.deepEqual([row[7], row[8], row[10]], ["violation", "fair refinement violation", "1"]);
        const reason = JSON.parse(row[9]);
        const projected = samples[i][4] === "projected";
        const open = {
            omitted: projected ? [["fairness", 2], ["properties", 6]] : [],
            undecided_target: projected ? [0] : [],
            undecided_properties: projected ? [{index: 0, position: 6}] : [],
        };
        assert.equal(reason, "fairness_false clause " + (projected ? 1 : 0) +
            " back 0 base_safety=unproved_by_refutation " + JSON.stringify(open));
    }
    const conditional = samples[i][2] === "separate";
    if (conditional) assert.deepEqual([row[7], JSON.parse(row[9])], ["conditional recurrence", "premise=impossible"]);
    assert.deepEqual([row[13], row[14], row[16]], [conditional || fair ? "-" : "match", samples[i][4], String(samples[i][0])], line);
}
assert.deepEqual(summary(run, units, program, rev, 1), [report]);
assert.deepEqual([report.answered, report.answeredUnderFilters, report.answeredProjected], [14, 3, 2]);
assert.deepEqual([report.allExpectedMatched, report.allExpectedMatchedUnderFilters, report.allExpectedMatchedProjected],
    [14, 3, 2]);
assert.deepEqual(report.outcomes, {
    safe: 9, violation: 5, "safe under filters": 1, "conditional recurrence": 1, "violation under filters": 2, "projected violation": 2,
    "fair refinement violation": 2,
});
assert.deepEqual(report.byVersion, {
    v1: {"full safe": 1}, v2: {"filtered violation": 1}, v3: {"full safe": 2, "full violation": 3},
    v4: {"full safe": 1, "full violation": 1, "projected violation": 2},
    v5: {"full safe": 2, "full violation": 1},
    v6: {"full safe": 1}, v8: {"full safe": 1}, v9: {
        "full safe": 1, "full fair refinement violation": 1, "projected fair refinement violation": 1,
    },
    v10: {"filtered safe": 1, "filtered violation": 1, "conditional recurrence": 1},
});
console.log("PASS recorded full, filtered and projected", JSON.stringify(report));
for (const model of ["step_cut_bad", "arrives_ok", "clamped_sequence", "binding_bad", "repeated",
    "three", "mapped", "narrow", "wide", "fair_ref_bad", "additional"]) {
    const unit = units.find(u => u.id === model);
    assert(unit, model);
    const request = unit.requests[0];
    const swapped: Unit = {...unit, requests: [{...request, expected: request.expected === "safe" ? "violation" : "safe"}]};
    const out = join(dir, "swapped-" + model);
    await assert.rejects(sweep(out, [swapped, units[0]], program, rev, 1, 0), /CONTRADICTION/);
    assert.match(read(join(out, "STOP")), /CONTRADICTION/);
    assert.equal(read(join(out, "shard-0.tsv")).trimEnd().split("\n").length, 3);
    console.log("PASS stopped after first contradiction", request.model);
}
// Use the real bound caller for both signs of the direct-only probability protocol.
for (const [model, exit] of [["junction", 1], ["separate", 0]] as const) {
    const entry = "formal/experimental/f0/frontend/compiled/odds_many/Arms.spock";
    const odds: Unit = {suite: "corpus", id: model, requests: [{entry, model, basis: "control", expected: "unknown"}]};
    const out = join(dir, "unsupported-" + model);
    const direct = {...program, caller: binary, diagnostic: (_: unknown, stderr: string) => {
        assert(stderr.split("\n").includes("exit=" + exit), stderr);
    }};
    await assert.rejects(sweep(out, [odds, units[0]], direct, rev, 1, 0),
        /unsupported sweep schema 11/);
    assert.match(read(join(out, "STOP")), /unsupported sweep schema 11/);
    assert.equal(read(join(out, "shard-0.tsv")).trimEnd().split("\n").length, 2);
    console.log("PASS unsupported v11 stopped without a result", model);
}
for (const message of ["joint clause", "joint undecided duties", "family delivery: Replay(MissingStep(1))", "rule did not fail",
    "unsupported or invalid composition reply: unconfirmed invariant", "unknown failed rule",
    "cover limits", "step request", "family delivery: Identity", "family delivery: Version",
    "family delivery: Scope", "composition request drift", "composition path length",
    "unsupported or invalid composition reply: composition request drift",
    "unsupported or invalid composition reply: composition path length"]) {
    const request = units[1].requests[0];
    assert.equal(diagnosticVerdict("transport refused: " + message, 15, {...request, expected: "unknown"},
        ["exit=1"]), "wrong answer", message);
}
