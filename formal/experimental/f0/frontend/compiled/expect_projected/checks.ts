// Only this comparison invokes ordinary Spock. No expected answer goes
// into the request. Every example uses the same experimental call.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { join } from "node:path";

const { CARGO_TARGET_DIR, NATIVE, NATIVE_SHA256 } = process.env;
assert(CARGO_TARGET_DIR && NATIVE && NATIVE_SHA256);
const bin = join(CARGO_TARGET_DIR, "debug");
const ordinary = join(bin, "spock");
const caller = join(bin, "examples/compiled_source");
const pins = [NATIVE, NATIVE_SHA256];
const own = "spock/crates/spock/examples/compiled_native/expect.spock";
const pairs = "ci/language_pairs/last/expectations.spock";
const locks = "ci/language_pairs/middle/deadlock.spock";

function run(program: string, args: string[]) {
  const out = spawnSync(program, args, { encoding: "utf8", timeout: 40000, maxBuffer: 16 << 20 });
  assert.ifError(out.error);
  assert.equal(out.signal, null);
  assert(out.status !== null);
  return { exit: out.status, text: out.stdout.trim(), err: out.stderr.trim() };
}

function compare(file: string, model: string) {
  const args = ["check", file, "--model", model, "--local", "--no-config", "--no-cache", "--workers", "1", "--json"];
  const grade = run(ordinary, args);
  const raw = run(ordinary, [...args, "--ignore-expect"]);
  const answer = run(caller, [...pins, file, model]);
  console.log(file, model, "ordinary", grade.exit, "ignore", raw.exit, "native", answer.exit,
    answer.text || answer.err.split("\n").at(-1));
  return { grade, raw, answer };
}

function projected(text: string, exit: number, position: number, version: number) {
  const reply = JSON.parse(text);
  assert.equal(reply.scope, "projected");
  assert.equal(reply.expect, position);
  assert.equal(reply.schema_version, version);
  assert.deepEqual(Object.keys(reply).sort(), [
    "schema_version", "request_id", "model", "statement", "scope", "expect", "duties", "finding",
    ...(version === 3 ? ["labels","place","description"] : []),
  ].sort());
  if (version === 1) {
    if (exit === 0) assert(reply.finding.safe > 0);
    else assert(reply.finding.violation.trace.length > 0);
  } else if (exit === 0) assert.equal(reply.finding, "holds");
  else assert(reply.finding.loop.path.length > reply.finding.loop.back);
  return reply;
}

type Case = [string, string, number, number, number, number];
// File, selection, ordinary grade exit, raw exit, canonical omitted slot, version.
const cases: Case[] = [
  [own, "state_hold", 0, 0, 0, 1], [own, "state_miss", 1, 0, 0, 1],
  [own, "state_fails", 0, 12, 0, 1], [own, "state_surprise", 1, 12, 0, 1],
  [own, "wrong_target", 1, 12, 3, 1],
  [own, "time_hold", 0, 0, 2, 3], [own, "time_miss", 1, 0, 2, 3],
  [own, "time_fails", 0, 13, 2, 3], [own, "time_surprise", 1, 13, 2, 3],
  [own, "time_last", 0, 13, 3, 3],
  [pairs, "invariant_ok", 1, 0, 3, 1], [pairs, "invariant_bad", 0, 12, 3, 1],
  [pairs, "success_ok", 0, 0, 3, 1], [pairs, "success_bad", 1, 12, 3, 1],
  [pairs, "empty_ok", 1, 0, 2, 1],
  [pairs, "property_ok", 1, 0, 3, 3], [pairs, "property_bad", 0, 13, 3, 3],
  [locks, "live_ok", 1, 0, 3, 1], [locks, "live_bad", 0, 11, 3, 1],
];

let errors = 0;
function verify(label: string, check: () => void) {
  try { check(); } catch (e) { errors++; console.error("FAIL", label, e); }
}
const findings = new Map<string, unknown>();
for (const [file, model, normal, actual, position, version] of cases) {
  verify(model, () => {
    const { grade, raw, answer } = compare(file, model);
    assert.equal(grade.exit, normal, grade.text || grade.err);
    assert.equal(raw.exit, actual, raw.text || raw.err);
    assert.deepEqual(JSON.parse(grade.text).outcome, JSON.parse(raw.text).outcome);
    assert.equal(answer.exit, Number(actual !== 0), answer.err);
    const reply = projected(answer.text, answer.exit, position, version);
    if (model === "wrong_target") assert.equal(reply.finding.violation.slot, 1);
    if (version === 3) assert.equal(reply.place.position, position === 2 ? 3 : 2);
    findings.set(model, reply.finding);
  });
}
for (const [a,b] of [["state_hold","state_miss"],["state_fails","state_surprise"],
  ["time_hold","time_miss"],["time_fails","time_surprise"]]) {
  verify(a, () => {
    assert(findings.has(a));
    assert.deepEqual(findings.get(a), findings.get(b));
  });
}
for (const model of ["wrong_name", "time_wrong"]) verify(model, () => {
  const { grade, raw, answer } = compare(own, model);
  assert.deepEqual([grade.exit, raw.exit, answer.exit], [150,150,150]);
  assert.match(answer.err, /cannot lower selected model/);
  assert.match(answer.err, /State::missing/);
  assert.equal(answer.text, "");
});
for (const model of ["filtered","time_filtered","extra"]) verify(model, () => {
  const { grade, raw, answer } = compare(own, model);
  assert.deepEqual([grade.exit, raw.exit], [0, model === "filtered" ? 12 : 0]);
  assert.equal(answer.exit, 15);
  assert.match(answer.err, model === "extra" ? /inductive/ : /Mixed/);
  assert.equal(answer.text, "");
});
verify("empty_bad", () => {
  const { grade, raw, answer } = compare(pairs, "empty_bad");
  assert.deepEqual([grade.exit, raw.exit, answer.exit], [0,150,15]);
  assert.equal(JSON.parse(answer.text).outcome.refused.reason, "no starts");
});
verify("step_bad", () => {
  const { answer } = compare(pairs, "step_bad");
  assert.equal(answer.exit, 1);
  const reply = JSON.parse(answer.text);
  assert.deepEqual([reply.schema_version, reply.scope, reply.expect], [4,"projected",3]);
});

// Separate observations of the previously refused corpus. A refusal is
// allowed, a delivered answer must agree with the raw result.
const corpus = [
  ["examples/escrow_ghost", "leaked_fee"], ["examples/wait_for_deadlock", "unordered_locks"],
  ["examples/protocol_frames", "unchecked_drift"], ["examples/fee_split_rational", "rounding_dust"],
  ["examples/quorum_rational", "half_quorum_splits"], ["examples/fp_drift_vs_rational", "f32_accumulation_drift"],
  ["examples/fp_drift_vs_rational", "f16_overflow_nan"], ["examples/write_options", "seek_quiet"],
  ["examples/write_options", "seek_normal"], ["examples/reset_cause", "seek_completion"],
  ["examples/reset_cause", "seek_withdrawal"], ["specs/packet_sequence", "no_reuse"],
  ["examples/token_bucket_rational", "uncapped_burst"], ["examples/order_pipeline", "unchecked_discount"],
];
for (const [entry, model] of corpus) verify(model, () => {
  const { raw, answer } = compare("spock/" + entry + ".spock", model);
  if (answer.exit === 150) {
    assert.equal(raw.exit, 150);
    assert.equal(answer.text, "");
  } else if (answer.exit === 15) {
    if (answer.text) {
      const refusal = JSON.parse(answer.text).outcome.refused;
      assert(["unsupported", "exhausted"].includes(refusal.kind) && refusal.reason);
    } else if (answer.err.endsWith("transport refused: invalid trace value (UnsupportedType)")) {
      // The child found a violation but Rust could not decode its trace.
      // This is neither an unsupported route nor a delivered answer.
      assert.equal(raw.exit, 12);
      assert.deepEqual(answer.err.split("\n").filter(line => line.startsWith("exit=")), ["exit=1"]);
      console.log("UNDELIVERED", model, "ordinary exit 12, child exit 1, unsupported trace type");
    } else {
      assert.match(answer.err, /^transport refused: unsupported route: mixed duties \(Mixed\)$/m);
      assert.doesNotMatch(answer.err, /^exit=/m);
    }
  } else {
    assert.equal(raw.exit, 12);
    assert.equal(answer.exit, 1);
    const position = JSON.parse(answer.text).expect;
    assert(Number.isSafeInteger(position));
    projected(answer.text, answer.exit, position, 1);
  }
});
assert.equal(errors, 0);
console.log("PASS ordinary and raw comparisons, omissions, refusals and unchanged step delivery");
