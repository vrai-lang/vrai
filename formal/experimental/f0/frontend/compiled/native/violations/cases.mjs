// Test expectations only. The checker sees the entry, model and uniform limits.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { writeFileSync } from "node:fs";
import { resolve } from "node:path";
import { fileURLToPath } from "node:url";

function check(run, version, model, position, failures) {
  assert.ifError(run.error);
  assert.equal(run.status, 1, run.stderr + run.stdout);
  const a = JSON.parse(run.stdout);
  assert.equal(a.schema_version, version);
  assert.equal(a.request_id, run.stderr.match(/request_id=([a-f0-9]{64}) /)?.[1]);
  assert.equal(a.model, model);
  assert.equal(a.finding, "violation");
  assert.equal(a.scope, "one_occurrence");
  assert.equal(a.base_safety, "unproved_by_refutation");
  assert.equal(a.other_requirements, "undecided");
  assert.equal(a.position, position);
  assert.ok(failures.some(([i, method, kind]) =>
    i === a.index && method === a.method && kind === a.kind), JSON.stringify(a));
  const step = a.kind === "step";
  assert.equal(a.key, step ? "step_properties" : "properties");
  assert.equal(a.statement, step ? "StepStatementV11.Claim" :
    version === 6 ? "BehaviorStatementV11.Claim" : "BranchStatementV11.Claim");
  const values = a.trace.map(s => s.a[0]);
  assert.equal(values[0], 0);
  if (a.kind === "loop") {
    assert.ok(Number.isInteger(a.back) && a.back >= 0 && a.back < values.length);
    // Weak fairness excludes a final stutter on either alternating state.
    assert.deepEqual(new Set(values.slice(a.back)), new Set([0, 1]));
  } else {
    assert.equal(a.back, null);
    assert.deepEqual(values, a.kind === "start" ? [0] : [0, 1]);
  }
  return a;
}

// The old positive producer still returns the same stop indications.
// These two now have enough evidence for a checked single refutation.
const stopped = new Map([
  ["temporal violation", [6, "impossible", 0, [[1, "State::never_reached", "loop"]]]],
  ["not all starts", [8, "unreachable", 1, [[2, "State::can_two", "start"]]]],
]);

export function checkStopped(signal, version, model, run) {
  const row = stopped.get(signal);
  if (!row) return false;
  assert.deepEqual([version, model], row.slice(0, 2));
  check(run, ...row);
  return true;
}

export function compare() {
  const { NATIVE, NATIVE_SHA256, CARGO_TARGET_DIR, REFUTATIONS } = process.env;
  const caller = resolve(CARGO_TARGET_DIR, "debug/examples/compiled_source");
  const stock = resolve(CARGO_TARGET_DIR, "debug/spock");
  const here = fileURLToPath(new URL(".", import.meta.url));
  const absent = i => [i, "State::absent", "loop"];
  const stays = [1, "stays", "step"];
  const start = i => [i, "State::can_two", "start"];
  const path = i => [i, "State::no_one", "path"];
  const rows = [
    ["joint", 6, "first_bad", 2, [absent(0)]],
    ["joint", 6, "middle_bad", 2, [absent(1)]],
    ["joint", 6, "last_bad", 2, [absent(2)]],
    ["joint", 6, "twice_bad", 2, [absent(0), absent(1)]],
    ["joint", 6, "broken_rule", 2, [stays]],
    ["joint", 8, "bad_start", 0, [start(1)]],
    ["joint", 8, "bad_path", 0, [path(0)]],
    ["joint", 8, "two_fail", 0, [start(0), path(1)]],
    ["joint", 8, "branch_step", 3, [stays]],
    ["../duties", ...stopped.get("temporal violation")],
    ["../paths", ...stopped.get("not all starts")],
    ["../duties", 6, "repeated", 0, []],
    ["../paths", 8, "three", 1, []],
  ];
  console.log("EXPECT ordinary 13 / caller 1 for each listed failure, otherwise both 0",
    JSON.stringify(rows));
  const answers = [];
  const options = { encoding: "utf8", timeout: 35000 };
  const errors = [];
  for (const [file, version, model, position, failures] of rows) {
    const entry = resolve(here, file + ".spock");
    const ref = spawnSync(stock, ["check", entry, "--model", model, "--json",
      "--no-cache", "--ignore-expect", "--workers", "1", "--local", "--no-config"], options);
    const run = spawnSync(caller, [NATIVE, NATIVE_SHA256, entry, model], options);
    console.log(model, "ordinary", ref.status, "caller", run.status, run.stderr.trim(), run.stdout.trim());
    try {
      assert.ifError(ref.error);
      assert.ifError(run.error);
      assert.equal(ref.status, failures.length ? 13 : 0, ref.stderr + ref.stdout);
      const result = JSON.parse(ref.stdout).outcome;
      console.log("ORDINARY", model, result.kind, result.name);
      if (!failures.length) {
        assert.equal(result.kind, "ok");
        assert.equal(run.status, 0);
        const a = JSON.parse(run.stdout);
        assert.equal(a.schema_version, version);
        assert.equal(a.finding, "holds");
        assert.equal(a.scope, "full");
        continue;
      }
      const step = failures[0][2] === "step";
      assert.equal(result.kind, step ? "step_property" : "property");
      assert.ok(failures.some(([, name]) => (step ? "State::" + name : name) === result.name));
      const a = check(run, version, model, position, failures);
      answers.push([entry, a]);
    } catch (error) {
      console.error("FAILED", model, error.message);
      errors.push(model);
    }
  }
  writeFileSync(REFUTATIONS, JSON.stringify(answers));
  assert.deepEqual(errors, []);
}
