import test from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const { CARGO_TARGET_DIR, NATIVE, NATIVE_SHA256, QUESTIONS, TMPDIR } = process.env;
const bin = join(CARGO_TARGET_DIR, "debug");
const source = readFileSync(QUESTIONS, "utf8");
const ops = {
  can_left: "positively_exists", can_right: "positively_exists",
  every_left: "positively_all", sure_left: "almost_surely",
};
const four = ["can_left", "every_left", "sure_left", "can_left"];

function call(path, args, status) {
  const result = spawnSync(path, args, { encoding: "utf8", timeout: 35000, maxBuffer: 16 << 20 });
  if (result.error) throw result.error;
  assert.equal(result.status, status, JSON.stringify({ args, expected: status, ...result }));
  return result.stdout;
}

// Ordinary Spock can stop at the first failure. Ask it independently about
// each position on the same graph, including any repeated formula.
function oracle(model, prop, index, expected) {
  const root = model + "_slot_" + index;
  const file = join(TMPDIR, "oracle.spock");
  writeFileSync(file, source + "\nmodel " + root + " { .." + model +
    "; properties = [State::" + prop + "]; }\n");
  const yes = expected === "yes";
  const report = JSON.parse(call(join(bin, "spock"), [
    "check", "--no-config", "--no-gpu", "--local", "--json", "--exact", "--workers", "1",
    "--no-cache", "--ignore-expect", "--model", root, file,
  ], yes ? 0 : 13));
  assert.equal(report.model, root);
  assert.ok(report.distinct > 0);
  assert.deepEqual(report.unchecked, []);
  if (yes) {
    assert.deepEqual(report.outcome, { kind: "ok" });
    return null;
  }
  assert.deepEqual(report.outcome, { kind: "property", name: "State::" + prop });
  assert.equal(report.trace_kind, "probability_initial");
  assert.equal(report.trace.length, 1);
  return report.trace[0].state.n;
}

function native(model, code) {
  return call(join(bin, "examples", "compiled_source"), [NATIVE, NATIVE_SHA256, QUESTIONS, model], code);
}

function check(model, props, signs, omitted = []) {
  const result = JSON.parse(native(model, signs.includes("no") ? 1 : 0));
  assert.equal(result.schema_version, 11);
  assert.equal(result.build, NATIVE_SHA256);
  assert.equal(result.experimental && result.unsigned, true);
  assert.equal(result.scope, "fixed model");
  assert.equal(result.model, model);
  assert.equal(result.all_decided, true);
  assert.deepEqual(result.pending, []);
  assert.deepEqual(result.omitted, omitted);
  assert.equal(result.all_settings_included, omitted.length === 0);
  assert.equal(result.fully_checked, omitted.length === 0);
  assert.equal(result.base_safety, "checked");
  const failed = signs.includes("no");
  assert.equal(result.verdict, omitted.length ? "partially checked, fails" :
    failed ? "fully checked, fails" : "fully checked, passes");
  const checks = [{ kind: "no_step_fault", result: "pass" }];
  if (model === "checked_defaults") checks.push({ kind: "no_deadlock", result: "pass" });
  if (model === "explicit_checks") {
    checks.push({ kind: "assumption", position: 4, index: 0, result: "pass" });
    for (const index of [0,1]) checks.push({ kind: "invariant", position: 5, index, result: "pass" });
  }
  assert.equal(result.answers.length, props.length);
  for (const [index, prop] of props.entries()) {
    const a = result.answers[index];
    const sign = signs[index];
    assert.equal(a.result, sign);
    assert.equal(a.position, 3);
    assert.equal(a.index, index);
    assert.equal(a.operator, ops[prop]);
    checks.push({ kind: "probability", position: 3, index, operator: ops[prop],
      result: sign === "no" ? "failure" : "pass" });
    if (sign === "yes") assert.equal(a.start, null);
    else {
      assert.equal(a.start.k, 0);
      assert.equal(a.start.a.length, 1);
    }
    if (!omitted.length) {
      const start = oracle(model, prop, index, sign);
      // Both starts lose the almost-sure question in second_start.
      if (model === "second_start" && prop === "sure_left") {
        assert.ok([0,2].includes(a.start.a[0]) && [0,2].includes(start));
      } else if (sign === "no") assert.deepEqual(a.start.a, [start]);
    }
    if (model === "one_losing_start") assert.deepEqual(a.start.a, [2]);
  }
  assert.deepEqual(result.required_checks, checks);
  console.log("PASS", model, result.verdict, result.answers.map(a => [a.index,a.result,a.start?.a]));
}

function example(model, ...args) {
  test(model, () => check(model, ...args));
}

example("junction", four, ["yes","yes","no","yes"]);
example("separate", ["can_left","can_right"], ["yes","yes"]);
example("second_start", four, ["no","no","no","no"]);
example("first_no", ["sure_left","can_left","every_left"], ["no","yes","yes"]);
example("middle_no", ["can_left","sure_left","every_left"], ["yes","no","yes"]);
example("last_no", ["can_left","every_left","sure_left"], ["yes","yes","no"]);
example("one_losing_start", ["can_left","every_left"], ["no","no"]);
example("checked_defaults", ["can_left","can_left"], ["yes","yes"]);
example("explicit_checks", four, ["yes","yes","no","yes"]);
example("with_expect", four, ["yes","yes","no","yes"], [["expect",4]]);
example("omitted", four, ["yes","yes","no","yes"], [["expect",4],["inductive",5],["hidden",6]]);
example("singleton", ["every_left"], ["yes"]);
for (const name of ["empty_steps","empty_refinements","missing","broken_last","undefined_goal"]) {
  test("refuse " + name, () => assert.equal(native(name, 15), ""));
}
