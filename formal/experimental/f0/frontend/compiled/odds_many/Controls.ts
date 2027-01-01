// The CLI report is a dynamic boundary. A parser or a runtime failure
// cannot serve as a counterexample to a contract invariant.
import { spawnSync } from "node:child_process";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import assert from "node:assert/strict";

const [binary, dir] = process.argv.slice(2);
const source = readFileSync("Contract.spock", "utf8");
const file = join(dir, "check.spock");
function verify(text: string, model: string, reason?: string, property?: string) {
  writeFileSync(file, text);
  const result = spawnSync(binary, [
    "check", "--no-config", "--no-gpu", "--local", "--json", "--exact", "--workers", "1", "--no-cache",
    "--ignore-expect", "--model", model, file,
  ], { encoding: "utf8", timeout: 90000, maxBuffer: 8 * 1024 * 1024 });
  if (result.error) throw result.error;
  process.stdout.write(result.stdout);
  process.stderr.write(result.stderr);
  assert.equal(result.status, reason ? 12 : property ? 13 : 0, model);
  const reply: unknown = JSON.parse(result.stdout);
  assert.ok(reply && typeof reply === "object" && "model" in reply &&
    "distinct" in reply && typeof reply.distinct === "number" && "outcome" in reply &&
    "trace" in reply && Array.isArray(reply.trace) && "unchecked" in reply);
  assert.equal(reply.model, model);
  assert.ok(reply.distinct > 0);
  assert.deepEqual(reply.unchecked, []);
  if (reason) {
    assert.deepEqual(reply.outcome, {kind: "invariant", name: "Run::" + reason});
    assert.ok(reply.trace.length >= 2);
  } else if (property) {
    assert.deepEqual(reply.outcome, {kind: "property", name: "State::" + property});
    assert.ok("trace_kind" in reply && reply.trace_kind === "probability_initial");
    assert.equal(reply.trace.length, 1);
  } else {
    assert.deepEqual(reply.outcome, {kind: "ok"});
  }
  console.log("PASS", model, reason ?? property ?? "all", reply.distinct, reply.trace.length);
}

let failures = 0;
function check(text: string, model: string, reason?: string, property?: string) {
  try {
    verify(text, model, reason, property);
  } catch (err) {
    failures++;
    console.error("FAIL", model, err);
  }
}
check(source, "varied");
check(source, "corruptions");

// Refute each absence predicate with a concrete, complete trace. These
// vectors are test expectations, never inputs to the acceptance transition.
function reachable(name: string, arms: string, wait: boolean, starts: number[],
                   questions: number[], losses: number[]) {
  assert.equal(questions.length, losses.length);
  const witness = [
    "self.phase == Complete", "self.w.arms == " + arms,
    "self.w.wait == " + wait, "self.w.starts == {" + starts.join() + "}",
    "self.answers.len() == " + losses.length,
    ...losses.map((v, i) => "self.answers[" + i + "].loss == " + v),
    ...questions.map((q, i) => "self.answers[" + i + "].tag == key(" + i + "," + q + ")")
  ].join(" && ");
  const test = `
impl Run { fn absent(self) -> Bool { !(${witness}) } }
model ${name} {
    ..varied;
    const MAX_LEN = 0;
    const EXTRA = { [${questions.join()}] };
    invariants = [Run::absent];
}`;
  check(source + test, name, "absent");
}
const split = "{{1,2}}";
reachable("junction", split, false, [0], [0,2,4,0], [-1,-1,0,-1]);
reachable("waiting", split, true, [0], [0,2,4,0], [-1,0,0,-1]);
reachable("reordered", split, false, [0], [4,0,0,2], [0,-1,-1,-1]);
reachable("separate", "{{1,3},{2,4}}", false, [0], [0,1], [-1,-1]);
reachable("second_start", split, false, [0,2], [0,2,4,0], [2,2,0,2]);
reachable("mixed_starts", split, false, [0,2], [0,1], [2,-1]);

// Each deletion or substitution must refute its dedicated invariant,
// with the same invariant checked first on the unchanged bounded model.
function mutate(test: string, damage: string, invariant: string, before: string, after: string) {
  assert.equal(source.split(before).length, 2, before);
  const fixture = `
model ${test} {
    ..corruptions;
    const FAULTS = {${damage}};
    invariants = [Run::${invariant}];
}`;
  check(source.replace(before, after) + fixture, test, invariant);
}
mutate("missing_starts", "Clean", "has_start", "if self.w.starts.len() == 0", "if false");
mutate("empty_list", "Clean", "nonempty", "i > 0 &&", "true &&");
mutate("missing", "Short", "every_question", "i > 0 && i == self.qs.len()", "i > 0");
mutate("extra", "Extra", "no_surplus", "&& i == self.evidence.len()", "&& true");
mutate("cross", "Crossed", "own_index", "p.tag.idx == i", "true");
mutate("duplicate", "Reused", "each_once", "p.tag.idx == i", "true");
mutate("shift", "Shifted", "own_setting", "p.tag.pos == 3", "true");
mutate("foreign", "Foreign", "own_model", "p.source == self.w", "true");
mutate("goal_change", "OtherGoal", "own_goal", "p.tag.code % 2 == q % 2", "true");
mutate("operator_change", "OtherOp", "own_op", "p.tag.code / 2 == q / 2", "true");
mutate("goal_fault", "Undefined", "defined_goals", "&& p.defined", "&& true");
mutate("broken_edge", "OpenEdge", "closed_graph", "&& p.closed", "&& true");
mutate("forged", "BadRegion", "checked", "(all s in 0..5 { (s in p.region) == win(self.w, q, s) })", "true");
mutate("first_only", "Overclaim", "every_start", "all s in self.w.starts { s in p.region }", "0 in p.region");
mutate("not_a_start", "NonStart", "real_start", "p.loss in self.w.starts &&", "true &&");
mutate("not_a_loss", "GoodStart", "actually_lost", "&& !(p.loss in p.region)", "&& true");
mutate("early", "Clean", "all_checked", "cursor: i+1,", "phase: Complete, cursor: i+1,");
mutate("swap", "Clean", "ordered", "let tag = key(i, self.qs[i]);",
       "let tag = key(self.qs.len()-1-i, self.qs[i]);");
mutate("collapse", "Clean", "multiplicity", "answers: self.pending",
       "answers: if i == 2 && self.qs[0] == self.qs[1] { [self.pending[0]] } else { self.pending }");
mutate("erase_mixed", "Clean", "preserves", "answers: self.pending",
       "answers: if i == 2 && (self.pending[0].loss == -1) != (self.pending[1].loss == -1) { [self.pending[0], self.pending[0]] } else { self.pending }");
mutate("grade_decides", "Clean", "independent", "Reply { tag, loss }",
       "Reply { tag, loss: if expectation { -1 } else { loss } }");
mutate("refusal_as_loss", "Short", "no_publication", "phase: Rejected, answers: []",
       "phase: Rejected, answers: [Reply { tag: key(0, self.qs[0]), loss: 0 }]");
mutate("discard_failure", "Clean", "no_silent_loss", "if self.accepts(p)", "if self.accepts(p) && p.loss == -1");

// Independently ask upstream about each property. The upstream CLI can
// stop at the first failure in a list, so these are singleton oracles.
const arms = readFileSync("Arms.spock", "utf8");
function oracle(base: string, props: string[], expected: boolean[]) {
  assert.equal(props.length, expected.length);
  for (const [i, prop] of props.entries()) {
    const name = base + "_slot_" + i;
    const text = arms + "\nmodel " + name + " { .." + base +
      "; properties = [State::" + prop + "]; }\n";
    check(text, name, undefined, expected[i] ? undefined : prop);
  }
}
const repeated = ["can_left", "every_left", "sure_left", "can_left"];
oracle("junction", repeated, [true, true, false, true]);
oracle("waiting", repeated, [true, false, false, true]);
oracle("second_start", repeated, [false, false, false, false]);
oracle("separate", ["can_left", "can_right"], [true, true]);
assert.equal(failures, 0);
