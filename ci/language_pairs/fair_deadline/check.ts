// Experimental installed-command controls for deadline.fair. No coverage credit.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";

const binary = process.argv[2];
if (!binary || process.argv.length !== 3) {
    console.error("expected the feature-enabled spock binary");
    process.exit(2);
}
const local = ["--local", "--no-cache", "--no-config", "--workers", "1"];
const flag = "--experimental-fair-deadline";
const certificate = "--experimental-source-certificate";
const joint = [flag, certificate];
const occurrence = { position: 3, index: 0 };
const clause = { position: 2, index: 0 };

type Case = {
    file: string;
    model: string;
    name: string;
    bound: number;
};
type Miss = { prefix: number[]; states: number[]; back: number | null };
type Answer = "verified-full" | "unverified" | Miss;

const boundary = "ci/language_pairs/fair_deadline/boundary.spock";
const cycle = "ci/language_pairs/fair_deadline/fair_cycle.spock";
const two = { file: boundary, model: "path_two", name: "State::timely", bound: 2 };
const zero = { file: boundary, model: "path_zero", name: "State::immediate", bound: 0 };
const parked = { file: boundary, model: "parked", name: "State::waiting", bound: 1 };
const weak = { file: cycle, model: "cycle_weak", name: "State::quick", bound: 2 };
const strong = { ...weak, model: "cycle_strong" };

function isObject(value: unknown): value is Record<string, unknown> {
    return typeof value === "object" && value !== null && !Array.isArray(value);
}

function object(value: unknown) {
    assert(isObject(value), "expected a JSON object");
    return value;
}

function invoke(c: Case, flags: string[], exit: number) {
    const args = ["check", c.file, "--model", c.model, "--json", ...flags];
    const proc = spawnSync(binary, args, { encoding: "utf8", timeout: 1_800_000 });
    console.log(args.join(" "), "expected", exit, "actual", proc.status);
    if (proc.stderr) console.error(proc.stderr);
    console.log(proc.stdout);
    if (proc.error) throw proc.error;
    assert.equal(proc.status, exit, "unexpected command exit");
    const certified = flags.includes(certificate);
    if (certified) {
        assert.match(proc.stdout, /^[^\r\n]+\n$/, "expected one complete verdict line");
    }
    const data: unknown = JSON.parse(proc.stdout);
    const output = object(data);
    assert.equal(output.model, c.model);
    if (exit === 150) {
        assert(!("receipt" in output), "receipt on refusal");
        const result = object(certified ? output.result : output.outcome);
        assert(!("receipt" in result), "receipt on refusal");
        if (certified) assert.equal(result.status, "unverified");
    }
    return output;
}

function closedStdout(c: Case, extra: string[] = []) {
    // Close the reader before exec so the writer sees EPIPE regardless of scheduling.
    const launch = `
import os, sys
reader, writer = os.pipe()
os.close(reader)
os.dup2(writer, 1)
os.close(writer)
os.execv(sys.argv[1], sys.argv[1:])
`;
    const proc = spawnSync("python3", ["-I", "-c", launch, binary, "check", c.file,
        "--model", c.model, "--json", ...joint, ...extra], { encoding: "utf8", timeout: 1_800_000 });
    if (proc.error) throw proc.error;
    assert.equal(proc.status, 150, proc.stderr);
    assert.doesNotMatch(proc.stderr, /panicked/);
    console.log(c.model, ...extra, "closed stdout", proc.status);
}

function checkOrdinary(c: Case, answer: Answer, output: Record<string, unknown>) {
    assert.equal(output.file, c.file);
    const outcome = object(output.outcome);
    if (typeof answer === "string") {
        assert.deepEqual(outcome, { kind: answer === "verified-full" ? "ok" : "unverified" },
            "wrong ordinary outcome");
        return;
    }
    assert.equal(outcome.kind, "property");
    assert.equal(outcome.name, c.name);
    const w = object(outcome.witness);
    assert.deepEqual(w.property, occurrence);
    assert.equal(w.ending, "Prefix");
    assert.equal(w.back_to, null);
    assert.deepEqual([w.t, w.far], [0, answer.prefix.length - 1]);
    assert(Array.isArray(w.history));
    assert.deepEqual(w.history, answer.prefix.map((Int, index) => ({
        action: index === 0 ? null : 1, args: [], fields: [{ Int }],
    })), "wrong ordinary prefix");
}

function jointResult(c: Case, exit: number, extra: string[] = []) {
    const out = invoke(c, [...joint, ...extra], exit);
    assert.equal(out.experimental, true);
    assert.equal(out.unsigned, true);
    assert(!("test_grade" in out));
    return object(out.result);
}

function refused(result: Record<string, unknown>, reason: string) {
    assert.deepEqual(result, { status: "unverified", reason });
}

function checkMiss(raw: unknown, expected: Miss) {
    const miss = object(raw);
    const named = (n: number) => ({ n });
    assert.deepEqual(miss.prefix, expected.prefix.map(named), "wrong receipt prefix");
    assert.deepEqual([miss.t, miss.far], [0, expected.prefix.length - 1]);
    assert.deepEqual(miss.lasso, { states: expected.states.map(named), back: expected.back });
}

function pair(c: Case, answer: Answer) {
    const plain = invoke(c, local, 150);
    const error = object(plain.outcome);
    assert.equal(error.kind, "error");
    assert(typeof error.message === "string" && error.message.includes("model fairness"));

    const exit = answer === "verified-full" ? 0 : answer === "unverified" ? 150 : 1;
    const ordinary = invoke(c, [flag, ...local], exit);
    checkOrdinary(c, answer, ordinary);
    const result = jointResult(c, exit);
    if (answer === "unverified") {
        refused(result, "ordinary deadline refused: Unverified");
        return;
    }

    assert.deepEqual(result.ordinary, ordinary);
    const receipt = object(result.receipt);
    const status = answer === "verified-full" ? answer : "refuted";
    assert.equal(result.status, status);
    assert.equal(receipt.status, status);
    assert.equal(receipt.statement, "FairDeadlineStatementV11.Claim");
    assert.equal(receipt.model, c.model);
    for (const digest of [receipt.request, receipt.evidence]) {
        assert(typeof digest === "string" && /^[0-9a-f]{64}$/.test(digest));
    }
    const duties = object(receipt.duties);
    assert.equal(duties.name, c.name);
    assert.equal(duties.bound, c.bound);
    assert.deepEqual(duties.property, occurrence);
    assert.deepEqual(duties.predicates, [0, 1]);
    assert.deepEqual(duties.invariants, []);
    assert.deepEqual(duties.refinements, []);
    assert.equal(duties.steps, null);
    assert.deepEqual(duties.written, [clause]);
    assert.deepEqual(duties.instances, [{ clause, strong: false, names: [], values: [] }]);
    if (answer === "verified-full") {
        assert.equal(receipt.miss, null);
    } else {
        checkMiss(receipt.miss, answer);
    }
    return { ordinary, receipt };
}

// Probe both signs before expanding. A refusal cannot pass either comparison.
pair(two, "verified-full");
const crossing = pair(zero, { prefix: [0, 1], states: [0, 1, 2], back: null });
assert(crossing);
assert.throws(() => checkOrdinary(zero, "verified-full", crossing.ordinary), /wrong ordinary outcome/);
console.log("Rejected swapped expectation");
refused(jointResult(zero, 150, ["--reduce"]), "incompatible option reduce");
closedStdout(two);
closedStdout(zero);
closedStdout(zero, ["--reduce"]);

pair(parked, { prefix: [0], states: [0], back: null });
// The suffix starts at the final 1. Its changing edge goes to 0 and closes back to that 1.
const repeated: Miss = { prefix: [0, 1, 0, 1], states: [0, 1, 0, 1, 0], back: 3 };
const observed = pair(weak, repeated);
assert(observed);
const altered = object(structuredClone(observed.receipt.miss));
assert(Array.isArray(altered.prefix));
altered.prefix.splice(2, 1);
assert.throws(() => checkMiss(altered, repeated), /wrong receipt prefix/);
console.log("Rejected deleted repeated state");
pair(strong, "unverified");
console.log("All five experimental deadline pairs passed");
