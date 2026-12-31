// Compare the ordinary raw outcome with the connected caller's publication.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { join } from "node:path";
import { test } from "node:test";
import { callerDigest, callerPin } from "./sweep/binding.ts";
import { read } from "./sweep/cases.ts";
import { category, observe } from "./sweep/observe.ts";

const { NATIVE, NATIVE_SHA256, CARGO_TARGET_DIR } = process.env;
assert(NATIVE && CARGO_TARGET_DIR && NATIVE_SHA256);
assert.equal(callerDigest(read, true), callerPin);
const debug = join(CARGO_TARGET_DIR, "debug");
const caller = join(debug, "examples/compiled_source");
const program = { caller, checker: NATIVE, digest: NATIVE_SHA256,
    limits: {states: 10000, steps: 10000, bytes: 67108864, ms: 30000} };
console.log("native sha256", program.digest, "caller pin", callerPin);

function invoke(executable: string, args: string[]) {
    return spawnSync(executable, args, { encoding: "utf8", timeout: 35000 });
}

const expect = "ci/language_pairs/last/expectations.spock";
const byte = "ci/language_coverage/byte.spock";
const reg = "spock/crates/spock/tests/fixtures/compiled/register.spock";
type Check = [entry: string, model: string, ordinary: "ok" | "step_property" | "invariant",
    version: 1 | 4, position?: number, omitted?: number, slot?: number, length?: number];
const checks: Check[] = [
    // The omitted expectation can label a failure. It cannot justify safety.
    [expect, "step_ok", "ok", 4, 2, 3],
    [expect, "step_bad", "step_property", 4, 2, 3, 0],
    [byte, "wraps_bad", "invariant", 1],
    [byte, "wraps_ok", "ok", 1],
    ["spock/examples/sequence_window.spock", "wrap_safe", "ok", 4, 3],
    ["spock/examples/sequence_window.spock", "clamped_sequence", "step_property", 4, 3, 5, 0],
    [reg, "high", "ok", 1],
    [reg, "drop_high", "invariant", 1],
    [reg, "countdown", "invariant", 1, undefined, undefined, 1, 4],
    [reg, "low", "ok", 4, 2],
    [reg, "drop_low", "step_property", 4, 2, undefined, 1],
    [reg, "graded", "ok", 4, 3, 2],
    [reg, "drop_graded", "step_property", 4, 3, 2, 1],
];

for (const [entry, model, ordinary, version, position, omitted, slot, length] of checks) {
    test(model, () => {
        const stock = invoke(join(debug, "spock"), ["check", entry, "--model", model, "--workers", "1",
            "--max-distinct", "10000", "--no-gpu", "--no-cache", "--no-config", "--local",
            "--ignore-expect", "--json"]);
        assert.ifError(stock.error);
        assert.equal(stock.status, {ok: 0, invariant: 12, step_property: 13}[ordinary], stock.stderr + stock.stdout);
        const outcome = JSON.parse(stock.stdout);
        assert.equal(outcome.model, model);
        assert.equal(outcome.outcome.kind, ordinary);
        const run = invoke(caller, [program.checker, program.digest, entry, model]);
        console.log(model, ordinary, run.status, run.stdout || run.stderr);
        assert.ifError(run.error);
        const unsupported = omitted !== undefined && ordinary === "ok";
        assert.equal(run.status, unsupported ? 15 : ordinary === "ok" ? 0 : 1, run.stderr + run.stdout);
        const reply = JSON.parse(run.stdout);
        assert.equal(reply.statement, version === 4 ? "StepStatementV11.Claim" : "SourceStatementV11.Claim");
        assert.equal(reply.schema_version, version);
        assert.equal(reply.model, model);
        assert.equal(reply.request_id, run.stderr.match(/request_id=([a-f0-9]{64}) /)?.[1]);
        if (unsupported) {
            assert.deepEqual(reply.outcome, {refused: {kind: "unsupported", reason: "projected step safety"}});
        } else if (version === 4) {
            assert.equal(reply.position, position);
            assert.equal(reply.expect, omitted ?? null);
            assert.equal(reply.scope, omitted === undefined ? "full" : "projected");
            assert.equal(reply.kind, ordinary === "ok" ? "safe" : "edge");
            assert.equal(reply.answer.slot, slot);
        } else if (ordinary === "ok") {
            assert.equal(reply.outcome.accepted_safe.scope, "full");
        } else {
            const v = reply.outcome.accepted_violation;
            assert.equal(v.scope, "full");
            assert.equal(v.slot, slot ?? 0);
            assert.equal(v.failure, "false");
            assert.equal(v.trace.length, length ?? 2);
        }
    });
}

test("observer distinguishes an omitted expectation from invalid evidence", async () => {
    const step = await observe(program, {entry: expect, model: "step_ok", expected: "safe", basis: "control"});
    assert.deepEqual([step.verdict, category(step), step.exit], ["refusal", "projection", 15]);
    const wrap = await observe(program, {entry: byte, model: "wraps_bad", expected: "violation", basis: "control"});
    assert.deepEqual([wrap.verdict, wrap.scope, wrap.exit], ["violation", "full", 1]);
});
