import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";

const [spock, caller, checker, digest] = process.argv.slice(2);
const cases = readFileSync(new URL("expected.txt", import.meta.url), "utf8").trim().split("\n");
assert.equal(cases.length, 9);
function run(program, args, status) {
    const result = spawnSync(program, args, { encoding: "utf8", timeout: 60000, killSignal: "SIGKILL" });
    if (result.error) throw result.error;
    assert.equal(result.status, status, JSON.stringify([program, args, result.status, result.stderr, result.stdout]));
    return JSON.parse(result.stdout);
}
for (const row of cases) {
    const [entry, model, expected] = row.split(" ");
    assert(expected === "safe" || expected === "violation");
    const safe = expected === "safe";
    const ordinary = run(spock, ["check", entry, "--model", model, "--json", "--no-cache",
        "--ignore-expect", "--workers", "1", "--local", "--no-config"], safe ? 0 : 12);
    assert.equal(ordinary.model, model);
    assert.equal(ordinary.outcome.kind, safe ? "ok" : "invariant");
    assert.deepEqual(ordinary.unchecked, []);
    console.log("ORDINARY", row, ordinary.distinct, ordinary.outcome);
    const reply = run(caller, [checker, digest, entry, model], safe ? 0 : 1);
    console.log("NATIVE", row, JSON.stringify(reply));
    assert.equal(reply.model, model);
    assert.equal(reply.schema_version, 1);
    const outcome = reply.outcome[safe ? "accepted_safe" : "accepted_violation"];
    assert.equal(outcome.scope, "full");
    if (safe) assert.equal(outcome.states, ordinary.distinct);
    else {
        assert.equal(outcome.failure, "false");
        assert.equal(outcome.slot, 0);
    }
}
