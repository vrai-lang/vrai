// Exercise exactly the snapshot used by the caller. Never start a checker.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFileSync, writeSync } from "node:fs";
import { join } from "node:path";
import { errorFingerprint, finish } from "./journal.ts";
import { revision, verifyBinding } from "./binding.ts";
import { inventory, object, read, sha } from "./cases.ts";
import { diagnosticVerdict } from "./observe.ts";

const dir = process.argv[2];
const caller = join(dir, "compiled_source");
const binding = object(JSON.parse(read(join(dir, "binding.json"))));
verifyBinding(binding, revision());
assert.equal(binding.caller, sha(readFileSync(caller)));
const requests = inventory().flatMap(u => u.requests.map(r => ({ id: u.id, ...r })));
assert.equal(requests.length, 1204);
let errors = 0, last = "", streak = 0, toolErrors = 0;
for (const [i, r] of requests.entries()) {
    if (i % 100 === 0) console.log(new Date().toISOString(), "scanning", i + 1, "of", requests.length);
    const result = spawnSync(caller, ["--source-only", r.entry, r.model],
        { encoding: "utf8", timeout: 30000, maxBuffer: 16 * 1024 * 1024 });
    if (!result.error && !result.stdout && result.status === 2 && result.stderr === "source ready\n") {
        streak = 0;
        continue;
    }
    const message = [result.error?.message, result.signal, result.stdout, result.stderr.replace(/\n$/, "")]
        .filter(Boolean).join("\n");
    const verdict = result.error || result.signal || result.stdout ? "crash" : diagnosticVerdict(message, result.status, r, []);
    const row = JSON.stringify({ index: i + 1, ...r, verdict, exit: result.status, message, digest: sha(message) });
    writeSync(1, "SOURCE " + row + "\n");
    if (result.status === 150 && ["error as expected", "source error", "missing", "refusal"].includes(verdict)) {
        errors++;
        streak = 0;
    } else {
        assert.notEqual(verdict, "changed input", row);
        toolErrors++;
        const key = errorFingerprint(verdict, message, String(result.status));
        streak = last === key ? streak + 1 : 1;
        last = key;
        assert(streak < 10, "ten identical source scan failures: " + row);
    }
}
assert.equal(binding.caller, sha(readFileSync(caller)), "caller changed in scan");
console.log("SOURCE complete", requests.length, "exit150", errors, "scan tool errors", toolErrors);
process.exitCode = finish([{ toolErrors }]);
