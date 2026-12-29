import assert from "node:assert/strict";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { drive, DriveFailure, SpockProtocolError } from "../dist/esm/index.js";

const summary = {
  seeds_run: 1, steps: 0, refused: 0, unsupported: 0, taken: {},
  coverage: {
    actions: [], leaf_actions: [], observed_fields: ["x"], spec_fields: ["x"], stutters: 0,
  },
};
const coverage = {
  failure: "coverage", seed: 0, step: 0, inputs: [], trace: "", message: "missing action",
};

// A protocol-1 peer. Only after the adapter closes its reply pipe can the
// checker finish its own cleanup, emit any late output and choose its status.
function run(t, { done = summary, exit = 0, trailing = "", early = false, noDone = false } = {}) {
  const dir = mkdtempSync(join(tmpdir(), "drive-terminal-"));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const spockBin = join(dir, "spock.mjs");
  writeFileSync(spockBin, `#!/usr/bin/env node
import assert from "node:assert/strict";
import { createInterface } from "node:readline";

const timeout = setTimeout(() => process.exit(99), 5000);
const replies = createInterface({ input: process.stdin })[Symbol.asyncIterator]();
if (!${early}) {
  console.log(JSON.stringify({ protocol: 1, inputs: [] }));
  console.log(JSON.stringify({ start: { seed: 0 } }));
  assert.deepEqual(JSON.parse((await replies.next()).value), { state: { x: 1 } });
}
if (${noDone}) process.exit(150);
console.log(JSON.stringify(${JSON.stringify({ done })}));
assert.equal((await replies.next()).done, true);
process.stdout.write(${JSON.stringify(trailing)}, () => clearTimeout(timeout));
const exit = ${JSON.stringify(exit)};
if (typeof exit === "string") process.kill(process.pid, exit);
else process.exitCode = exit;
`, { mode: 0o755 });

  return drive("spec.spock", () => ({ observe: () => ({ x: 1 }) }), {
    spockBin, seeds: { start: 0, end: 1 }, steps: 0,
  });
}

test("failure to spawn the checker rejects as a protocol error", async (t) => {
  const dir = mkdtempSync(join(tmpdir(), "drive-noexec-"));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const spockBin = join(dir, "spock");
  writeFileSync(spockBin, "", { mode: 0o600 });
  await assert.rejects(drive("spec.spock", () => assert.fail("unexpected start"), { spockBin }),
    SpockProtocolError);
});

test("a complete report and exit 0 succeed after stdin EOF", async (t) => {
  assert.deepEqual(await run(t), {
    seedsRun: 1, steps: 0, refused: 0, unsupported: 0, taken: {}, coverage: summary.coverage,
  });
});

test("exit 150 after a success report rejects with the actual status", async (t) => {
  await assert.rejects(run(t, { exit: 150 }), { name: "SpockProtocolError", exitCode: 150 });
});

test("a signal after a success report rejects with the signal", async (t) => {
  await assert.rejects(run(t, { exit: "SIGTERM" }), {
    name: "SpockProtocolError", exitCode: null, message: /SIGTERM/,
  });
});

test("EOF before done retains the child status", async (t) => {
  await assert.rejects(run(t, { noDone: true }), { name: "SpockProtocolError", exitCode: 150 });
});

test("empty done cannot stand in for a summary", async (t) => {
  await assert.rejects(run(t, { done: {} }), SpockProtocolError);
});

test("an unsolicited success cannot replace a drive session", async (t) => {
  await assert.rejects(run(t, { early: true }), SpockProtocolError);
});

for (const key of Object.keys(summary)) {
  test(`a success report requires ${key}`, async (t) => {
    const done = { ...summary };
    delete done[key];
    await assert.rejects(run(t, { done }), SpockProtocolError);
  });
}

for (const [name, done] of [
  ["negative count", { ...summary, refused: -1 }],
  ["zero seeds", { ...summary, seeds_run: 0 }],
  ["invalid action count", { ...summary, taken: { put: "1" } }],
  ["missing coverage fields", { ...summary, coverage: {} }],
  ["unknown failure", { failure: "unexpected" }],
  ["mixed failure and success", { ...summary, ...coverage }],
  ["failure details without a failure kind", { ...summary, message: "failed" }],
]) {
  test(`rejects ${name}`, async (t) => {
    await assert.rejects(run(t, { done, exit: done.failure ? 16 : 0 }), SpockProtocolError);
  });
}

for (const [name, trailing] of [
  ["duplicate done", JSON.stringify({ done: summary }) + "\n"],
  ["conflicting done", JSON.stringify({ done: coverage }) + "\n"],
  ["another request", '{"start":{"seed":1}}\n'],
  ["unterminated output larger than a pipe", "x".repeat(1024 * 1024)],
]) {
  test(`rejects ${name} after done`, async (t) => {
    await assert.rejects(run(t, { trailing }), { name: "SpockProtocolError", exitCode: 0 });
  });
}

test("a coverage failure conflicts with exit 0", async (t) => {
  await assert.rejects(run(t, { done: coverage }), { name: "SpockProtocolError", exitCode: 0 });
});

test("coverage with exit 16 remains a drive failure", async (t) => {
  await assert.rejects(run(t, { done: coverage, exit: 16 }), (e) =>
    e instanceof DriveFailure && e.failure === "coverage" && e.exitCode === 16);
});

test("spec failure with exit 150 can precede the protocol greeting", async (t) => {
  const done = { failure: "spec", message: "cannot load spec" };
  await assert.rejects(run(t, { done, exit: 150, early: true }), (e) =>
    e instanceof DriveFailure && e.failure === "spec" && e.exitCode === 150);
});
