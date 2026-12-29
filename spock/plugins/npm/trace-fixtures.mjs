// Exercise the installed adapters at their subprocess boundary with RFD0008 reports.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

const golden = fileURLToPath(new URL("../../crates/spock/tests/golden/trace/", import.meta.url));
const read = (name) => readFileSync(join(golden, name), "utf8");
export const spec = join(golden, "golden.spock");
export const input = read("matches.jsonl");

function report(name, version) {
  const doc = JSON.parse(read(name + ".json"));
  doc.version = version;
  if (version < 3) {
    delete doc.unchecked;
    delete doc.outcome.outside_bounds;
  }
  if (version === 1) {
    delete doc.mode;
    delete doc.search;
  }
  return doc;
}

export function fixture() {
  const dir = mkdtempSync(join(tmpdir(), "trace-"));
  const bin = join(dir, "spock");
  return {
    emit({ stdout, status }) {
      writeFileSync(join(dir, "report"), stdout);
      writeFileSync(bin, `#!/bin/sh
read -r first || exit 98
cat >/dev/null
cat "\${0%/*}/report"
exit ${status}
`, { mode: 0o700 });
      return bin;
    },
    gated() {
      writeFileSync(bin, '#!/bin/sh\nexec "$SPOCK_BIN" "$@" --require-all-actions\n', { mode: 0o700 });
      return bin;
    },
    close: () => rmSync(dir, { recursive: true, force: true }),
  };
}

const pairs = [
  ["matches", 0], ["invariant", 12], ["step_property", 13], ["diverges", 14],
  ["coverage", 16], ["gate_failed", 16], ["error", 150],
];
const statuses = [0, 2, 12, 13, 14, 16, 17, 18, 20, 150, 99];

export function matrix(tear) {
  const cases = [];
  function add(name, doc, status, valid = false) {
    const stdout = typeof doc === "string" ? doc : JSON.stringify(doc);
    const expected = valid ? JSON.parse(stdout) : null;
    if (expected?.outcome.kind === "gate_failed") expected.outcome.kind = "coverage";
    cases.push({ name, stdout, status, expected });
  }

  const match = report("matches", 3);
  for (const version of [undefined, null, true, false, "1", "2", "3", 0, -1, 4, 1.5, 2.9, 3.1, 4294967297, [], {}]) {
    add(`M2 version ${JSON.stringify(version)}`, { ...match, version }, 0);
  }
  // Older engines discard numeric spelling before invoking the reviver.
  const hasSource = JSON.parse("1", (_, value, context) => context?.source === "1");
  for (const token of ["1.0", "2.0", "3.0", "1e0"]) {
    add("M2 token " + token, JSON.stringify(match).replace('"version":3', '"version":' + token), 0, !hasSource);
  }
  for (const raw of ["", "{", "null", "[]", "1", JSON.stringify(match).slice(0, -1),
                     JSON.stringify(match) + "{}", JSON.stringify(match) + "]"]) {
    add("M3 malformed " + raw.slice(-12), raw, 0);
  }

  for (const v of [1, 2, 3]) {
    const ok = report("matches", v);
    const error = report("error", v);
    for (const [kind, exit] of pairs) {
      const doc = report(kind === "coverage" ? "gate_failed" : kind, v);
      doc.outcome.kind = kind;
      if (exit === 16) doc.outcome.errors.push("second diagnostic");
      if (exit === 150) doc.model = null;
      for (const status of statuses) {
        const valid = status === exit || (tear && kind === "error" && status === 2);
        add(`${valid ? "M1" : "M5"} v${v} ${kind}/${status}`, { ...doc, extra: true }, status, valid);
      }
      if (kind !== "error") {
        for (const model of [undefined, "other"]) {
          add(`M5 v${v} ${kind} model=${model}`, { ...doc, model }, exit);
        }
      }
      if (exit === 16) {
        for (const errors of [undefined, null, [], "oops", ["first", 2]]) {
          add(`M4 v${v} ${kind} errors=${JSON.stringify(errors)}`, { ...doc, outcome: { kind, errors } }, 16);
        }
      }
    }
    for (const outcome of [undefined, null, 1, [], {}, ...[null, 0, [], ["matches"], "bogus", "skipped"].map(kind => ({ kind }))]) {
      add(`M3 v${v} outcome=${JSON.stringify(outcome)}`, { ...ok, outcome }, 0);
    }
    for (const message of [undefined, null, 42]) {
      add(`M4 v${v} message=${message}`, { ...error, outcome: { kind: "error", message } }, 150);
    }
    add(`M4 v${v} missing kind`, { ...error, outcome: { message: "failed" } }, 150);

    const budget = { ...error.outcome, cause: "budget" };
    for (const status of [20, 150, 2, 0]) {
      add(`M6 v${v} budget/${status}`, { ...error, outcome: budget }, status);
    }
    for (const patch of [{ message: undefined }, { kind: undefined }, { cause: null }, { cause: "other" }, { cause: 42 }]) {
      add(`M6 v${v} invalid ${Object.keys(patch)}=${Object.values(patch)}`, { ...error, outcome: { ...budget, ...patch } }, 20);
    }
    add(`M6 v${v} misplaced budget`, { ...ok, outcome: { kind: "matches", cause: "budget" } }, 0);
    add(`M6 v${v} ordinary limit`, { ...error, outcome: { kind: "error", message: "more than 1 state" } }, 150, true);
    for (const cause of [false, 42, [], {}, null, "", "other"]) {
      add(`M6 v${v} error/150 cause=${JSON.stringify(cause)}`,
          { ...error, outcome: { ...error.outcome, cause } }, 150, cause === null || typeof cause === "string");
    }

    const divergence = report("diverges", v);
    const [miss] = divergence.outcome.misses;
    miss.why.candidates = 2;
    miss.why.allowed = [miss.why.step];
    divergence.outcome.states = 4;
    divergence.outcome.misses = [miss, miss, miss];
    add(`M7 v${v} sampled`, divergence, 14, true);
    add(`M7 v${v} malformed coverage`, { ...ok, coverage: { ...ok.coverage, actions: "bad" } }, 0);

    for (const field of ["states", "matched", "most", "generated"]) {
      for (const value of [-1, 0.5, "1", null, true, [], {}]) {
        add(`M8 v${v} matches ${field}=${JSON.stringify(value)}`, { ...ok, [field]: value }, 0);
      }
      // Preserve the wire token. The u64 maximum and its successor round to the same Number.
      const wire = JSON.stringify({ ...ok, [field]: "COUNT" });
      for (const token of ["-0", "1.0", "1e0", "1.00000000000000001", "18446744073709551616"]) {
        add(`M8 v${v} matches ${field}=${token}`, wire.replace('"COUNT"', token), 0);
      }
      add(`M8 v${v} maximum ${field}`, wire.replace('"COUNT"', "18446744073709551615"), 0, true);
      add(`M8 v${v} omitted ${field}`, { ...ok, [field]: undefined }, 0, true);
      add(`M8 v${v} divergence ${field}`, { ...divergence, [field]: -1 }, 14);
    }
    add(`M8 v${v} zero counts`, { ...ok, states: 0, matched: 0, most: 0, generated: 0 }, 0, true);
    const state = { states: -1, matched: null, stutters: 'escaped "generated":-1' };
    add(`M8 v${v} user fields`, { ...ok, behavior: [{ ...ok.behavior[0], state }] }, 0, true);
    add(`M8 v${v} bad stutters`, { ...ok, coverage: { ...ok.coverage, stutters: null } }, 0);
    add(`M8 v${v} divergence stutters`, { ...divergence, coverage: { ...divergence.coverage, stutters: -1 } }, 14);
    add(`M8 v${v} error count`, { ...error, generated: false }, 150);
  }
  return cases;
}

export function* live() {
  const bin = process.env.SPOCK_BIN;
  assert.ok(bin, "set SPOCK_BIN to the matching CLI");
  for (const [file, model, status, kind, flag] of [
    ["matches", "checked", 0, "matches"],
    ["invariant", "checked", 12, "invariant"],
    ["step_property", "checked", 13, "step_property"],
    ["diverges", "checked", 14, "diverges"],
    ["diverges", "checked", 14, "diverges", "--require-all-actions"],
    ["matches", "checked", 16, "gate_failed", "--require-all-actions"],
    ["error", "checked", 150, "error"],
    ["mapping_error", "mapped", 17, "mapping_error"],
    ["strict", "m", 18, "inconclusive", "--strict"],
  ]) {
    const ndjson = read(file + ".jsonl");
    const args = ["trace", spec, "-", "--model", model, "--json", "--no-daemon"];
    if (flag) args.push(flag);
    const raw = spawnSync(bin, args, { input: ndjson, encoding: "utf8" });
    assert.equal(raw.status, status, raw.stderr);
    const doc = JSON.parse(raw.stdout);
    assert.equal(doc.version, 3);
    assert.equal(doc.outcome.kind, kind);
    if (kind === "error") {
      assert.match(doc.outcome.message, /State::nope/);
      assert.equal(doc.outcome.cause, undefined);
    } else if (status !== 17 && status !== 18) {
      const reference = report(kind, 3);
      assert.deepEqual(doc.outcome, reference.outcome);
      assert.equal(doc.matched, reference.matched);
      assert.equal(doc.states, reference.states);
    }
    if (kind === "gate_failed") doc.outcome.kind = "coverage";
    yield { bin, ndjson, model, status, stdout: raw.stdout, gate: flag === "--require-all-actions",
            expected: status === 17 || status === 18 ? null : doc };
  }
}

export function checkReport(actual, expected, isLive = false) {
  if (!expected) {
    assert.equal(actual.outcome.kind, "error");
    assert.match(actual.outcome.message, /trace protocol error/i);
    return;
  }
  if (isLive) {
    // Each call has independent timing.
    assert.deepEqual({ ...actual, seconds: expected.seconds }, expected);
  } else {
    assert.deepEqual(actual, expected);
  }
}

export function checkDiagnostics(message, outcome) {
  if (outcome.kind === "coverage") {
    let index = -1;
    for (const error of outcome.errors) {
      const next = message.indexOf(error, index + 1);
      assert.ok(next > index, message);
      index = next;
    }
  }
  if (outcome.kind === "error") assert.ok(message.includes(outcome.message), message);
}
