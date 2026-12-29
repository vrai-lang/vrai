import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  assertConforms, checkTrace, createCoverageTracker, findSpockBinary,
  SpockConformanceError, SpockProtocolError,
} from "../dist/esm/index.js";

const dir = fileURLToPath(new URL("../../../../crates/spock/tests/golden/trace/", import.meta.url));
const read = name => readFileSync(join(dir, name), "utf8");
const spec = join(dir, "golden.spock");
const input = read("matches.jsonl");
const pairs = { matches: 0, invariant: 12, step_property: 13, diverges: 14,
  coverage: 16, gate_failed: 16, error: 150 };

function golden(kind, version = 3) {
  const doc = JSON.parse(read((kind === "coverage" ? "gate_failed" : kind) + ".json"));
  doc.version = version;
  doc.outcome.kind = kind;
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

// Substitute only the executable. Write raw replies separately so the shell never parses JSON.
function peer(t) {
  const tmp = mkdtempSync(join(tmpdir(), "trace-"));
  t.after(() => rmSync(tmp, { recursive: true, force: true }));
  const spockBin = join(tmp, "spock");
  writeFileSync(spockBin, '#!/bin/sh\ncat >/dev/null\ncat "$0.json"\nexit "$(cat "$0.exit")"\n', { mode: 0o700 });
  return (doc, status = 0, model = "checked") => {
    writeFileSync(spockBin + ".json", typeof doc === "string" ? doc : JSON.stringify(doc));
    writeFileSync(spockBin + ".exit", String(status));
    return { spockBin, model, partial: true, coverage: createCoverageTracker() };
  };
}

async function reject(opts, message = /./, run = checkTrace, data = input) {
  const before = opts.coverage.snapshot();
  await assert.rejects(run(data, spec, opts), err => {
    assert.ok(err instanceof SpockProtocolError, String(err));
    assert.match(err.message, message);
    return true;
  });
  assert.deepEqual(opts.coverage.snapshot(), before);
}

test("live trace reports match the goldens, including divergence before a gate", async () => {
  const spockBin = findSpockBinary();
  assert.ok(spockBin);
  for (const kind of [...Object.keys(pairs), "gated_diverges"]) {
    if (kind === "coverage") continue;
    const doc = golden(kind === "gated_diverges" ? "diverges" : kind);
    const coverage = createCoverageTracker();
    const { report, exitCode } = await checkTrace(read(doc.trace), spec, {
      spockBin, model: "checked", partial: true, coverage,
      requireAllActions: kind === "gate_failed" || kind === "gated_diverges",
    });
    assert.equal(exitCode, pairs[doc.outcome.kind]);
    assert.deepEqual([report.version, report.model, report.matched, report.states],
      [3, "checked", doc.matched, doc.states]);
    if (kind === "error") {
      assert.match(report.outcome.message, /State::nope/);
      assert.equal(report.outcome.cause, undefined);
    } else {
      if (kind === "gate_failed") doc.outcome.kind = "coverage";
      assert.deepEqual(report.outcome, doc.outcome);
    }
    assert.equal(coverage.snapshot().traces, Number(kind === "matches"));
  }
});

test("unsupported live results are protocol errors", async t => {
  const reply = peer(t);
  for (const [name, model, kind, status] of [
    ["mapping_error", "mapped", "mapping_error", 17], ["strict", "m", "inconclusive", 18],
  ]) {
    const args = ["trace", spec, "-", "--model", model, "--json"];
    if (name === "strict") args.push("--strict");
    const data = read(name + ".jsonl");
    const result = spawnSync(findSpockBinary(), args, { input: data, encoding: "utf8" });
    assert.equal(result.status, status);
    assert.equal(JSON.parse(result.stdout).outcome.kind, kind);
    await reject(reply(result.stdout, status, model), new RegExp(kind), checkTrace, data);
  }
});

test("invalid report versions", async t => {
  const reply = peer(t);
  for (const version of [undefined, null, true, false, "1", "2", "3", 0, -1, 4, 1.5, 2.9, 3.1, 4294967297, [], {}]) {
    await reject(reply({ ...golden("matches"), version }), /version/);
  }
  // JSON.parse represents these tokens as the same Number as the integer spelling.
  for (const token of ["1.0", "2.0", "3.0", "1e0"]) {
    const doc = golden("matches");
    delete doc.version;
    const raw = '{"version":' + token + "," + JSON.stringify(doc).slice(1);
    assert.equal((await checkTrace(input, spec, reply(raw))).report.version, Number(token));
  }
});

for (const version of [1, 2, 3]) {
  const v = "v" + version + " ";
  test(v + "supported pairs preserve version, model and diagnostics", async t => {
    const reply = peer(t);
    for (const [kind, status] of Object.entries(pairs)) {
      const doc = golden(kind, version);
      doc.extra = true;
      if (status === 16) doc.outcome.errors = ["first", "second"];
      if (kind === "error") doc.model = null;
      const opts = reply(doc, status);
      const { report, exitCode } = await checkTrace(input, spec, opts);
      assert.equal(exitCode, status);
      assert.deepEqual(report, { ...doc, outcome: { ...doc.outcome, kind: status === 16 ? "coverage" : kind } });
      assert.equal(opts.coverage.snapshot().traces, Number(status === 0));
      if (status === 16 || kind === "error") {
        await assert.rejects(assertConforms(input, spec, opts), {
          name: SpockConformanceError.name, exitCode: status,
          message: status === 16 ? /first\n    - second/ : /State::nope/,
        });
      }
    }
  });

  test(v + "invalid envelopes", async t => {
    const reply = peer(t);
    const doc = golden("matches", version);
    const raw = JSON.stringify(doc);
    for (const text of ["", "?", raw.slice(0, -1), raw + "{}", raw + "]", "[]", "null"]) {
      await reject(reply(text));
    }
    for (const outcome of [undefined, null, 1, [], {}]) {
      await reject(reply({ ...doc, outcome }));
    }
    for (const kind of [null, 1, [], ["matches"], "bogus", "skipped"]) {
      await reject(reply({ ...doc, outcome: { kind } }));
    }
  });

  for (const kind of ["coverage", "gate_failed", "error"]) {
    test(v + kind + " requires diagnostics before formatting", async t => {
      const reply = peer(t);
      const doc = golden(kind, version);
      const field = kind === "error" ? "message" : "errors";
      for (const value of kind === "error" ? [undefined, null, 3] : [undefined, null, [], "bad", ["bad", 3]]) {
        doc.outcome[field] = value;
        const opts = reply(doc, pairs[kind]);
        await reject(opts, new RegExp(field), assertConforms);
        await reject(opts, new RegExp(field));
      }
    });
  }

  test(v + "status and requested model must agree", async t => {
    const reply = peer(t);
    for (const [kind, status] of Object.entries(pairs)) {
      const doc = golden(kind, version);
      for (const other of [0, 2, 12, 13, 14, 16, 17, 18, 20, 150, 99]) {
        if (other !== status) await reject(reply(doc, other), /exit/);
      }
      if (kind === "error") {
        delete doc.outcome.kind;
        await reject(reply(doc, status), /kind/);
      } else {
        for (const model of [undefined, "other"]) await reject(reply({ ...doc, model }, status), /model/);
      }
    }
  });

  for (const cause of [true, 123, [], {}]) {
    test(v + "error/150 rejects cause " + JSON.stringify(cause), async t => {
      const reply = peer(t);
      const doc = golden("error", version);
      doc.outcome.cause = cause;
      await reject(reply(doc, 150), /cause/);
    });
  }

  test(v + "error preserves null and string causes only at exit 150", async t => {
    const reply = peer(t);
    const doc = golden("error", version);
    for (const cause of [null, "", "other"]) {
      doc.outcome.cause = cause;
      const opts = reply(doc, 150);
      const { report, exitCode } = await checkTrace(input, spec, opts);
      assert.equal(exitCode, 150);
      assert.deepEqual(report, doc);
      assert.equal(opts.coverage.snapshot().traces, 0);
      await reject(reply(doc, 20), /exit/);
    }
  });

  for (const kind of ["matches", "error"]) {
    test(v + kind + " rejects budget markers", async t => {
      const reply = peer(t);
      const doc = golden(kind, version);
      doc.outcome.cause = "budget";
      await reject(reply(doc, pairs[kind]), /budget/);
      if (kind === "error") {
        for (const status of [20, 2, 0]) await reject(reply(doc, status));
        for (const patch of [{ cause: 1 }, { message: undefined }, { kind: undefined }]) {
          await reject(reply({ ...doc, outcome: { ...doc.outcome, ...patch } }, 20));
        }
      }
    });
  }

  test(v + "sampled misses and malformed coverage", async t => {
    const reply = peer(t);
    const doc = golden("diverges", version);
    doc.outcome.states = 4;
    Object.assign(doc.outcome.misses[0].why, { candidates: 2, allowed: [1, 3] });
    doc.outcome.misses = Array(3).fill(doc.outcome.misses[0]);
    assert.deepEqual((await checkTrace(input, spec, reply(doc, 14))).report, doc);
    const match = golden("matches", version);
    delete match.coverage.spec_fields;
    const opts = reply(match);
    await assert.rejects(checkTrace(input, spec, opts), /spec_fields/);
    assert.equal(opts.coverage.snapshot().traces, 0);
  });
}
