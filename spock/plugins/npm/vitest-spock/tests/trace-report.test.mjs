import { afterAll, expect, test } from "vitest";
import { createCoverageTracker, runSpockTrace, setupNodeSpock } from "../dist/node/index.js";
import { checkDiagnostics, checkReport, fixture, input, live, matrix, spec } from "../../trace-fixtures.mjs";

const cli = fixture();
afterAll(cli.close);

async function exercise(spockBin, expected, ndjson = input, model = "checked", isLive = false) {
  setupNodeSpock({ spockBin, daemon: false });
  const report = await runSpockTrace({ spec, model, ndjson, daemon: false }, { spockBin });
  const coverage = createCoverageTracker();
  const options = { model, coverage, onMissingBinary: "skip" };
  if (expected?.outcome.kind === "matches") {
    await expect(ndjson).toConformTo(spec, options);
    expect(coverage.snapshot().traces).toBe(1);
  } else {
    const failure = await expect(ndjson).toConformTo(spec, options).catch(error => error);
    expect(coverage.snapshot().traces).toBe(0);
    expect(failure).toBeInstanceOf(Error);
    checkDiagnostics(failure.message, report.outcome);
    if (!expected || expected.outcome.kind === "error") {
      await expect(expect(ndjson).not.toConformTo(spec, options)).rejects.toThrow(report.outcome.message);
    }
  }
  checkReport(report, expected, isLive);
}

for (const row of matrix(false)) {
  test(row.name, () => exercise(cli.emit(row), row.expected));
}

test("only a missing local binary may skip", async () => {
  const spockBin = spec + ".missing";
  const request = { spec, ndjson: input, onMissingBinary: "skip" };
  expect((await runSpockTrace(request, { spockBin })).outcome.kind).toBe("skipped");
  setupNodeSpock({ spockBin, onMissingBinary: "skip" });
  await expect(input).toConformTo(spec);
});

test("live trace verdicts and local coverage gate", async () => {
  for (const row of live()) {
    const bin = !row.expected ? cli.emit(row) : row.gate ? cli.gated() : row.bin;
    await exercise(bin, row.expected, row.ndjson, row.model, true);
  }
  setupNodeSpock({ spockBin: process.env.SPOCK_BIN, daemon: false });
  await expect(expect(input).toConformTo(spec, { model: "checked", requireAllActions: true }))
    .rejects.toThrow(/missing required actions: State::drift, State::jump/);
});
