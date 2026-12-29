import assert from "node:assert/strict";
import { after, test } from "node:test";
import {
  assertConforms, assertConformsSync, checkTrace, checkTraceSync, SpockConformanceError,
} from "../dist/index.js";
import { checkDiagnostics, checkReport, fixture, input, live, matrix, spec } from "../../trace-fixtures.mjs";

const cli = fixture();
after(cli.close);

for (const [mode, check, conforms] of [
  ["async", checkTrace, assertConforms],
  ["sync", checkTraceSync, assertConformsSync],
]) {
  async function exercise(row, spockBin, isLive = false) {
    const { ndjson = input, model = "checked", gate = false, expected, status } = row;
    const options = { spec, model, spockBin, daemon: false, requireAllActions: gate };
    const result = await check(ndjson, options);
    assert.equal(result.exitCode, status);
    checkReport(result.report, expected, isLive);
    if (expected?.outcome.kind === "matches") {
      checkReport(await conforms(ndjson, options), expected, isLive);
      return;
    }
    await assert.rejects(async () => conforms(ndjson, options), error => {
      assert.ok(error instanceof SpockConformanceError);
      assert.equal(error.exitCode, status);
      checkReport(error.report, expected, isLive);
      checkDiagnostics(error.message, result.report.outcome);
      if (!expected || expected.outcome.kind === "error") {
        assert.equal(error.failure, undefined);
      } else {
        const { kind, name } = expected.outcome;
        assert.equal(error.failure.name, name ? `spock.${kind}.${name}` : `spock.${kind}`);
        assert.equal(error.failure.message, error.message);
      }
      return true;
    });
  }

  for (const row of matrix(true)) {
    test(mode + " " + row.name, () => exercise(row, cli.emit(row)));
  }

  test(mode + " live trace verdicts", async () => {
    for (const row of live()) await exercise(row, row.expected ? row.bin : cli.emit(row), true);
  });
}
