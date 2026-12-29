import { describe, expect, test } from "vitest";
import { createCoverageTracker, type TraceReport } from "../dist/index.js";

function match(name: string, stutters: number): TraceReport {
  return {
    version: 3,
    spec: "counter.spock",
    model: null,
    trace: "counter.ndjson",
    outcome: { kind: "matches" },
    states: 1,
    matched: 1,
    most: 1,
    generated: 1,
    seconds: 0,
    behavior: [],
    coverage: {
      actions: [name],
      leaf_actions: [name],
      missing_actions: [],
      observed_fields: [name],
      spec_fields: [name],
      missing_fields: [],
      stutters,
    },
  };
}

describe("coverage tracker totals", () => {
  test("accepts an exact safe maximum and starts fresh after reset", () => {
    const tracker = createCoverageTracker();
    const empty = tracker.snapshot();
    tracker.record(match("first", Number.MAX_SAFE_INTEGER - 1), [{}]);
    tracker.record(match("second", 1), [{}]);
    expect(tracker.snapshot()).toEqual({
      traces: 2,
      lines: 2,
      stutters: Number.MAX_SAFE_INTEGER,
      actions: ["first", "second"],
      leafActions: ["first", "second"],
      fields: ["first", "second"],
      specFields: ["first", "second"],
    });
    expect(tracker.check({ maxStutters: Number.MAX_SAFE_INTEGER }).ok).toBe(true);
    tracker.reset();
    expect(tracker.snapshot()).toEqual(empty);
    tracker.record(match("fresh", 1), [{}]);
    expect(tracker.snapshot().stutters).toBe(1);
  });

  test.each([
    { initial: Number.MAX_SAFE_INTEGER, delta: 1 },
    { initial: 1, delta: Number.MAX_SAFE_INTEGER + 1 },
    { initial: 1, delta: NaN },
    { initial: 1, delta: -1 },
    { initial: 1, delta: 0.5 },
  ])("rejects $initial + $delta without crediting any coverage", ({ initial, delta }) => {
    const tracker = createCoverageTracker();
    tracker.record(match("accepted", initial), [{}]);
    const before = tracker.snapshot();
    expect(() => tracker.record(match("rejected", delta), [{}])).toThrow(TypeError);
    expect(tracker.snapshot()).toEqual(before);
    expect(tracker.check({ maxStutters: 0 }).ok).toBe(false);
  });

  test("ignores non-matches even with invalid counts", () => {
    const tracker = createCoverageTracker();
    const before = tracker.snapshot();
    tracker.record({
      ...match("ignored", NaN),
      outcome: { kind: "diverges", line: 1, misses: [] },
    }, [{}]);
    expect(tracker.snapshot()).toEqual(before);
  });
});
