import { assert, expect, test } from "vitest";
import {
  createOtelSpanProcessor,
  defaultRecordMapper,
  type TraceLine,
  validateTraceLine,
} from "../dist/index.js";

test("flat records keep __proto__ as an own field and leave the state prototype alone", () => {
  const value = { count: 2 };
  const line = defaultRecordMapper({ event: "init", ["__proto__"]: value });
  assert.isDefined(line?.state);
  expect(Object.entries(line.state)).toStrictEqual([["__proto__", value]]);
  expect(Object.getPrototypeOf(line.state)).toBe(Object.prototype);
});

test("flat records keep logical time and filter logger metadata", () => {
  const line = defaultRecordMapper({
    action: "tick",
    time: 3,
    level: "INFO",
    msg: "tick",
    timestamp: 1_700_000_000,
  });
  expect(line).toStrictEqual({ action: "tick", state: { time: 3 } });
  expect(defaultRecordMapper({ action: "tick", time: 1_700_000_000 })).toStrictEqual({
    action: "tick",
  });
});

test("flat records retain explicit undefined for validation", () => {
  const line = defaultRecordMapper({ action: "tick", ["__proto__"]: undefined });
  assert.isDefined(line?.state);
  expect(Object.entries(line.state)).toStrictEqual([["__proto__", undefined]]);
  expect(() => validateTraceLine(line)).toThrow(/state\.__proto__ is undefined/);
});

function spanTarget(attributes: Record<string, unknown>): TraceLine {
  const lines: TraceLine[] = [];
  const processor = createOtelSpanProcessor({ target: (line) => lines.push(line) });
  processor.onEnd({ name: "tick", attributes });
  expect(lines).toHaveLength(1);
  assert.isDefined(lines[0]);
  return lines[0];
}

for (const prefix of ["state.", "spock.state."]) {
  test(`OTel target receives ${prefix}__proto__ as an own state field`, () => {
    const line = spanTarget({ [`${prefix}__proto__`]: 7, [`${prefix}time`]: 3, level: "info" });
    expect(line.action).toBe("tick");
    expect(Object.entries(line.state ?? {})).toStrictEqual([["__proto__", 7], ["time", 3]]);
  });

  test(`OTel target retains undefined ${prefix}__proto__ for validation`, () => {
    const line = spanTarget({ [`${prefix}__proto__`]: undefined });
    expect(Object.entries(line.state ?? {})).toStrictEqual([["__proto__", undefined]]);
    expect(() => validateTraceLine(line)).toThrow(/state\.__proto__ is undefined/);
  });
}
