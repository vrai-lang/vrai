import assert from "node:assert/strict";
import { test } from "node:test";

import { createOtelSpanProcessor, defaultRecordMapper, sanitizeState } from "../dist/esm/index.js";

function assertFields(state, expected) {
  assert.ok(Object.hasOwn(state, "__proto__"), "missing own __proto__ field");
  assert.ok(Object.keys(state).includes("__proto__"), "__proto__ must be enumerable");
  assert.equal(Object.getPrototypeOf(state), Object.prototype);
  assert.equal("extra" in state, false);
  assert.deepEqual(state, expected);
}

function captureSpan(attributes, fields = true) {
  const lines = [];
  const processor = createOtelSpanProcessor({ fields, target: (line) => lines.push(line) });
  processor.onEnd({ name: "tick", attributes });
  assert.equal(lines.length, 1);
  assert.equal(lines[0].action, "tick");
  return lines[0].state;
}

for (const json of ['{"__proto__":-0,"count":2}', '{"__proto__":{"extra":3},"count":2}']) {
  const expected = JSON.parse(json);

  test(`sanitizeState retains literal keys in ${json}`, () => {
    const input = JSON.parse(json);
    input.self = input;
    assertFields(sanitizeState(input), expected);
  });

  test(`sanitizeState retains nested keys in ${json}`, () => {
    const nested = { ...JSON.parse(json), ignored: Symbol() };
    assertFields(sanitizeState({ nested }).nested, expected);
  });

  test(`sanitizeState retains Map keys from ${json}`, () => {
    const map = new Map(Object.entries(JSON.parse(json)));
    map.set("ignored", undefined);
    assertFields(sanitizeState(map), expected);
  });

  test(`flat logs retain literal keys in ${json}`, () => {
    const record = { action: "tick", ...JSON.parse(json), level: "info", ignored: () => {} };
    const line = defaultRecordMapper(record);
    assert.equal(line.action, "tick");
    assertFields(line.state, expected);
  });

  for (const prefix of ["state.", "spock.state."]) {
    test(`OTel target retains ${prefix} keys from ${json}`, () => {
      const attributes = Object.fromEntries(
        Object.entries(JSON.parse(json)).map(([key, value]) => [prefix + key, value]),
      );
      attributes[prefix + "ignored"] = Buffer.from("runtime");
      assertFields(captureSpan(attributes), expected);
    });
  }
}

test("fields: false keeps the action and omits all captured state", () => {
  const record = JSON.parse('{"action":"tick","__proto__":7,"count":2}');
  assert.deepEqual(defaultRecordMapper(record, { fields: false }), { action: "tick", state: {} });
  assert.deepEqual(captureSpan({ "state.__proto__": 7, "state.count": 2 }, false), {});
});
