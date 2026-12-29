import assert from "node:assert/strict";
import { test } from "node:test";

import { createTrace, toNdjson } from "../dist/esm/index.js";

const stateJson = '{"0":1,"__proto__":-0,"constructor":2,"hasOwnProperty":3}';
const argsJson = '[{"nested":{"__proto__":42,"toString":-0}}]';
const stepJson = `{"action":"set","args":${argsJson},"state":${stateJson}}`;

test("lines retains numeric __proto__ fields in state and nested arguments", () => {
  const step = JSON.parse(stepJson);
  const trace = createTrace(step.state).step(step.action, step.state, step.args);
  assert.deepEqual(trace.lines(), [{ state: step.state }, step]);
});

test("builder NDJSON preserves literal keys and signed zeros", () => {
  assert.equal(createTrace().push(JSON.parse(stepJson)).toNdjson(), `${stepJson}\n`);
});

test("direct NDJSON preserves literal keys and signed zeros", () => {
  assert.equal(toNdjson([JSON.parse(stepJson)]), `${stepJson}\n`);
});

test("an object-valued __proto__ stays an own field without adding inherited fields", () => {
  const state = JSON.parse('{"__proto__":{"extra":1}}');
  const trace = createTrace(state);
  state.__proto__.extra = 2;
  const [line] = trace.lines();
  assert.equal(Object.getPrototypeOf(line.state), Object.prototype);
  assert.equal("extra" in line.state, false);
  assert.ok(Object.hasOwn(line.state, "__proto__"));
  assert.deepEqual(line.state.__proto__, { extra: 1 });
});

test("invalid values under __proto__ still fail validation", () => {
  const state = JSON.parse(stateJson);
  state.__proto__ = undefined;
  assert.throws(() => createTrace(state), /init\.state\.__proto__ is undefined/);
  const args = JSON.parse(argsJson);
  args[0].nested.__proto__ = Infinity;
  assert.throws(() => toNdjson([{ args }]), /args\[0\]\.nested\.__proto__ is Infinity/);
});
