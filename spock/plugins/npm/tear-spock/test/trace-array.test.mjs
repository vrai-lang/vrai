import assert from "node:assert/strict";
import test from "node:test";
import { createSpockTrace, toNdjson } from "../dist/index.js";

function customArray(t) {
  const values = [7];
  let calls = 0;
  Object.defineProperty(values, "toJSON", {
    value() {
      calls += 1;
      return null;
    },
  });
  t.after(() => assert.equal(calls, 0, "the array's toJSON must never run"));
  return values;
}

const customMethod = { name: "TypeError", message: /custom toJSON/ };

for (const [field, line] of [
  ["args", (values) => ({ action: "reserve", args: values })],
  ["nested state", (values) => ({ state: { stock: { ids: values } } })],
]) {
  test(`toNdjson rejects custom array serialization in ${field}`, (t) => {
    const input = line(customArray(t));
    assert.throws(() => toNdjson([input]), customMethod);
  });

  for (const method of ["step", "push"]) {
    test(`${method} rejects custom arrays in ${field} without changing history`, (t) => {
      const rec = createSpockTrace().init({ free: 2 });
      const input = line(customArray(t));
      const before = rec.toNdjson();
      assert.throws(() => {
        if (method === "step") rec.step(input.state ?? {}, input.action, input.args);
        else rec.push(input);
      }, customMethod);
      assert.equal(rec.length, 1);
      assert.deepEqual(rec.lines(), [{ state: { free: 2 } }]);
      assert.equal(rec.toNdjson(), before);
    });
  }
}

test("init rejects a custom array before reading its elements or cloning state", (t) => {
  const rec = createSpockTrace();
  const ids = customArray(t);
  Object.defineProperty(ids, "0", { get: () => assert.fail("read array element") });
  assert.throws(() => rec.init({ stock: { ids } }), customMethod);
  assert.equal(rec.length, 0);
  assert.deepEqual(rec.lines(), []);
  assert.equal(rec.toNdjson(), "");
});

test("ordinary arrays and explicit null survive serialization and recording", () => {
  const line = { action: "reserve", args: [7, null], state: { stock: { ids: [[7], null] } } };
  const expected = '{"action":"reserve","args":[7,null],"state":{"stock":{"ids":[[7],null]}}}\n';
  assert.equal(toNdjson([line]), expected);
  const rec = createSpockTrace().step(line.state, line.action, line.args);
  assert.deepEqual(rec.lines(), [line]);
  assert.equal(rec.toNdjson(), expected);
});
