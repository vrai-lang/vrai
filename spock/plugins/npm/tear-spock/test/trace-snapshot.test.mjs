import assert from "node:assert/strict";
import test from "node:test";
import { createSpockTrace } from "../dist/index.js";

test("editing lines() cannot rewrite recorded observations or their NDJSON", () => {
  const rec = createSpockTrace()
    .init({ stock: { free: 2 } })
    .step({ stock: { free: 1 } }, "reserve", [{ id: 7 }])
    .push({ action: "cancel", args: [{ id: 7 }], state: { stock: { free: 2 } } });
  const ndjson = rec.toNdjson();
  const [initial, reserved, cancelled] = rec.lines();
  initial.state.stock.free = 99;
  reserved.state.stock.free = 98;
  reserved.args[0].id = 8;
  cancelled.state.stock.free = 97;
  cancelled.args[0].id = 9;
  cancelled.action = "reserve";

  const lines = [
    { state: { stock: { free: 2 } } },
    { action: "reserve", args: [{ id: 7 }], state: { stock: { free: 1 } } },
    { action: "cancel", args: [{ id: 7 }], state: { stock: { free: 2 } } },
  ];
  assert.deepEqual({ lines: rec.lines(), ndjson: rec.toNdjson() }, { lines, ndjson });
});

test("recording snapshots caller-owned state and arguments", () => {
  const state = { stock: { free: 2 } };
  const args = [{ id: 7 }];
  const rec = createSpockTrace().init(state);
  state.stock.free = 1;
  rec.step(state, "reserve", args);
  state.stock.free = 2;
  rec.push({ action: "cancel", args, state });
  const ndjson = rec.toNdjson();

  state.stock.free = 0;
  args[0].id = 8;
  assert.equal(rec.toNdjson(), ndjson);
  assert.deepEqual(rec.lines().map((line) => line.state.stock.free), [2, 1, 2]);
});

test("an empty recorder stays empty after rejected observations", () => {
  const rec = createSpockTrace();
  assert.deepEqual(rec.lines(), []);
  assert.equal(rec.toNdjson(), "");
  assert.throws(() => rec.init({ free: undefined }), TypeError);
  assert.throws(() => rec.step({}, ""), TypeError);
  assert.throws(() => rec.push({ action: "reserve", args: [NaN] }), RangeError);
  assert.equal(rec.length, 0);
  assert.deepEqual(rec.lines(), []);
  assert.equal(rec.toNdjson(), "");
});
