import assert from "node:assert/strict";
import { test } from "node:test";

import { createTrace, toNdjson } from "../dist/esm/index.js";

for (const path of ["toNdjson", "push"]) {
  test(`${path} validates and records the same action from a changing getter`, () => {
    let reads = 0;
    const line = {
      get action() {
        return ++reads === 1 ? "set" : "other";
      },
    };
    if (path === "push") {
      const trace = createTrace().push(line);
      assert.deepEqual(trace.lines(), [{ action: "set" }]);
      assert.equal(trace.toNdjson(), '{"action":"set"}\n');
    } else {
      assert.equal(toNdjson([line]), '{"action":"set"}\n');
    }
    assert.equal(reads, 1);
  });

  test(`${path} snapshots args before reading state and reads each once`, () => {
    const args = [{ ["__proto__"]: -0 }];
    let argsReads = 0;
    let stateReads = 0;
    const line = {
      get args() {
        return ++argsReads === 1 ? args : [];
      },
      get state() {
        args[0].__proto__ = 1;
        return ++stateReads === 1 ? { x: 2.5 } : {};
      },
    };
    const expected = '{"args":[{"__proto__":-0}],"state":{"x":2.5}}\n';
    if (path === "push") {
      const trace = createTrace().push(line);
      assert.deepEqual(trace.lines(), [JSON.parse(expected)]);
      assert.equal(trace.toNdjson(), expected);
    } else {
      assert.equal(toNdjson([line]), expected);
    }
    assert.equal(argsReads, 1);
    assert.equal(stateReads, 1);
  });

  for (const [field, invalid, valid, error] of [
    ["action", "", "set", /trace line 2\.action must be a non-empty string/],
    ["args", Array(1), [1], /trace line 2\.args\[0\] is a sparse array hole/],
    ["state", { x: Infinity }, { x: 1 }, /trace line 2\.state\.x is Infinity/],
  ]) {
    test(`${path} rejects an invalid first ${field} without changing history`, () => {
      let reads = 0;
      const line = {
        get [field]() {
          return ++reads === 1 ? invalid : valid;
        },
      };
      const prior = { state: { x: 0 } };
      if (path === "push") {
        const trace = createTrace().push(prior);
        assert.throws(() => trace.push(line), error);
        assert.deepEqual(trace.lines(), [prior]);
      } else {
        assert.throws(() => toNdjson([prior, line]), error);
      }
      assert.equal(reads, 1);
    });
  }
}
