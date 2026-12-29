import assert from "node:assert/strict";
import test from "node:test";
import { createDriveHandler, hostToDriveDriver } from "../dist/index.js";

test("reset preserves safe integers and defaults only omitted fields to zero", async () => {
  const handle = createDriveHandler({
    reset: ({ seed, run }) => ({ seed, run }),
    step: assert.fail,
  });
  for (const [line, seed, run] of [
    ['{"op":"reset","seed":9007199254740991,"run":0}', Number.MAX_SAFE_INTEGER, 0],
    ['{"op":"reset","seed":0,"run":9007199254740991}', 0, Number.MAX_SAFE_INTEGER],
    ['{"op":"reset","seed":7}', 7, 0],
    ['{"op":"reset","run":3}', 0, 3],
    ['{"op":"reset"}', 0, 0],
  ]) {
    assert.deepEqual(await handle(line), { state: { seed, run } }, line);
  }
});

// Keep the wire tokens intact. Converting to a JS number first would round the seed.
const invalidTokens = [
  "9007199254740993", "9007199254740992", "-1", "1.5", "1e400", '"7"', "null", "true", "[]", "{}",
];
for (const field of ["seed", "run"]) {
  for (const token of invalidTokens) {
    test(`reset rejects ${field}=${token} before calling the driver`, async () => {
      const calls = [];
      const handle = createDriveHandler({
        reset: (ctx) => {
          calls.push(ctx);
          return {};
        },
        step: () => calls.push("step"),
        quit: () => calls.push("quit"),
      });
      const response = await handle(`{"op":"reset","${field}":${token}}`);
      assert.deepEqual(calls, []);
      assert.match(response.error, new RegExp(field));
    });
  }
}

test("invalid resets leave the live host usable until the next valid reset", async (t) => {
  const events = [];
  const driver = hostToDriveDriver({
    open({ seed }) {
      events.push(["open", seed]);
      return { steps: 0 };
    },
    act(app) {
      events.push("act");
      app.steps++;
    },
    observe({ steps }) {
      events.push("observe");
      return { steps };
    },
    close() {
      events.push("close");
    },
  });
  const handle = createDriveHandler(driver);
  t.after(() => handle('{"op":"quit"}'));

  assert.deepEqual(await handle('{"op":"reset","seed":9007199254740991}'), { state: { steps: 0 } });
  assert.deepEqual(events, [["open", 9007199254740991n], "observe"]);
  events.length = 0;
  assert.match((await handle('{"op":"reset","seed":9007199254740993}')).error, /seed/);
  assert.match((await handle('{"op":"reset","seed":1,"run":null}')).error, /run/);
  assert.deepEqual(events, []);
  assert.deepEqual(await handle('{"op":"step","action":"advance"}'), { state: { steps: 1 } });
  assert.deepEqual(await handle('{"op":"reset","seed":42,"run":1}'), { state: { steps: 0 } });
  assert.deepEqual(events, ["act", "observe", "close", ["open", 42n], "observe"]);
});
