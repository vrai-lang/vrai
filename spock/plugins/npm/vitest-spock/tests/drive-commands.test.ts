import { expect, test } from "vitest";
import { createDriveDispatcher } from "../dist/index.js";

// Keep the original wire digits, including integers that JavaScript would round.
const invalidCounters = ["9007199254740993", "-1", "1.5", "null", "true", '"7"', "1e400"];
const malformed = [
  ...invalidCounters.flatMap((value) => [
    `{"op":"reset","run":1,"seed":${value}}`,
    `{"op":"reset","seed":7,"run":${value}}`,
  ]),
  '{"op":"step","action":""}',
  '{"op":"step","action":"State::"}',
  ...["null", "{}", "false", "2", '"2"'].map(
    (args) => `{"op":"step","action":"State::inc","args":${args}}`,
  ),
  '{"op":"step","action":"State::other","args":null}',
];

test.each(malformed)("rejects %s before touching the driver", async (line) => {
  let count = 10;
  const calls: string[] = [];
  const dispatch = createDriveDispatcher({
    reset() {
      calls.push("reset");
      count = 0;
      return { count };
    },
    actions: {
      inc(delta = 1) {
        calls.push("inc");
        count += delta;
        return { count };
      },
    },
    step(action) {
      calls.push(action);
      count++;
      return { count };
    },
    onQuit() {
      calls.push("quit");
    },
  });

  const result = await dispatch(line);
  expect({ result, calls }).toStrictEqual({
    result: { response: { error: expect.stringMatching(/.+/) }, quit: false },
    calls: [],
  });
  expect(await dispatch('{"op":"step","action":"State::inc","args":[2]}')).toStrictEqual({
    response: { state: { count: 12 } },
    quit: false,
  });
  expect(calls).toEqual(["inc"]);
});

test("reset preserves safe counters and defaults only omitted fields", async () => {
  const dispatch = createDriveDispatcher({ reset: (ctx) => ctx });
  expect(await dispatch('{"op":"reset","seed":9007199254740991,"run":0,"faults":{"drop":5}}'))
    .toEqual({
      response: { state: { seed: Number.MAX_SAFE_INTEGER, run: 0, faults: { drop: 5 } } },
      quit: false,
    });
  expect(await dispatch('{"op":"reset","run":9007199254740991,"seed":0}')).toEqual({
    response: { state: { seed: 0, run: Number.MAX_SAFE_INTEGER, faults: {} } },
    quit: false,
  });
  expect(await dispatch('{"op":"reset"}')).toEqual({
    response: { state: { seed: 0, run: 0, faults: {} } },
    quit: false,
  });
});

test("step prefers the qualified handler, strips prefixes for fallback and allows quit", async () => {
  let quits = 0;
  const dispatch = createDriveDispatcher({
    reset: () => ({}),
    actions: {
      "State::inc": (...args: unknown[]) => ({ handler: "qualified", args }),
      inc: (...args: unknown[]) => ({ handler: "short", args }),
    },
    step: (handler, args) => ({ handler, args }),
    onQuit() {
      quits++;
    },
  });
  expect(await dispatch('{"op":"step","action":"State::inc"}')).toEqual({
    response: { state: { handler: "qualified", args: [] } },
    quit: false,
  });
  expect(await dispatch('{"op":"step","action":"inc","args":[1]}')).toEqual({
    response: { state: { handler: "short", args: [1] } },
    quit: false,
  });
  expect(await dispatch('{"op":"step","action":"Outer::State::other"}')).toEqual({
    response: { state: { handler: "other", args: [] } },
    quit: false,
  });
  expect(await dispatch('{"op":"quit"}')).toStrictEqual({ quit: true });
  expect(quits).toBe(1);
});
