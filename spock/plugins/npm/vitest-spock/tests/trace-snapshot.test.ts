import { ok } from "node:assert/strict";
import { describe, expect, test } from "vitest";
import { createTrace } from "../dist/index.js";

describe("Trace snapshots", () => {
  test("each observation keeps the state and arguments it saw at the time", () => {
    const stock = { free: 5 };
    const state = { stock };
    const item = { id: 7 };
    const args = [item];
    const trace = createTrace(state);
    stock.free = 4;
    trace.init(state);
    stock.free = 3;
    trace.step("reserve", args, state);
    item.id = 8;
    stock.free = 2;
    trace.step("restock", state);
    stock.free = 1;
    trace.saw(state);
    stock.free = 0;
    const line = { action: "cancel", args, state };
    trace.push(line);
    line.action = "edited";
    item.id = 9;
    args.push({ id: 10 });
    stock.free = 99;

    const expected = [
      { state: { stock: { free: 5 } } },
      { state: { stock: { free: 4 } } },
      { action: "reserve", args: [{ id: 7 }], state: { stock: { free: 3 } } },
      { action: "restock", state: { stock: { free: 2 } } },
      { state: { stock: { free: 1 } } },
      { action: "cancel", args: [{ id: 8 }], state: { stock: { free: 0 } } },
    ];
    expect.soft(trace.lines()).toStrictEqual(expected);
    expect(trace.toNdjson()).toBe(expected.map((line) => JSON.stringify(line) + "\n").join(""));
  });

  test("editing returned actions, state and args cannot rewrite history", () => {
    const trace = createTrace().step("reserve", [{ id: 7 }], { stock: { free: 1 } });
    const ndjson = trace.toNdjson();
    const [line] = trace.lines();
    const stock = line?.state?.stock;
    const item = line?.args?.[0];
    ok(line && stock && item);
    Object.assign(line, { action: "cancel" });
    Object.assign(stock, { free: 99 });
    Object.assign(item, { id: 8 });

    expect.soft(trace.lines()).toStrictEqual([
      { action: "reserve", args: [{ id: 7 }], state: { stock: { free: 1 } } },
    ]);
    expect(trace.toNdjson()).toBe(ndjson);
  });

  test("log values and their state are isolated on write and read", () => {
    const delivery = { id: 7 };
    const state = { count: 1 };
    const trace = createTrace().line({ Admit: delivery }, state);
    delivery.id = 8;
    state.count = 2;
    const value = trace.lines()[0]?.line;
    ok(value && typeof value === "object" && "Admit" in value && value.Admit);
    expect.soft(value.Admit).toEqual({ id: 7 });
    Object.assign(value.Admit, { id: 9 });
    expect(trace.toNdjson()).toBe('{"line":{"Admit":{"id":7}},"state":{"count":1}}\n');
  });

  test("literal own keys survive and signed zero is preserved in memory", () => {
    const state = { ["__proto__"]: { x: -0 }, constructor: 1 };
    const trace = createTrace(state);
    const copy = trace.lines()[0]?.state;
    ok(copy);
    expect(Object.hasOwn(copy, "__proto__")).toBe(true);
    expect(copy["__proto__"]).toStrictEqual({ x: -0 });
    expect(trace.toNdjson()).toBe('{"state":{"__proto__":{"x":0},"constructor":1}}\n');
  });

  test("invalid values stay invalid until serialization, then clear permits reuse", () => {
    const state = { x: NaN };
    const trace = createTrace(state);
    state.x = 0;
    expect.soft(() => trace.toNdjson()).toThrow(/state\.x.*NaN/);
    const cycle: Record<string, unknown> = {};
    cycle.self = cycle;
    trace.clear().step("reserve", [cycle]);
    delete cycle.self;
    expect.soft(() => trace.toNdjson()).toThrow(/args\[0\]\.self.*circular reference/);
    trace.clear().saw({ invalid: new Map() });
    expect(() => trace.toNdjson()).toThrow(/Map instance/);
    trace.clear();
    expect(trace.length).toBe(0);
    expect(trace.lines()).toEqual([]);
    expect(trace.toNdjson()).toBe("");
    expect(trace.step("reset").toNdjson()).toBe('{"action":"reset"}\n');
  });
});
