import { assert, describe, expect, it } from "vitest";
import {
  DST_CTL_URL,
  DstCtl,
  DstCtlError,
  DstEmitter,
  DstRng,
  Spy,
  createBarrier,
  createSpy,
  flushMicrotasks,
} from "../src/dst.js";

function controlReply(reply: Record<string, unknown>) {
  const requests: unknown[] = [];
  const ctl = DstCtl.connect({
    fetch: async (_, init) => {
      requests.push(JSON.parse(String(init?.body)));
      return new Response(JSON.stringify(reply));
    },
  });
  return { ctl, requests };
}

describe("vitest-spock/dst", () => {
  it("DstRng is deterministic across identical seeds", () => {
    const a = new DstRng(12345);
    const b = DstRng.fromSeed(12345);
    expect(Array.from({ length: 8 }, () => a.nextU32())).toEqual(
      Array.from({ length: 8 }, () => b.nextU32()),
    );
    const arr = ["a", "b", "c", "d"];
    const arr2 = [...arr];
    expect(DstRng.fromSeed(7).shuffle(arr)).toEqual(DstRng.fromSeed(7).shuffle(arr2));
  });

  it("DstEmitter emits valid Spock JSONL", () => {
    const out: string[] = [];
    const emit = new DstEmitter((line) => out.push(line));
    emit.init({ v: 0 });
    emit.step("M::inc", [1], { v: 1 });
    emit.step0("M::reset", { v: 0 });
    expect(emit.count).toBe(3);
    expect(out.map((l) => JSON.parse(l))).toEqual([
      { state: { v: 0 } },
      { action: "M::inc", args: [1], state: { v: 1 } },
      { action: "M::reset", args: [], state: { v: 0 } },
    ]);
  });

  it("DstCtl issues RPC requests and handles errors", async () => {
    const ops: string[] = [];
    const ctl = DstCtl.connect({
      fetch: async (url, init) => {
        expect(String(url)).toBe(DST_CTL_URL);
        const body = JSON.parse(String(init?.body ?? "{}")) as { op: string };
        ops.push(body.op);
        if (body.op === "fail") {
          return new Response(JSON.stringify({ ok: false, error: "denied" }), { status: 200 });
        }
        return new Response(
          JSON.stringify({ ok: true, host: "spock-dst-wasm", version: "0.17.0", wall_ms: 100 }),
          { status: 200 },
        );
      },
    });

    const pong = await ctl.ping();
    expect(pong.ok).toBe(true);
    expect(await ctl.timeAdvanceMs(500)).toBe(100);
    await ctl.faultsChaos("low");
    await ctl.faultsClear();
    await expect(ctl.call({ op: "fail" })).rejects.toBeInstanceOf(DstCtlError);
    expect(ops).toEqual(["ping", "time.advance_ms", "faults.chaos", "faults.clear", "fail"]);
  });

  describe.each([
    { request: { op: "time.advance_ms", ms: 5 }, run: (ctl: DstCtl) => ctl.timeAdvanceMs(5) },
    {
      request: { op: "time.jump_wall_ms", delta_ms: -5 },
      run: (ctl: DstCtl) => ctl.timeJumpWallMs(-5),
    },
  ])("$request.op", ({ request, run }) => {
    it.each([undefined, null, "0", false, -1, 1.5])("rejects wall_ms %j", async (wall_ms) => {
      const { ctl, requests } = controlReply({ ok: true, wall_ms });
      const result = run(ctl);
      await expect(result).rejects.toBeInstanceOf(DstCtlError);
      await expect(result).rejects.toMatchObject({
        op: request.op,
        message: expect.stringContaining("wall_ms"),
      });
      expect(requests).toEqual([request]);
    });

    it.each([0, 42])("returns wall_ms %i", async (wall_ms) => {
      const { ctl, requests } = controlReply({ ok: true, wall_ms });
      expect(await run(ctl)).toBe(wall_ms);
      expect(requests).toEqual([request]);
    });
  });

  const prefix = "https://example.test/";
  describe.each([
    {
      request: { op: "time.now" },
      run: (ctl: DstCtl) => ctl.timeNow(),
      fields: {
        wall_ns: 1_700_000_000_000_000_000,
        wall_ms: 1_700_000_000_000,
        mono_ns: 5_000_000,
        mono_ms: 5,
        warped_ms: 2,
      },
    },
    {
      request: { op: "http.mock", prefix },
      run: (ctl: DstCtl) => ctl.httpMock({ prefix }),
      fields: { id: 42 },
    },
    {
      request: { op: "http.stats" },
      run: (ctl: DstCtl) => ctl.httpStats(),
      fields: {
        total: 21,
        mocked: 1,
        fault_status: 2,
        fault_dropped: 3,
        fault_disconnected: 4,
        fault_delayed: 5,
        unmocked: 6,
      },
    },
  ])("$request.op", ({ request, run, fields }) => {
    for (const field of Object.keys(fields)) {
      it.each([undefined, null, "0", false, -1, 1.5])(`rejects ${field} %j`, async (value) => {
        const response: Record<string, unknown> = { ok: true, ...fields, extra: "keep" };
        if (value === undefined) delete response[field];
        else response[field] = value;

        const { ctl, requests } = controlReply(response);
        const result = await run(ctl).catch((error: unknown) => error);
        assert.instanceOf(result, DstCtlError);
        expect(result.op).toBe(request.op);
        expect(result.response).toStrictEqual(response);
        expect(requests).toEqual([request]);
      });
    }

    it("returns the requested values and ignores extra fields", async () => {
      const { ctl, requests } = controlReply({ ok: true, ...fields, extra: "ignored" });
      expect(await run(ctl)).toEqual("id" in fields ? fields.id : fields);
      expect(requests).toEqual([request]);
    });

    it("preserves zeros", async () => {
      const zeros = Object.fromEntries(Object.keys(fields).map((field) => [field, 0]));
      const { ctl, requests } = controlReply({ ok: true, ...zeros });
      expect(await run(ctl)).toEqual("id" in fields ? 0 : zeros);
      expect(requests).toEqual([request]);
    });
  });

  it("clears mocks without requiring a registration id", async () => {
    const { ctl, requests } = controlReply({ ok: true });
    await ctl.httpClearMocks(prefix);
    await ctl.httpClearMocks();
    expect(requests).toEqual([
      { op: "http.mock", prefix, clear: true, times: 0 },
      { op: "http.clear_mocks" },
    ]);
  });

  it.each([undefined, null, "[]", false, 0, {}])("trace.read rejects events %j", async (events) => {
    const { ctl, requests } = controlReply({ ok: true, events });
    const result = ctl.traceRead("clock", { clear: true });
    await expect(result).rejects.toBeInstanceOf(DstCtlError);
    await expect(result).rejects.toMatchObject({
      op: "trace.read",
      message: expect.stringContaining("events"),
    });
    expect(requests).toEqual([{ op: "trace.read", channel: "clock", clear: true }]);
  });

  it.each([
    { events: [] },
    { events: [{ channel: "clock", at_ms: 42, event: { op: "advance_ms", ms: 5 } }] },
  ])("trace.read preserves $events", async ({ events }) => {
    const { ctl, requests } = controlReply({ ok: true, events });
    expect(await ctl.traceRead()).toEqual(events);
    expect(requests).toEqual([{ op: "trace.read" }]);
  });

  it("propagates the host error before checking for a clock result", async () => {
    const response = { ok: false, error: "denied" };
    const { ctl, requests } = controlReply(response);
    await expect(ctl.timeAdvanceMs(5)).rejects.toMatchObject({
      op: "time.advance_ms",
      message: expect.stringContaining("denied"),
      response,
    });
    expect(requests).toEqual([{ op: "time.advance_ms", ms: 5 }]);
  });

  it("trace.disable only requires an acknowledgment", async () => {
    const { ctl, requests } = controlReply({ ok: true });
    await expect(ctl.traceDisable()).resolves.toBeUndefined();
    expect(requests).toEqual([{ op: "trace.disable" }]);
  });

  it("createSpy records calls and plays programmed sequences", () => {
    const spy = createSpy((n: number) => n * 10);
    spy.sequence([Spy.returnValue(1), Spy.throwError(new Error("fail-once")), Spy.callThrough()]);

    expect(spy(2)).toBe(1);
    expect(() => spy(2)).toThrow("fail-once");
    expect(spy(2)).toBe(20);
    expect(spy.callCount).toBe(3);
    expect(spy.calls.map((c) => c.ok)).toEqual([true, false, true]);
  });

  it("createBarrier orders concurrent async microtask tasks deterministically", async () => {
    const barrier = createBarrier();
    const trace: string[] = [];

    const a = (async () => {
      await barrier.wait("a");
      trace.push("a");
    })();
    const b = (async () => {
      await barrier.wait("b");
      trace.push("b");
    })();

    await flushMicrotasks();
    expect(barrier.pendingNames()).toEqual(["a", "b"]);
    barrier.release("b");
    await flushMicrotasks();
    barrier.release("a");
    await Promise.all([a, b]);
    expect(trace).toEqual(["b", "a"]);
  });
});
