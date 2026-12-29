import { expect, test } from "vitest";
import { createSpockHandler } from "../dist/cloudflare/binding.js";
import {
  createTraceSink,
  emitSpock,
  forwardWorkersTail,
  type SpockServiceFetcher,
} from "../dist/cloudflare/emitter.js";

const events = [{ logs: ["first", "second", "third"].map((action) => ({ message: [{ action }] })) }];

function bridge(failAt?: number) {
  const handle = createSpockHandler();
  const attempts: unknown[] = [];
  const fetcher: SpockServiceFetcher = {
    async fetch(url, init) {
      const request = new Request(url, init);
      attempts.push(await request.clone().json());
      if (attempts.length === failAt) return new Response(null, { status: 503 });
      return handle(request);
    },
  };
  return { env: { SPOCK_TRACE: fetcher }, handle, attempts };
}

test("an empty session makes /emit return 400 and emitSpock reject", async () => {
  const { env, handle } = bridge();
  const line = { action: "first" };
  const response = await handle(new Request("https://spock.internal/emit", {
    method: "POST",
    body: JSON.stringify({ session: "", line }),
  }));
  expect(response.status).toBe(400);
  await expect(emitSpock(env, "", line)).rejects.toThrow(/400/);
});

test("a session records direct, sink and tail lines in send order", async () => {
  const { env, handle } = bridge();
  const session = "counter";
  await emitSpock(env, session, { state: { x: 0 } });
  await createTraceSink(env, session).step("increment", { x: 1 });
  expect(await forwardWorkersTail(events, env, { session })).toBe(3);

  const response = await handle(new Request("https://spock.internal/session/read", {
    method: "POST",
    body: JSON.stringify({ session }),
  }));
  expect(response.status).toBe(200);
  expect(await response.json()).toEqual({
    lines: [
      { state: { x: 0 } },
      { action: "increment", state: { x: 1 } },
      { action: "first" },
      { action: "second" },
      { action: "third" },
    ],
  });
});

test("a 503 on the second tail line stops forwarding without retrying", async () => {
  const { env, attempts } = bridge(2);
  await expect.soft(forwardWorkersTail(events, env)).rejects.toThrow(/503/);
  expect(attempts).toEqual([
    { session: "default", line: { action: "first" } },
    { session: "default", line: { action: "second" } },
  ]);
});

test("a bound sink propagates a 503 without retrying", async () => {
  const { env, attempts } = bridge(2);
  const sink = createTraceSink(env, "counter");
  await sink.init({ x: 0 });
  await expect(sink.step("increment")).rejects.toThrow(/503/);
  expect(attempts).toHaveLength(2);
});

test("unbound emitters skip validation and forwarding", async () => {
  const line = { state: { x: Number.NaN } };
  await emitSpock(undefined, "", line);
  const sink = createTraceSink({}, "");
  expect(sink.enabled).toBe(false);
  await sink.emit(line);
  expect(await forwardWorkersTail(events, {})).toBe(0);
});
