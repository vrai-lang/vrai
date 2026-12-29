import assert from "node:assert/strict";
import { test } from "node:test";
import { DstCtl, DstCtlError } from "spock-trace/dst";

function controlReply(response) {
  const requests = [];
  const ctl = DstCtl.connect({
    fetch: async (_, init) => {
      requests.push(JSON.parse(init.body));
      return new Response(JSON.stringify(response));
    },
  });
  return { ctl, requests };
}

async function rejectsOnce(request, run, response, message) {
  const { ctl, requests } = controlReply(response);
  await assert.rejects(run(ctl), (error) => {
    assert.ok(error instanceof DstCtlError);
    assert.equal(error.op, request.op);
    assert.deepEqual(error.response, response);
    assert.match(error.message, message);
    return true;
  });
  assert.deepEqual(requests, [request]);
}

for (const { request, run } of [
  { request: { op: "time.advance_ms", ms: 5 }, run: (ctl) => ctl.timeAdvanceMs(5) },
  { request: { op: "time.jump_wall_ms", delta_ms: -5 }, run: (ctl) => ctl.timeJumpWallMs(-5) },
]) {
  for (const wall_ms of [undefined, null, "0", false, -1, 1.5]) {
    test(`${request.op} rejects wall_ms ${JSON.stringify(wall_ms)}`, async () => {
      const response = wall_ms === undefined ? { ok: true } : { ok: true, wall_ms };
      await rejectsOnce(request, run, response, /wall_ms/);
    });
  }

  for (const wall_ms of [0, 42]) {
    test(`${request.op} returns wall_ms ${wall_ms}`, async () => {
      const { ctl, requests } = controlReply({ ok: true, wall_ms });
      assert.equal(await run(ctl), wall_ms);
      assert.deepEqual(requests, [request]);
    });
  }

  test(`${request.op} preserves host errors`, async () => {
    await rejectsOnce(request, run, { ok: false, error: "denied" }, /denied/);
  });
}

const readRequest = { op: "trace.read", channel: "clock", clear: true };
const readAndClear = (ctl) => ctl.traceRead("clock", { clear: true });

for (const events of [undefined, null, "[]", false, 0, {}]) {
  test(`trace.read rejects events ${JSON.stringify(events)} without repeating clear`, async () => {
    const response = events === undefined ? { ok: true } : { ok: true, events };
    await rejectsOnce(readRequest, readAndClear, response, /events/);
  });
}

test("trace.read preserves host errors without repeating clear", async () => {
  await rejectsOnce(readRequest, readAndClear, { ok: false, error: "denied" }, /denied/);
});

for (const events of [[], [{ channel: "clock", at_ms: 42, event: { op: "advance_ms", ms: 5 } }]]) {
  test(`trace.read returns ${events.length} events`, async () => {
    const { ctl, requests } = controlReply({ ok: true, events });
    assert.deepEqual(await readAndClear(ctl), events);
    assert.deepEqual(requests, [readRequest]);
  });
}

test("trace.disable only requires an acknowledgment", async () => {
  const { ctl, requests } = controlReply({ ok: true });
  assert.equal(await ctl.traceDisable(), undefined);
  assert.deepEqual(requests, [{ op: "trace.disable" }]);
});
