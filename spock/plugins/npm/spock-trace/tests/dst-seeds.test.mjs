import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { test } from "node:test";
import { DstRng } from "spock-trace/dst";

// runDst reports asynchronous failures through process.exitCode. Keep each
// invocation isolated and make every call to the simulation visible on stdout.
const child = `
  import { runDst } from "spock-trace/dst";
  const [, ping, options] = process.argv;
  const fetch = async () => {
    if (!ping) throw new Error("no host");
    return new Response(ping);
  };
  runDst(({ seed, steps }) => console.log(JSON.stringify({ seed, steps })), {
    ...JSON.parse(options),
    ctl: { fetch },
  });
`;

function run({ env = {}, ping = "", defaultSteps }) {
  const result = spawnSync(
    process.execPath,
    ["--input-type=module", "-e", child, ping, JSON.stringify({ defaultSteps })],
    { cwd: new URL("../", import.meta.url), env, encoding: "utf8" },
  );
  assert.ifError(result.error);
  return result;
}

function rejects(input, field) {
  const { status, stdout, stderr } = run(input);
  assert.deepEqual({ status, stdout }, { status: 1, stdout: "" }, stderr || undefined);
  assert.match(stderr, new RegExp(field, "i"));
}

function accepts(input, seed, steps) {
  const { status, stdout, stderr } = run(input);
  assert.equal(status, 0, stderr);
  assert.deepEqual(JSON.parse(stdout), { seed, steps });
}

for (const field of ["seed", "steps"]) {
  test(`runDst rejects an unsafe environment ${field} before the callback`, () => {
    rejects({ env: { [`SPOCK_${field.toUpperCase()}`]: "9007199254740993" } }, field);
  });

  test(`runDst rejects an unsafe ping ${field} even with a safe fallback`, () => {
    rejects({
      env: { SPOCK_SEED: "5", SPOCK_STEPS: "6" },
      ping: `{"ok":true,"${field}":9007199254740993}`,
    }, field);
  });
}

test("runDst rejects malformed or fractional environment values", () => {
  rejects({ env: { SPOCK_SEED: "" } }, "seed");
  rejects({ env: { SPOCK_STEPS: "1.5" } }, "steps");
});

test("runDst rejects invalid fields in successful pings", () => {
  rejects({ ping: '{"ok":true,"seed":-1}' }, "seed");
  rejects({ ping: '{"ok":true,"steps":0.5}' }, "steps");
  rejects({ ping: '{"ok":true,"seed":"7"}' }, "seed");
  rejects({ ping: '{"ok":true,"steps":null}' }, "steps");
});

test("runDst uses exact environment values without a host", () => {
  const max = Number.MAX_SAFE_INTEGER;
  accepts({ env: { SPOCK_SEED: String(max), SPOCK_STEPS: String(max) } }, max, max);
});

test("runDst selects ping fields independently before validating fallbacks", () => {
  const env = { SPOCK_SEED: "9007199254740993", SPOCK_STEPS: "12" };
  accepts({ env, ping: '{"ok":true,"seed":9007199254740991}' }, Number.MAX_SAFE_INTEGER, 12);
  accepts({ env, ping: '{"ok":true,"seed":0,"steps":0}' }, 0, 0);
});

test("runDst validates the selected step default", () => {
  accepts({}, 0, 30);
  accepts({ defaultSteps: 0 }, 0, 0);
  rejects({ defaultSteps: Number.MAX_SAFE_INTEGER + 1 }, "steps");
});

test("DstRng still distinguishes adjacent bigint seeds above the safe number range", () => {
  assert.notEqual(new DstRng(9007199254740992n).nextU64(), new DstRng(9007199254740993n).nextU64());
});
