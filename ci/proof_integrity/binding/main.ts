// Usage: node main.ts WORK PACKAGE CLI_PIN CHECKER_PIN REV VERSION
// WORK contains cases.spock. Its siblings stub/ and wrong/ hold, respectively,
// a separately pinned test pair and the package CLI with an exchanged checker.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, readFileSync, unlinkSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";

function incomplete(reason: string): never {
    console.error("INCOMPLETE:", reason);
    process.exit(2);
}
const args = process.argv.slice(2);
const [input, directory, cliPin, checkerPin, revision, version] = args;
if (args.length !== 6 || !input || !directory || !version ||
    ![cliPin, checkerPin].every(pin => /^[a-f0-9]{64}$/.test(pin)) ||
    !/^[a-f0-9]{40}$/.test(revision)) incomplete("expected WORK PACKAGE CLI_PIN CHECKER_PIN REV VERSION");

const work = resolve(input);
const target = resolve(directory, "spock");
const native = resolve(directory, "vrai-checker");
const entry = "cases.spock";
if (!existsSync(join(work, entry))) incomplete("missing cases.spock");
const expected = { original: 4, source: 2, early: 2, sibling: 2, forward: 4, replay: 4, crossed: 4, detour: 2, artificial: 21 };
const passed = new Set<string>();
function pass(group: keyof typeof expected, label: string) {
    const key = group + " " + label;
    assert(!passed.has(key), key);
    passed.add(key);
    console.log("PASS", key);
}

function verifyPair() {
    if (!existsSync(target) || !existsSync(native)) incomplete("missing package binary");
    assert.equal(sha(readFileSync(target)), cliPin, "spock pin");
    assert.equal(sha(readFileSync(native)), checkerPin, "checker pin");
}
function sha(b: Buffer | string) { return createHash("sha256").update(b).digest("hex"); }
function object(v: unknown): Record<string, unknown> {
    assert(typeof v === "object" && v !== null && !Array.isArray(v));
    return Object.fromEntries(Object.entries(v));
}
function run(program: string, args: string[]) {
    const p = spawnSync(program, args, { cwd: work, timeout: 120000, maxBuffer: 1 << 24 });
    if (p.error) incomplete(p.error.message);
    if (p.status === null) incomplete(p.signal ?? "no exit");
    return { code: p.status, out: p.stdout, error: p.stderr.toString() };
}
function caller(model: string, pair: "package" | "stub" | "wrong" = "package") {
    const command = pair === "package" ? target : join(work, "..", pair, "spock");
    const result = run(command, ["experimental-compiled", entry, "--model", model, "--json"]);
    if (pair !== "package") return result;
    assert.equal(result.error, "");
    const json = object(JSON.parse(result.out.toString()));
    const coverage = object(json.coverage);
    assert.deepEqual(coverage.build, { version, revision, checker_sha256: checkerPin });
    assert.equal(coverage.request_id, object(json.reply).request_id);
    assert.equal(coverage.model, model);
    assert.equal(coverage.exit, result.code);
    assert.equal(coverage.verdict, result.code === 0 ? "safe" : "violation");
    return result;
}
function frame(body: string) {
    const h = Buffer.alloc(4);
    h.writeUInt32BE(Buffer.byteLength(body));
    return Buffer.concat([h, Buffer.from(body)]);
}
function decode(frame: Buffer) {
    assert.equal(frame.readUInt32BE(), frame.length - 4);
    return object(JSON.parse(frame.subarray(4).toString()));
}
function child(script: string) {
    const path = join(work, "fixture");
    writeFileSync(path, "#!/bin/sh\nset -eu\n" + script + "\n", { mode: 0o700 });
}
function quoted(path: string) { return "'" + path.replaceAll("'", "'\\''") + "'"; }
function delivered(p: ReturnType<typeof run>, code: number) {
    assert.equal(p.code, code, p.error);
    assert.equal(p.error, "");
    return object(object(JSON.parse(p.out.toString())).reply);
}
const limits = [100000, 100000, 67108864, 30000];
const state = (n: number) => ({ k: 0, a: [n] });
const labels = ["nonnegative", "bounded", "nonnegative"]
    .map(method => ({ key: "constraints", position: 3, method }));
const cut = { kind: "full_constrained", filters: labels };
const statement = "SourceStatementV11.Claim";
const duties = ["step", ["invariant", 0], ["invariant", 1], "deadlock"];
function witness(scope: unknown, path = [0, 1, 2]) {
    return { scope, duties, failure: "false", slot: 0, trace: path.map(state) };
}
function observe(model: string, filtered: boolean, safe: boolean) {
    const code = safe ? 0 : 1;
    const checked = delivered(caller(model), code);
    // Transparent second fixture captures the exact request supplied to native.
    const file = join(work, model + ".wire");
    child("/bin/cat > " + quoted(file) + "\nexec " + quoted(native) + " < " + quoted(file));
    const echoed = delivered(caller(model, "stub"), code);
    assert.deepEqual(echoed, checked);
    pass("forward", model);
    const wire = readFileSync(file);
    const request = decode(wire);
    const version = filtered ? 2 : 1;
    const source = readFileSync(join(work, entry));
    assert.deepEqual(request.files, [{ path: entry, bytes_b64: source.toString("base64"), bytes_sha256: sha(source) }]);
    assert.deepEqual(request.limits, { max_states: limits[0], max_steps: limits[1], budget: limits[2], timeout_ms: limits[3] });
    const tuple: unknown[] = [version, entry, [[entry, sha(source)]], model, {}, limits];
    // Digest the literal graph fragment in the canonical request. Never
    // reprint parsed numbers or rely on JS object enumeration for the hash.
    const start = wire.indexOf('"graph":') + 8;
    const stop = wire.lastIndexOf(',"options":');
    assert(start > 7 && stop > start);
    const raw = wire.subarray(start,stop);
    assert.deepEqual(JSON.parse(raw.toString()), request.graph);
    tuple.push(sha(raw));
    const id = sha(JSON.stringify(tuple));
    assert.equal(request.request_id, id);
    const scope = filtered ? cut : "full";
    const result = safe ? { accepted_safe: { scope, duties: ["step", ["invariant", 0], "deadlock"], states: 4 } }
        : { accepted_violation: witness(scope) };
    const reply = { schema_version: version, model, statement, request_id: id, outcome: result };
    assert.deepEqual(checked, reply);
    pass("original", model + " exit=" + code + " id=" + id);
    return { model, reply, scope, safe, code };
}
type Case = ReturnType<typeof observe>;

function refused(p: ReturnType<typeof run>, reason: string) {
    assert.equal(p.code, 70, p.error);
    assert.equal(p.out.length, 0, "verdict on " + reason);
    assert.equal(p.error, "checker transport failed: " + reason + "\n");
}
function replay(c: Case, bytes: Buffer, exit: number, marker = "") {
    const path = join(work, "response");
    writeFileSync(path, bytes);
    const mark = marker ? "echo started > " + quoted(marker) + "\n" : "";
    child(mark + "/bin/cat >/dev/null\n/bin/cat " + quoted(path) + "\nexit " + exit);
    return caller(c.model, "stub");
}
function reject(c: Case, label: string, reason: string, bytes: Buffer, exit = c.code) {
    refused(replay(c, bytes, exit), reason);
    pass("artificial", c.model + " " + label);
}
function substitute(c: Case, other: Case, peer: Case) {
    const valid = frame(JSON.stringify(c.reply));
    assert.deepEqual(delivered(replay(c, valid, c.code), c.code), c.reply);
    pass("replay", c.model);
    // A real checker receives a complete request for a different model.
    const request = quoted(join(work, peer.model + ".wire"));
    child("/bin/cat >/dev/null\nexec " + quoted(native) + " < " + request);
    refused(caller(c.model, "stub"), "foreign request id");
    pass("crossed", c.model + " vs " + peer.model);

    const scope = c.scope;
    const send = (label: string, why: string, body: unknown) =>
        reject(c, label, why, frame(JSON.stringify(body)));
    // Bind the donor's entire outcome to the recipient's genuine request, so
    // version, request ID, model, statement, duties, witness and exit all match.
    send("cross " + other.model, "route mismatch: Scope", { ...c.reply, outcome: other.reply.outcome });
    const change = (name: string, why: string, fields: Record<string, unknown>) =>
        send(name, why, { ...c.reply, outcome: c.safe
            ? { accepted_safe: { ...c.reply.outcome.accepted_safe, ...fields } }
            : { accepted_violation: { ...witness(scope), ...fields } } });
    if (c.safe) {
        change("cover too small", scope === "full" ? "cover smaller than initial behavior"
            : "cover smaller than admitted behavior", { states: 1 });
        // Same physical duties, but the recipient fails on the very first step.
        const early = scope === "full" ? "early" : "early_cut";
        const donor = delivered(caller(early), 1);
        const actual = object(object(donor.outcome).accepted_violation);
        assert.deepEqual(actual, { ...witness(scope,[0,1]), duties: ["step",["invariant",0],"deadlock"] });
        pass("early", early);
        reject({ ...c, model: early }, "safe on " + early, "safe reply contradicts initial behavior",
            frame(JSON.stringify({ ...donor, outcome: c.reply.outcome })), 0);
    } else {
        change("endpoint", "unconfirmed trace endpoint", { trace: [0,1].map(state) });
        if (scope === "full") {
            change("start", "foreign trace start", { trace: [1,2].map(state) });
            change("closing edge", "foreign trace edge", { trace: [0,2].map(state) });
            reject(c, "exit", "reply exit mismatch", valid, 0);
            reject(c, "extra frame", "second reply header", Buffer.concat([valid, valid]));
            return;
        }
        change("duty", "duty mismatch", { duties: duties.filter((_, i) => i !== 2) });
        const [a,b,last] = labels;
        const filters = (name: string, why: string, values: typeof labels) =>
            change(name, "route mismatch: " + why, { scope: { ...cut, filters: values } });
        filters("order", "Order", [b,a,last]);
        filters("equivalent method", "Method", [a,{ ...b, method: "below_four" },last]);
        filters("multiplicity", "Method", [a,b,b]);
        filters("occurrence", "Length", [a,b]);
    }
}

function swapChecker(c: Case) {
    // Prove the alternate checker can run and deliver a different valid trace.
    // Keep its script unchanged when trying the copy of the installed command.
    const marker = join(work, "launched");
    const outcome = { accepted_violation: witness(c.scope, [0,3,1,2]) };
    const alternate = { ...c.reply, outcome };
    const result = replay(c, frame(JSON.stringify(alternate)), 1, marker);
    assert.deepEqual(delivered(result, 1), alternate);
    assert(existsSync(marker));
    unlinkSync(marker);
    pass("detour", c.model);

    assert.equal(sha(readFileSync(join(work, "..", "wrong", "spock"))), cliPin);
    assert.equal(sha(readFileSync(join(work, "..", "wrong", "vrai-checker"))),
        sha(readFileSync(join(work, "..", "stub", "vrai-checker"))));
    const replaced = caller(c.model, "wrong");
    assert.equal(replaced.code, 70);
    assert.equal(replaced.out.length, 0);
    assert.equal(replaced.error, "checker identity mismatch\n");
    assert(!existsSync(marker), "substitute launched before pin check");
    pass("sibling", c.model);
}
// Reuse the same model name and file path with a different reachable result.
// The installed pair must change both its answer and its request identity.
function swapSource(c: Case) {
    const path = join(work, entry);
    const before = readFileSync(path, "utf8");
    try {
        writeFileSync(path, before.replace("self.n != 2", "self.n <= 3"));
        const safe = delivered(caller(c.model), 0);
        assert.notEqual(safe.request_id, c.reply.request_id);
        assert.deepEqual(safe.outcome, { accepted_safe: { scope: c.scope, duties, states: 4 } });
        pass("source", c.model + " safe id=" + safe.request_id);
        reject(c, "prior source", "foreign request id", frame(JSON.stringify(c.reply)), 1);
    } finally {
        writeFileSync(path, before);
    }
}

verifyPair();
const plain = observe("plain", false, false);
const filtered = observe("filtered", true, false);
const whole = observe("whole", false, true);
const confined = observe("confined", true, true);
for (const [c,other,peer] of [[plain,filtered,whole],[filtered,plain,confined],
                              [whole,confined,plain],[confined,whole,filtered]]) {
    if (!c.safe) {
        swapSource(c);
        swapChecker(c);
    }
    substitute(c,other,peer);
}
verifyPair();
for (const [group, count] of Object.entries(expected)) {
    assert.equal([...passed].filter(key => key.startsWith(group + " ")).length, count, group);
}
console.log("PASS package: 4 originals, 2 changed sources, 2 early witnesses, 2 exchanged siblings refused, both pins matched before and after.",
    "Separate test command: 4 forwards, 4 matching replays, 4 crossed requests through the package checker refused, 2 detours, 21 artificial replies refused.");
