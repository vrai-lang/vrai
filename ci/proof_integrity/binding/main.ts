// Black-box delivery checks. The test adapter, never the shipping command,
// supplies a separately pinned test build for each artificial child.
// Usage: node main.ts WORK TARGET NATIVE PROPOSALS [installed]
// TARGET CHILD SHA ENTRY MODEL runs the test pair in WORK. In installed mode
// it must return the installed JSON, diagnostic and exit unchanged.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, readFileSync, unlinkSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";

const [work, target, native, proposals] = process.argv.slice(2,6).map(p => resolve(p));
const mode = process.argv[6] ?? "example";
assert(["example", "installed"].includes(mode) && proposals);
const entry = "cases.spock";
const installed = mode === "installed";
function sha(b: Buffer | string) { return createHash("sha256").update(b).digest("hex"); }
function object(v: unknown): Record<string, unknown> {
    assert(typeof v === "object" && v !== null && !Array.isArray(v));
    return Object.fromEntries(Object.entries(v));
}
function run(program: string, args: string[], input?: Buffer, cwd = work) {
    const p = spawnSync(program, args, { cwd, input, timeout: 120000, maxBuffer: 1 << 24 });
    if (p.error) throw p.error;
    assert(p.status !== null, p.signal ?? "no exit");
    return { code: p.status, out: p.stdout, error: p.stderr.toString() };
}
function caller(program: string, model: string, pin = sha(readFileSync(program))) {
    return run(target, [program, pin, entry, model]);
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
    return path;
}
function quoted(path: string) { return "'" + path.replaceAll("'", "'\\''") + "'"; }
function delivered(p: ReturnType<typeof run>, code: number) {
    assert.equal(p.code, code, p.error);
    const json = object(JSON.parse(p.out.toString()));
    return installed ? object(json.reply) : json;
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
    const checked = delivered(caller(native, model), code);
    // Transparent second fixture captures the exact request supplied to native.
    const file = join(work, model + ".wire");
    const tee = child("/bin/cat > " + quoted(file) + "\nexec " + quoted(native) + " < " + quoted(file));
    const echoed = delivered(caller(tee, model), code);
    assert.deepEqual(echoed, checked);
    const wire = readFileSync(file);
    const request = decode(wire);
    const version = filtered ? 2 : 1;
    const source = readFileSync(join(work, entry));
    assert.deepEqual(request.files, [{ path: entry, bytes_b64: source.toString("base64"), bytes_sha256: sha(source) }]);
    assert.deepEqual(request.limits, { max_states: limits[0], max_steps: limits[1], budget: limits[2], timeout_ms: limits[3] });
    const tuple: unknown[] = [version, entry, [[entry, sha(source)]], model, {}, limits];
    // Digest the literal graph fragment in the canonical request. Never
    // reprint parsed numbers or rely on JS object enumeration for the hash.
    if (installed) {
        const start = wire.indexOf('"graph":') + 8;
        const stop = wire.lastIndexOf(',"options":');
        assert(start > 7 && stop > start);
        const raw = wire.subarray(start,stop);
        assert.deepEqual(JSON.parse(raw.toString()), request.graph);
        tuple.push(sha(raw));
    }
    const id = sha(JSON.stringify(tuple));
    assert.equal(request.request_id, id);
    const scope = filtered ? cut : "full";
    const result = safe ? { accepted_safe: { scope, duties: ["step", ["invariant", 0], "deadlock"], states: 4 } }
        : { accepted_violation: witness(scope) };
    const reply = { schema_version: version, model, statement, request_id: id, outcome: result };
    assert.deepEqual(checked, reply);
    console.log("PASS original", model, code, id);
    return { model, reply, wire, scope, safe, code };
}
type Case = ReturnType<typeof observe>;

type Result = ReturnType<typeof run>;
const probes = new Map<string, { invoke: () => Result, check: (p: Result) => void }>();
function negative(label: string, invoke: () => Result, check: (p: Result) => void) {
    assert(!probes.has(label),label);
    check(invoke());
    probes.set(label,{ invoke, check });
    console.log("PASS refused", label);
}
function replay(c: Case, bytes: Buffer, exit: number) {
    const path = join(work, "response");
    writeFileSync(path, bytes);
    const script = child("/bin/cat >/dev/null\n/bin/cat " + quoted(path) + "\nexit " + exit);
    return caller(script,c.model);
}
function reject(c: Case, label: string, reason: string, bytes: Buffer, exit: number) {
    console.log("EXPECT", c.model, label, reason);
    negative(c.model + " " + label, () => replay(c,bytes,exit), p => {
        assert.equal(p.code, installed ? 70 : 15, "FINDING " + label + " " + p.out + p.error);
        assert.equal(p.out.length, 0, "verdict on " + label);
        assert(p.error.includes(reason), label + " expected " + reason + " got " + p.error);
        if (label.includes("duplicate")) assert(p.error.includes("duplicate field"), p.error);
    });
}
function substitute(c: Case, other: Case, sameVersion: Case) {
    const payload = JSON.stringify(c.reply);
    const scope = c.scope;
    assert.deepEqual(delivered(replay(c,frame(payload),c.code),c.code),c.reply);
    const send = (label: string, why: string, body: unknown, exit = c.code) =>
        reject(c, label, why, frame(JSON.stringify(body)), exit);
    send("same version", "foreign request id", sameVersion.reply, sameVersion.code);
    send("only id", "foreign request id", { ...c.reply, request_id: sameVersion.reply.request_id });
    send("only model", "wrong reply model", { ...c.reply, model: sameVersion.model });
    send("whole reply " + other.model, "wrong reply version", other.reply);
    // Bind the donor's entire outcome to the recipient's genuine request, so
    // version, request ID, model, statement, duties, witness and exit all match.
    send("cross " + other.model, "route mismatch: Scope", { ...c.reply, outcome: other.reply.outcome });
    const change = (name: string, why: string, fields: Record<string, unknown>) =>
        send(name, why, { ...c.reply, outcome: c.safe
            ? { accepted_safe: { ...c.reply.outcome.accepted_safe, ...fields } }
            : { accepted_violation: { ...witness(scope), ...fields } } });
    if (c.safe) {
        change("cover size", "invalid cover size", { states: 0 });
        change("cover too small", scope === "full" ? "cover smaller than initial behavior"
            : "cover smaller than admitted behavior", { states: 1 });
        change("duty", "duty mismatch", { duties: ["step","deadlock"] });
        // Same physical duties, but the recipient fails on the very first step.
        const early = scope === "full" ? "early" : "early_cut";
        const donor = delivered(caller(native, early), 1);
        const actual = object(object(donor.outcome).accepted_violation);
        assert.deepEqual(actual, { ...witness(scope,[0,1]), duties: ["step",["invariant",0],"deadlock"] });
        reject({ ...c, model: early }, "safe on " + early, "safe reply contradicts initial behavior",
            frame(JSON.stringify({ ...donor, outcome: c.reply.outcome })), 0);
    } else {
        change("failure slot", "wrong failure slot", { slot: 1 });
        change("duty", "duty mismatch", { duties: duties.filter((_, i) => i !== 2) });
        change("start", scope === "full" ? "foreign trace start" : "unconfirmed admitted start",
            { trace: [1,2].map(state) });
        change("closing edge", scope === "full" ? "foreign trace edge" : "unconfirmed admitted edge",
            { trace: [0,2].map(state) });
        change("endpoint", "unconfirmed trace endpoint", { trace: [0,1].map(state) });
    }
    if (scope !== "full") {
        const [a,b,last] = labels;
        const filters = (name: string, why: string, values: typeof labels) =>
            change(name, "route mismatch: " + why, { scope: { ...cut, filters: values } });
        filters("order", "Order", [b,a,last]);
        filters("equivalent method", "Method", [a,{ ...b, method: "below_four" },last]);
        filters("multiplicity", "Method", [a,b,b]);
        filters("occurrence", "Length", [a,b]);
        filters("position", "Position", [a,{ ...b, position: 2 },last]);
    }
    send("statement", "wrong statement", { ...c.reply, statement: "Other.Claim" });
    send("exit", "reply exit mismatch", c.reply, 1 - c.code);
    send("late failure", "reply exit mismatch", c.reply, 70);
    reject(c, "duplicate", "invalid reply schema", frame('{"model":"' + c.model + '",' + payload.slice(1)), c.code);
    reject(c, "nested duplicate", "invalid reply schema",
        frame(payload.replace('"scope":', '"scope":"full","scope":')), c.code);
    reject(c, "trailing byte", "trailing reply bytes", Buffer.concat([frame(payload), Buffer.of(0)]), c.code);
    reject(c, "extra frame", "second reply header", Buffer.concat([frame(payload), frame(payload)]), c.code);
}

// Only the proposal function differs in this fixture executable. In particular
// no digest, checker decision, or serialized reply is patched by the fixture.
function evidence(c: Case) {
    function inspect(p: Result, exit: number) {
        assert.equal(p.code, exit, p.error + p.out);
        const body = decode(p.out);
        assert.deepEqual(body, { ...c.reply, outcome: body.outcome });
        return body;
    }
    const filtered = c.scope !== "full";
    if (!c.safe) {
        const alternate = inspect(run(proposals, ["detour"], c.wire), 1);
        assert.deepEqual(alternate.outcome, { accepted_violation: witness(c.scope, [0,3,1,2]) });
        const marker = join(work, "launched");
        const detour = () => child("echo started > " + quoted(marker) + "\nexec " + quoted(proposals) + " detour");
        assert.deepEqual(delivered(caller(detour(),c.model),1), alternate);
        assert(existsSync(marker));
        unlinkSync(marker);
        negative(c.model + " pin", () => caller(detour(),c.model,sha(readFileSync(native))), replaced => {
            assert.equal(replaced.code, installed ? 70 : 15);
            assert.equal(replaced.out.length,0);
            assert(replaced.error.includes(installed ? "checker identity mismatch" : "program digest mismatch"));
            assert(!existsSync(marker), "substitute launched before pin check");
        });
        console.log("PASS", c.model, "accepted pinned alternate, refused substituted executable before launch");
    }
    const tests = c.safe ? [["singleton", filtered ? "missingSuccessor" : "unclean tree"],
                        ["bytes", "proposal encoding"]] :
        [["start", filtered ? "trailStart" : "trail start"],
         ["closing", filtered ? "invalidTrail" : "failure or edge"],
         ["slot", "failure slot"], ["bytes", "proposal encoding"]];
    for (const [kind, why] of tests) {
        const refusal = object(object(inspect(run(proposals,[kind],c.wire),15).outcome).refused);
        assert.equal(refusal.kind, "invalid");
        assert.equal(typeof refusal.reason, "string");
        assert(String(refusal.reason).split(".").at(-1) === why, JSON.stringify(refusal));
        console.log("PASS", c.model, kind, refusal.reason);
        const detached = run(proposals, ["detached",kind], c.wire);
        assert.deepEqual(inspect(detached,c.code), c.reply);
        assert.throws(() => inspect(detached,15), assert.AssertionError);
        console.log("RED detached proposal",c.model,kind);
    }
}
const plain = observe("plain", false, false);
const filtered = observe("filtered", true, false);
const whole = observe("whole", false, true);
const confined = observe("confined", true, true);
for (const [c,other,peer] of [[plain,filtered,whole],[filtered,plain,confined],
                              [whole,confined,plain],[confined,whole,filtered]]) {
    substitute(c,other,peer);
    evidence(c);
}
negative("timeout", () => {
    const stall = child("/bin/cat >/dev/null\nexec /bin/sleep 34");
    return caller(stall, "plain");
}, timeout => {
    assert.equal(timeout.code, installed ? 70 : 15);
    assert.equal(timeout.out.length,0);
    assert(/\btimeout\b/i.test(timeout.error),timeout.error);
});

// Mutation testing is confined to the recipe's disposable example workspace.
// Rebuild from the original each time. Never count a compiler error, crash,
// generic refusal or other unintended failure as a detected mutation.
function sensitivity() {
    const root = join(work,"..","spock");
    assert.equal(process.cwd(),root);
    assert.equal(work,join(process.env.TMPDIR ?? "", "input"));
    assert.equal(target,join(root,"../target/debug/examples/compiled_source"));
    assert(!existsSync(join(root,".git")) && !existsSync(join(root,"../.git")));
    const source = join(root,"crates/spock/examples/compiled_source.rs");
    const routes = join(root,"crates/spock/examples/compiled_route/route.rs");
    const contradiction = 'bail!("safe reply contradicts initial behavior")';
    const plainBranch = "Err(report) => match report.outcome {\n                    Replay::InvariantViolated { .. } => {\n                        ";
    const filteredBranch = "if let Err(report) = vm.push(&event(1, Seen::Unknown)?) {\n                match report.outcome {\n                    Replay::InvariantViolated { .. } => {\n                        ";
    const edits: [string, string, string, string, string?][] = [
        ["plain pin", source, 'ensure!(format!("{:x}", hash.finalize()) == expected, "program digest mismatch");', ""],
        ["plain only id", source, 'ensure!(reply.request_id == r.request_id, "foreign request id");', "", "route mismatch: RequestId"],
        ["whole only model", source, 'ensure!(reply.model == r.model, "wrong reply model");', "", "route mismatch: Model"],
        ["plain statement", source, 'ensure!(reply.statement == statement, "wrong statement");', "let _ = statement;", "route mismatch: Statement"],
        ["plain whole reply filtered", source, 'ensure!(reply.schema_version == r.schema_version, "wrong reply version");', "", "foreign request id"],
        ["whole cross confined", routes, "Err(Refusal::Scope)", "Ok(())"],
        ["confined cover size", source, "(1..=r.limits.max_states).contains(&self.states)", "true",
            "cover smaller than admitted starts"],
        ["whole cover too small", source, "n > 0 && n <= self.states", "n > 0"],
        ["confined cover too small", source, "seen.len() <= self.states", "true"],
        ["early safe on early", source, plainBranch + contradiction, plainBranch + "1"],
        ["early_cut safe on early_cut", source, filteredBranch + contradiction, filteredBranch + "()"],
        ["plain start", source, 'bail!("foreign trace start")', "()"],
        ["plain closing edge", source, 'bail!("foreign trace edge")', "()"],
        ["filtered start", source, "starts.iter().any(|s| s.fields == args)", "true", "unconfirmed trace prefix"],
        ["filtered closing edge", source, "steps.iter().any(|s| s.next_state.fields == args)", "true", "foreign trace edge"],
        ["plain endpoint", source, 'bail!("unconfirmed trace endpoint")', "()"],
        ["filtered failure slot", source, "slot == index + usize::from(bounded)", "true"],
        ["filtered duty", routes, "if reply.duties != self.duties", "if false"],
        ["plain cross filtered", routes, "Err(Refusal::Scope)", "Ok(())"],
        ["confined order", routes, "if want == got", "if actual.contains(want)"],
        ["filtered equivalent method", routes, "if want == got", "if want.position == got.position"],
        ["confined multiplicity", routes,
            "for (want, got) in expected.iter().zip(actual) {\n                    if want == got",
            "for (i, (want, got)) in expected.iter().zip(actual).enumerate() {\n                    " +
            "if want == got || (expected[..i].contains(want) && actual[..i].contains(got))"],
        ["filtered occurrence", routes, "if actual.len() != expected.len()", "if false"],
        ["confined position", routes, "if want == got", "if want.key == got.key && want.method == got.method"],
        ["whole exit", source, "(Outcome::AcceptedSafe(s), 0)", "(Outcome::AcceptedSafe(s), _)"],
        ["plain late failure", source, "(Outcome::AcceptedViolation(v), 1)", "(Outcome::AcceptedViolation(v), _)"],
        ["whole trailing byte", source, 'ensure!(extra.is_empty(), "trailing reply bytes");', ""],
        ["filtered extra frame", source, 'ensure!(extra.len() != 4, "second reply header");', "", "trailing reply bytes"],
        ["plain duplicate", source, "let reply: Envelope = serde_json::from_slice::<WireValue>(&self.body)",
            // Last key wins only at the top level. WireValue preserves raw nested fields.
            "let normalized = serde_json::to_vec(&serde_json::from_slice::<std::collections::BTreeMap<String,WireValue>>(&self.body)?)?; " +
            "let reply: Envelope = serde_json::from_slice::<WireValue>(&normalized)"],
        ["confined nested duplicate", source,
            "WireValue::deserialize(d)?.object().map_err(serde::de::Error::custom)",
            "let fields = std::collections::BTreeMap::<String,WireValue>::deserialize(d)?; " +
            "WireValue(serde_json::value::to_raw_value(&fields).map_err(<D::Error as serde::de::Error>::custom)?).object().map_err(serde::de::Error::custom)"],
        ["timeout", source, "let mut timeout = r.limits.timeout_ms;", "let mut timeout = 60000_u64;", "truncated reply header"],
    ];
    for (const [label, path, before, after, fallback] of edits) {
        const probe = probes.get(label);
        assert(probe,label);
        const original = readFileSync(path,"utf8");
        assert.equal(original.split(before).length,2,"mutation site drift " + label);
        try {
            writeFileSync(path,original.replace(before,after));
            const build = run("cargo",["build","--quiet","--locked","--jobs","4","-p","spock-cli",
                "--example","compiled_source","--config",'profile.dev.package."*".opt-level=0'],undefined,root);
            assert.equal(build.code,0,build.error);
            const observed = probe.invoke();
            if (fallback) {
                assert.equal(observed.code,15,observed.error);
                assert(observed.error.includes(fallback),label + " " + observed.error);
            } else {
                assert(observed.out.length > 0,label + " " + observed.error);
                object(JSON.parse(observed.out.toString()));
            }
            assert.throws(() => probe.check(observed), assert.AssertionError, "survived " + label);
            console.log("RED without",label,"observed",fallback ?? "delivered reply");
        } finally {
            writeFileSync(path,original);
        }
    }
}
if (!installed) sensitivity();
