import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { statSync, writeSync } from "node:fs";
import { performance } from "node:perf_hooks";
import { array, object, sha, str, type Request } from "./cases.ts";

export type Limits = { states: number, steps: number, bytes: number, ms: number };
export type Program = { caller: string, checker: string, digest: string, limits: Limits, verify?: () => void, timeFile?: (r: Request) => string, diagnostic?: (r: Request, stderr: string) => void };
export type Observation = {
    verdict: "safe" | "safe under filters" | "conditional recurrence" | "lost reply" | "changed input" | "wrong answer" | "violation" | "refusal" | "missing" | "timeout" | "crash" | "garbage"
        | "error as expected" | "source error" | "not replayable" | "unclassified",
    version?: number, scope?: "full" | "filtered" | "projected" | "one_occurrence", bytes?: number, reason: string, states: number | null, exit: number | null, ms: number,
};

export const occurrenceCategory = "one occurrence violation";
export const fairCategory = "fair refinement violation";
export function category(r: Observation) {
    if (r.version === 9 && r.verdict === "violation") return fairCategory;
    if (r.scope === "one_occurrence") return occurrenceCategory;
    if (r.verdict !== "refusal") return r.verdict;
    const why = r.reason.toLowerCase();
    if (why.startsWith("transport refused: unsupported route: ")) {
        const route = why.slice("transport refused: unsupported route: ".length);
        return route.match(/^unsupported settings \(omitted\("([a-z_]+)"\)\)$/)?.[1]
            ?? route.split(" (")[0].replace(/[^a-z ]/g, "").trim();
    }
    // A single broad response cannot identify which unsupported feature was encountered.
    if (why.startsWith("transport refused: filtered refusal exhausted:")) return "size";
    if (why.includes("request limit") || why.includes("request too large")) return "size";
    if (why.includes("scope, filters or pending duties")) return "scope/filters/pending";
    if (/constraint|filter/.test(why)) return "constraints";
    if (/projection|projected/.test(why)) return "projection";
    if (/temporal|fairness|liveness|deadline|branching/.test(why)) return "temporal";
    if (/start|initial state|empty init/.test(why)) return "start set";
    if (/integer width|float|decimal|numeral|number format|rational/.test(why)) return "number format";
    if (/exhausted|too large|depth|byte limit/.test(why)) return "size";
    if (/expression|evaluation gap|unsupported operator/.test(why)) return "unsupported expression";
    if (/unbound|needs atoms/.test(why)) return "unbound";
    if (why.startsWith("specification error:")) return "specification";
    if (why.startsWith("transport refused:")) return "transport";
    return "other";
}

const cap = 16 * 1024 * 1024;
function execute(p: Program, r: Request) {
    return new Promise<{ stdout: Buffer, stderr: string, exit: number | null, problem: string }>(resolve => {
        // The Rust caller launches another process. Stop the whole group at the wall limit.
        const args = [p.caller, p.checker, p.digest, r.entry, r.model];
        if (p.timeFile) args.unshift("/usr/bin/time", process.platform === "darwin" ? "-l" : "-v", "-o", p.timeFile(r));
        const child = spawn(args[0], args.slice(1),
            { detached: true, stdio: ["ignore", "pipe", "pipe"] });
        const out: Buffer[] = [], err: Buffer[] = [];
        let size = 0, problem = "";
        function stop(why: string) {
            if (problem) return;
            problem = why;
            if (child.pid) {
                try { process.kill(-child.pid, "SIGKILL"); }
                catch (error) { if (!(error instanceof Error && "code" in error && error.code === "ESRCH")) throw error; }
            }
        }
        const timer = setTimeout(() => stop("wall timeout"), p.limits.ms);
        for (const [stream, chunks] of [[child.stdout, out], [child.stderr, err]] as const) {
            stream.on("data", (data: Buffer) => {
                size += data.length;
                if (size > cap + 65536) stop("excess output");
                else chunks.push(data);
            });
        }
        child.on("error", error => stop(error.message));
        child.on("close", (exit, signal) => {
            clearTimeout(timer);
            resolve({ exit, stdout: Buffer.concat(out), stderr: Buffer.concat(err).toString("utf8"),
                problem: problem || signal || "" });
        });
    });
}

function fields(x: unknown, names: string) {
    const o = object(x);
    assert.deepEqual(Object.keys(o).sort(), names.split(" ").sort(), "reply fields");
    return o;
}
function nat(x: unknown, max = Number.MAX_SAFE_INTEGER) {
    assert(typeof x === "number" && Number.isSafeInteger(x) && x >= 0 && x <= max);
    return x;
}
function tuple(x: unknown, n: number) {
    const xs = array(x);
    assert.equal(xs.length, n);
    return xs;
}
function witness(x: unknown, limits: Limits) {
    const nodes = array(x);
    assert(nodes.length > 0 && nodes.length <= limits.states && nodes.length - 1 <= limits.steps);
    for (const node of nodes) {
        const state = fields(node, "k a");
        assert.equal(state.k, 0);
        array(state.a);
    }
    return nodes.length;
}
function cover(x: unknown, limits: Limits) {
    const n = nat(x, limits.states);
    assert(n > 0);
    return { verdict: "safe", scope: "full", reason: "", states: n } as const;
}

// These are caller publications, not raw checker frames. Rust already checked the
// plan, source locations and replay. A hold has no reported cover cardinality.
function family(raw: unknown, id: string, model: string, limits: Limits, exit: number | null) {
    const held = exit === 0;
    assert(held || exit === 1);
    const out = fields(raw, held ? "held" : "failed");
    const failure = held ? undefined : object(out.failed);
    const r = fields(failure ? failure.reply : out.held,
        "schema_version request_id model statement scope labels duties place description finding");
    assert.equal(r.schema_version, 3);
    assert.equal(r.request_id, id);
    assert.equal(r.model, model);
    assert.equal(r.scope, "full");
    const match = str(r.statement).match(/^(Temporal|Behavior|Branch|Past)StatementV11\.Claim$/);
    assert(match);
    const name = match[1].toLowerCase();
    const desc = fields(r.description, name)[name];
    if (name === "temporal") {
        for (const part of array(fields(desc, "parts").parts)) assert(["initial", "invariant", "live"].includes(str(part)));
    } else if (name === "behavior") {
        const lists = fields(fields(desc, "lists").lists, "asked owed model vacant views");
        for (const list of Object.values(lists)) array(list);
    } else {
        const query = fields(desc, name === "past" ? "asked kind" : "asked");
        assert.equal(query.asked, "unsupported");
        if (name === "past" && query.kind !== "past") nat(fields(query.kind, "within").within);
    }
    assert.equal(array(r.duties)[0], "step");
    const place = fields(r.place, "position index");
    assert.equal(place.index, 0);
    const labels = array(r.labels).map((x, i) => {
        const label = fields(x, "key position methods");
        assert.equal(label.position, i);
        array(label.methods).forEach(str);
        return str(label.key);
    });
    assert.equal(labels[nat(place.position)], "properties");
    assert.equal(labels.filter(k => k === "properties").length, 1);
    if (!failure) {
        assert.equal(r.finding, "holds");
        return { verdict: "safe", scope: "full", states: null, reason: str(r.statement) } as const;
    }
    const branch = name === "branch";
    const tag = Object.keys(object(r.finding))[0];
    assert(branch ? tag === "start" || tag === "path" : tag === "loop");
    fields(failure, tag === "loop" ? "reply replay base_safety" : "reply replay");
    if (tag === "loop") {
        // Full scope and echoed duties describe the request. A loop refutes only its property.
        assert.equal(failure.base_safety, "unproved_by_refutation", "loop base_safety");
        assert(["steps_replayed_fairness_and_property_by_proved_checker", "replayed_completely"].includes(str(failure.replay)));
    } else assert.equal(failure.replay, "closed_graph_by_proved_checker");
    const finding = fields(fields(r.finding, tag)[tag],
        tag === "start" ? "slot state" : tag === "path" ? "slot states" : "slot path back");
    assert.equal(finding.slot, place.index);
    const states = witness(tag === "start" ? [finding.state] : branch ? finding.states : finding.path, limits);
    if (!branch) assert(states <= limits.steps, "missing return step");
    const back = branch ? "" : " back " + nat(finding.back, states - 1);
    const safety = tag === "loop" ? " base_safety=" + failure.base_safety : "";
    return { verdict: "violation", scope: "full", states,
        reason: name + " " + tag + " slot " + finding.slot + back + " " + failure.replay + safety } as const;
}

// The caller has already matched each occurrence against the bound source.
// A v9 refutation settles one target clause. Cover cardinality is a search observation.
function joint(raw: unknown, id: string, model: string, limits: Limits, exit: number | null) {
    const loop = "refuted" in object(raw) ? fields(raw, "refuted failure") : undefined;
    const r = fields(loop ? loop.refuted : raw, "schema_version request_id statement model scope finding search_reported_states keys properties steps source views target maps assumptions invariants deadlock terminal");
    assert.equal(exit, loop ? 1 : 0);
    const v = nat(r.schema_version);
    assert(v === 6 || v === 8 || v === 9);
    assert.equal(r.statement, (v === 6 ? "Behavior" : v === 8 ? "Branch" : "FairRefine") + "StatementV11.Claim");
    assert.equal(r.model, model);
    assert.equal(r.request_id, id);
    assert.equal(r.finding, loop ? "fairness_false" : "holds");
    assert(typeof r.deadlock === "boolean" && typeof r.terminal === "boolean");
    function slot(x: unknown) {
        const k = fields(x, "position index");
        nat(k.position);
        return nat(k.index);
    }
    const keys = array(r.keys);
    keys.forEach((x, i) => assert.equal(slot(x), i));
    assert.equal(array(r.properties).map(str).length, keys.length);
    for (const x of [...array(r.assumptions), ...array(r.invariants)]) {
        const [position, index] = tuple(x, 2);
        nat(position);
        nat(index);
    }
    array(r.steps).forEach((x, i) => {
        const [position, index, name] = tuple(x, 3);
        nat(position);
        assert.equal(index, i);
        str(name);
    });
    if (v !== 9) assert(keys.length && (keys.length > 1 || array(r.steps).length));
    else assert.equal(array(r.steps).length, 0);
    array(r.views).forEach(slot);
    for (const item of [...array(r.source), ...array(r.target)]) {
        const x = fields(item, "at_ strong names values");
        slot(x.at_);
        assert(typeof x.strong === "boolean");
        assert.equal(array(x.names).map(str).length, array(x.values).length);
    }
    assert.equal(array(r.maps).length, v === 9 ? 1 : 0);
    assert.equal(array(r.target).length > 0, v === 9);
    for (const item of array(r.maps)) {
        const x = fields(item, "slot specPath mapPath specFile mapFile initFile nextFile");
        slot(x.slot);
        for (const path of [x.specPath, x.mapPath]) assert(array(path).map(str).length);
        [x.specFile, x.mapFile, x.initFile, x.nextFile].forEach(str);
    }
    const reported = cover(r.search_reported_states, limits);
    if (loop) {
        assert.equal(v, 9);
        const f = fields(loop.failure, "slot clause instance path back base_safety omitted undecided_target undecided_properties");
        const target = array(r.target);
        const index = nat(f.clause, target.length - 1);
        assert.deepEqual(f.slot, object(array(r.maps)[0]).slot);
        assert.deepEqual(f.instance, target[index]);
        assert.equal(f.base_safety, "unproved_by_refutation");
        assert.deepEqual(f.undecided_properties, keys);
        assert.deepEqual(f.undecided_target, target.map((_, i) => i).filter(i => i !== index));
        const scope = keys.length ? "projected" : "full";
        assert.equal(r.scope, scope);
        const omitted: [string, number][] = [];
        if (keys.length) {
            omitted.push(["properties", nat(object(keys[0]).position)]);
            const source = array(r.source);
            if (source.length) omitted.push(["fairness", nat(object(object(source[0]).at_).position)]);
            omitted.sort((a, b) => a[1] - b[1]);
        }
        assert.deepEqual(f.omitted, omitted);
        const states = witness(f.path, limits);
        assert(states <= limits.steps && states <= 10000 && reported.states <= 4096);
        const back = nat(f.back, states - 1);
        // A checked target failure leaves safety and every sibling open, even at full scope.
        const open = { omitted, undecided_target: f.undecided_target, undecided_properties: keys };
        return { version: v, verdict: "violation", scope, states,
            reason: "fairness_false clause " + index + " back " + back +
                " base_safety=unproved_by_refutation " + JSON.stringify(open) } as const;
    }
    assert.equal(r.scope, "full");
    return { version: v, ...reported, reason: str(r.statement) + " search reported states" };
}

function steps(raw: unknown, id: string, model: string, limits: Limits, exit: number | null) {
    const r = fields(raw, "schema_version request_id statement model position rules scope expect kind answer");
    assert.equal(r.schema_version, 4);
    assert.equal(r.statement, "StepStatementV11.Claim");
    assert.equal(r.model, model);
    assert.equal(r.request_id, id);
    nat(r.position);
    const rules = array(r.rules);
    assert(rules.length && rules.every(x => str(x).length > 0));
    const scope = r.scope;
    assert(scope === "full" || scope === "projected");
    if (scope === "full") assert.equal(r.expect, null);
    else assert.notEqual(nat(r.expect), r.position);
    if (r.kind === "safe") {
        assert.equal(exit, 0);
        assert.equal(scope, "full");
        const answer = fields(r.answer, "states edges");
        nat(answer.edges, limits.steps);
        return cover(answer.states, limits);
    }
    assert.equal(exit, 1);
    assert(r.kind === "state" || r.kind === "edge");
    const answer = fields(r.answer, "slot trace");
    const states = witness(answer.trace, limits);
    const slot = nat(answer.slot);
    if (r.kind === "edge") assert(states >= 2 && slot < rules.length);
    return { verdict: "violation", scope, states,
        reason: r.kind + " slot " + slot + (scope === "projected" ? " expect@" + r.expect : "") } as const;
}

function composition(raw: unknown, id: string, model: string, limits: Limits, exit: number | null) {
    const [head, body] = tuple(raw, 2);
    const header = tuple(head, 6);
    assert.deepEqual(header.slice(0, 5), [5, id, model, "full", []]);
    const [statement, bindings, locations] = tuple(header[5], 3);
    for (const item of array(bindings)) {
        const [effect, handler, pos] = tuple(item, 3);
        assert(str(effect) && str(handler));
        nat(pos);
    }
    if (statement === "ComposeStatementV11.Claim") assert.deepEqual(locations, []);
    else {
        assert.equal(statement, "ComposeStatementV11.ImportClaim");
        const [items, origins, copies] = tuple(locations, 3);
        for (const item of array(items)) {
            const [file, pos] = tuple(item, 2);
            str(file);
            nat(pos);
        }
        for (const origin of array(origins)) {
            const [tag, file, i, k] = array(origin);
            assert(tag === "entry" || tag === "value" || tag === "given");
            tuple(origin, tag === "value" ? 3 : 4);
            str(file);
            if (tag === "entry") str(i);
            else nat(i);
            if (tag !== "value") nat(k);
        }
        for (const copy of array(copies)) tuple(copy, 3).forEach(str);
    }
    if (exit === 0) {
        const [tag, n] = tuple(body, 2);
        assert.equal(tag, "safe");
        return cover(n, limits);
    }
    assert.equal(exit, 1);
    const [tag, slot, path] = tuple(body, 3);
    assert.equal(tag, "predicateFalse");
    return { verdict: "violation", scope: "full", states: witness(path, limits), reason: "predicateFalse slot " + nat(slot) } as const;
}

function filters(raw: unknown) {
    const scope = fields(raw, "kind filters");
    assert.equal(scope.kind, "full_constrained");
    const labels = array(scope.filters);
    assert(labels.length > 0);
    for (const item of labels) {
        const label = fields(item, "key position method");
        assert(label.key === "constraints" || label.key === "step_constraints");
        assert(typeof label.position === "number" && Number.isSafeInteger(label.position) && label.position >= 0);
        assert(str(label.method).length > 0);
    }
}

function confined(raw: unknown, id: string, model: string, limits: Limits, exit: number | null) {
    const r = fields(raw, "schema_version request_id model statement scope keys properties labels fairness duties search_reported_states finding");
    assert.equal(r.schema_version, 10);
    assert.equal(r.model, model);
    assert.equal(r.request_id, id);
    filters(r.scope);
    const keys = array(r.keys);
    assert(keys.length > 0 && keys.length <= 32);
    const position = nat(object(keys[0]).position);
    keys.forEach((key, index) => assert.deepEqual(key, {position, index}));
    assert.equal(array(r.properties).map(str).length, keys.length);
    for (const item of array(r.labels)) {
        const label = fields(item, "key position methods");
        assert(["init", "next", "assumptions", "invariants", "terminal", "deadlock", "fairness"].includes(str(label.key)));
        nat(label.position);
        array(label.methods).forEach(str);
    }
    for (const item of array(r.fairness)) {
        const f = fields(item, "at_ strong names values");
        const k = fields(f.at_, "position index");
        nat(k.position);
        nat(k.index);
        assert.equal(typeof f.strong, "boolean");
        assert.equal(array(f.names).map(str).length, array(f.values).length);
    }
    const duties = array(r.duties);
    assert.equal(duties[0], "step");
    for (const item of duties.slice(1)) {
        if (item === "range" || item === "deadlock") continue;
        const [tag, index] = tuple(item, 2);
        assert(tag === "invariant" || tag === "terminal");
        nat(index);
    }
    const states = nat(r.search_reported_states, Math.min(8192, limits.states));
    assert(states > 0);
    if (r.statement === "RecurrenceStatementV11.Claim") {
        assert.equal(exit, 0);
        const result = fields(fields(r.finding, "conditional_recurrence").conditional_recurrence, "place premise");
        assert.deepEqual(keys, [result.place]);
        assert(["impossible", "unknown", "witnessed"].includes(str(result.premise)));
        // No unconditional answer, even when the checker exits successfully.
        return { verdict: "conditional recurrence", scope: "filtered", states, reason: "premise=" + result.premise } as const;
    }
    assert.equal(r.statement, "ConfinedStatementV11.Claim");
    if (r.finding === "holds") {
        assert.equal(exit, 0);
        return { verdict: "safe under filters", scope: "filtered", states, reason: "search reported states" } as const;
    }
    assert.equal(exit, 1);
    const loop = fields(fields(r.finding, "loop").loop, "place path back base_safety");
    assert.deepEqual(keys, [loop.place]);
    assert.equal(loop.base_safety, "unproved_by_refutation");
    const length = witness(loop.path, limits);
    assert(length <= limits.steps, "missing return step");
    return { verdict: "violation", scope: "filtered", states: length,
        reason: "loop back " + nat(loop.back, length - 1) + " base_safety=" + loop.base_safety } as const;
}

function publication(text: string) {
    // Witness tags may span 259 bits. Keep their exact decimal text.
    // Envelope and count fields must still be small JSON numbers.
    const raw: unknown = JSON.parse(text.replace(/"(?:[^"\\]|\\.)*"|-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?/g,
        token => /^-?\d{16,}$/.test(token) ? JSON.stringify(token) : token));
    // The caller serializes exactly one compact JSON object. Avoid a
    // roundtrip for wide witness integers. Reject duplicate object members.
    const stack: Set<string>[] = [];
    for (const [token, key] of text.matchAll(/("(?:[^"\\]|\\.)*")\s*:|"(?:[^"\\]|\\.)*"|[{}]/g)) {
        if (token === "{") stack.push(new Set());
        else if (token === "}") stack.pop();
        else if (key) {
            const names = stack.at(-1);
            const name = str(JSON.parse(key));
            assert(names && !names.has(name), "duplicate reply member");
            names.add(name);
        }
    }
    return raw;
}

// Rust has matched the occurrence to the source and replayed the witness.
// Preserve its exact bytes, including wide state values and the loop return.
function occurrence(raw: unknown, wire: string, id: string, r: Request, bytes: number,
    limits: Limits, checker: string) {
    const f = fields(raw, "schema_version request_id statement model scope finding base_safety other_requirements key position index method kind trace back");
    const version = nat(f.schema_version);
    assert(version === 6 || version === 8);
    assert(/^[a-f0-9]{64}$/.test(id));
    assert.equal(f.request_id, id);
    assert.equal(f.model, r.model);
    assert.equal(f.scope, "one_occurrence");
    assert.equal(f.finding, "violation");
    assert.equal(f.base_safety, "unproved_by_refutation");
    assert.equal(f.other_requirements, "undecided");
    assert(nat(bytes, limits.bytes) > 0);
    nat(f.position, bytes - 1);
    nat(f.index, 31); // compiled_native/joint.rs limits each listing to 32 entries.
    assert(str(f.method).trim().length > 0);

    const step = f.kind === "step", loop = f.kind === "loop";
    assert(step || (version === 6 ? loop : f.kind === "start" || f.kind === "path"));
    assert.equal(f.key, step ? "step_properties" : "properties");
    assert.equal(f.statement, (step ? "Step" : loop ? "Behavior" : "Branch") + "StatementV11.Claim");
    const length = witness(f.trace, limits);
    assert(length <= (version === 6 ? 10000 : 4096));
    if (step) assert(length >= 2);
    if (f.kind === "start") assert.equal(length, 1);
    if (loop) {
        assert(length <= limits.steps, "missing return step");
        nat(f.back, length - 1);
    } else assert.equal(f.back, null);

    const basis = step ? "edge_trace" : loop ? "lasso" : "branch_closed";
    const checksum = sha(JSON.stringify([r.entry, r.model, checker, bytes, id, wire]));
    const reason = JSON.stringify({basis, id, wire, checksum});
    return {version, verdict: "violation", scope: "one_occurrence", states: null, reason} satisfies Omit<Observation, "exit" | "ms">;
}

// Recheck the saved publication against the journal binding. A checksum
// detects changed evidence, but cannot authenticate a replacement recording.
export function recordedOccurrence(reason: string, r: Request, bytes: number, limits: Limits, checker: string) {
    const record = fields(JSON.parse(reason), "basis id wire checksum");
    const wire = str(record.wire);
    const result = occurrence(publication(wire), wire, str(record.id), r, bytes, limits, checker);
    assert.equal(result.reason, reason, "changed occurrence evidence");
    return result.version;
}

class UnsupportedSweepSchema extends Error {}

function decode(p: Program, r: Request, stdout: Buffer, stderr: string, exit: number | null) {
    const text = new TextDecoder("utf8", { fatal: true }).decode(stdout);
    const raw = publication(text);
    // A direct probability publication has no sweep interpretation or request diagnostic.
    // Stop before writing a result, even when every question passed.
    if (!Array.isArray(raw) && object(raw).schema_version === 11)
        throw new UnsupportedSweepSchema("unsupported sweep schema 11 for " + r.entry + " " + r.model);
    // Rust prints the bound request before it supervises NativeMain.
    const request = stderr.match(/^request_id=([a-f0-9]{64}) model=(\S+) files=\d+ bytes=\d+ timeout_ms=(\d+)$/m);
    assert(request && request[2] === r.model && Number(request[3]) === p.limits.ms, "request diagnostics");
    assert(stderr.includes("sha256=" + p.digest + "\n"), "checker digest");
    if (Array.isArray(raw)) return { version: 5, ...composition(raw, request[1], r.model, p.limits, exit) };
    const reply = object(raw);
    if ("held" in reply || "failed" in reply) return { version: 3, ...family(raw, request[1], r.model, p.limits, exit) };
    if (reply.schema_version === 10) return { version: 10, ...confined(raw, request[1], r.model, p.limits, exit) };
    if ("search_reported_states" in reply || "refuted" in reply)
        return joint(raw, request[1], r.model, p.limits, exit);
    if (reply.scope === "one_occurrence") {
        assert.equal(exit, 1, "single finding exit");
        const lines = stderr.trimEnd().split("\n");
        for (const field of ["checker ", "request_id=", "exit=", "validation_us="])
            assert.equal(lines.filter(line => line.startsWith(field)).length, 1, "missing or duplicate " + field);
        assert(lines.includes("exit=1"));
        const size = request[0].match(/ files=[1-9]\d* bytes=([1-9]\d*) /);
        assert(size);
        return occurrence(raw, text, request[1], r, Number(size[1]), p.limits, p.digest);
    }
    if ("answer" in reply) return { version: 4, ...steps(raw, request[1], r.model, p.limits, exit) };
    const envelope = fields(raw, "schema_version request_id statement model outcome");
    const version = nat(envelope.schema_version, 5);
    assert(version >= 1, "unknown schema version");
    assert.equal(envelope.statement, envelope.schema_version === 4 ? "StepStatementV11.Claim" : "SourceStatementV11.Claim");
    assert.equal(envelope.model, r.model, "model mismatch");
    assert.equal(envelope.request_id, request[1], "request mismatch");
    const outcome = object(envelope.outcome);
    const [tag] = Object.keys(outcome);
    assert.equal(Object.keys(outcome).length, 1);
    if (tag === "refused") {
        assert.equal(exit, 15, "refusal exit");
        const result = fields(outcome[tag], "kind reason");
        assert(["invalid", "unsupported", "exhausted"].includes(str(result.kind)));
        assert(str(result.reason).length > 0);
        const reason = result.kind + ": " + result.reason;
        if (result.kind === "invalid") return { verdict: "garbage", reason, states: null } as const;
        return { version, verdict: "refusal", reason, states: null } as const;
    }
    assert(envelope.schema_version === 1 || envelope.schema_version === 2, "wrong publication format");
    const safe = tag === "accepted_safe";
    assert(safe || tag === "accepted_violation", "unknown outcome");
    assert.equal(exit, safe ? 0 : 1, "verdict exit");
    const result = fields(outcome[tag], safe ? "scope duties states" : "scope duties failure slot trace");
    const filtered = envelope.schema_version === 2;
    if (filtered) {
        filters(result.scope);
    } else assert.equal(result.scope, "full");
    // The connected supervisor validates duties against its IR and replays violations.
    const duties = array(result.duties);
    assert.equal(duties[0], "step");
    if (safe) {
        const states = result.states;
        assert(typeof states === "number" && Number.isSafeInteger(states) && states > 0 && states <= p.limits.states);
        return filtered ? { version, verdict: "safe under filters", scope: "filtered", reason: "", states } as const
            : { version, verdict: "safe", scope: "full", reason: "", states } as const;
    }
    const trace = array(result.trace);
    assert(trace.length > 0 && trace.length <= p.limits.states && trace.length - 1 <= p.limits.steps);
    for (const node of trace) {
        const state = fields(node, "k a");
        assert.equal(state.k, 0);
        array(state.a);
    }
    const failure = str(result.failure);
    const slot = result.slot;
    if (failure === "false" || failure === "fault") {
        assert(typeof slot === "number" && Number.isSafeInteger(slot) && slot >= 0 && slot < duties.length - 1);
    } else assert((failure === "deadlock" || failure === "step") && slot === null && duties.includes(failure));
    return { version, verdict: "violation", scope: filtered ? "filtered" : "full", reason: failure + (slot === null ? "" : " slot " + slot), states: trace.length } as const;
}

// Never reinterpret a broken run, wire error or refuted answer as a language limitation.
const systemError = /os error|permission denied|operation not permitted|no space left|out of memory|read-only file system|no such file|disk full|exec format|panicked at|digest mismatch|tree mismatch|checker setup|model selection drift|outside the exported graph|missing or duplicate graph path|unresolved extra file/i;
const validatorError = /^(?:safe reply contradicts|duty mismatch|foreign |wrong |invalid |enabled step|unconfirmed trace endpoint|unsupported trace projection|cannot |unrecorded trace step|unknown failing invariant|cover smaller|negative natural|noncanonical rational|unknown trace constructor)/;
const protocolError = /^(?:checker killed|truncated reply|trailing reply|second reply|reply |stderr |missing (?:write|reply|refusal)|program changed|graph changed|file count changed|snapshot file changed|request id changed|stdin|stdout|stderr)/;

// An unavailable validator cannot confirm a verdict. A replay that
// disproves a claim or a result bound to different duties is a contradiction.
const refuted = /^(?:safe reply contradicts|cover smaller than|invalid cover size|no admitted start|foreign trace |wrong (?:failure|trace|rational)|enabled step at claimed deadlock|unconfirmed |unrecorded trace step|unsupported filtered deadlock replay|duty mismatch|route mismatch|invalid trace length|invalid state constructor|invalid trace value \((?!UnsupportedType|TooLarge|TooDeep)|negative natural|noncanonical rational|unknown trace constructor|unknown failing invariant)/;
function opposite(exit: number | null, r: Request) {
    return (exit === 0 && r.expected === "violation") || (exit === 1 && r.expected === "safe");
}

export function diagnosticVerdict(message: string, exit: number | null, r: Request, metrics: string[]): Observation["verdict"] {
    if (/^(?:transport refused: |specification error: ).*(?:digest mismatch|tree mismatch|snapshot changed|program changed|graph changed|file count changed|snapshot file changed|request id changed)/i.test(message))
        return "changed input";
    const child = metrics.find(line => line.startsWith("exit="));
    if (child && opposite(Number(child.slice(5)), r)) return "wrong answer";
    if (message.startsWith("transport refused: ") && refuted.test(message.slice("transport refused: ".length)))
        return "wrong answer";
    if (/^transport refused: (?:unknown failed rule|cover limits|step request|family delivery: (?:Identity|Version|Scope)|(?:unsupported or invalid composition reply: )?composition (?:request drift|path length))$/.test(message))
        return "wrong answer";
    if (/^transport refused: (?:initial contradiction|step listing|wrong scope|projected safety|rule did not fail|foreign (?:start|edge)|unrecorded step|failure endpoint|family delivery: (?:Statement|Labels|Duties|Place|Description|WrongSlot|Witness|Replay\((?:MissingStep|LateStart|WrongReturnIndex|OpenLoop|Property))|unsupported or invalid composition reply: (?:unconfirmed invariant|failure endpoint|implicit step|predicate slot))/.test(message))
        return "wrong answer";
    if (!message || systemError.test(message)) return "crash";
    if (exit === 150 && message.startsWith("specification error: ")) {
        if (child) return "crash";
        const why = message.slice("specification error: ".length);
        if (why === "unknown model") return "missing";
        if (why === "source exceeds request limit") return "refusal";
        return r.expected === "error" ? "error as expected" : "source error";
    }
    if (exit === 15 && message.startsWith("transport refused: ")) {
        const why = message.slice("transport refused: ".length);
        if (!child && /^unsupported route: (?:multiple properties|mixed duties|reserved probability|branching|past|time|step properties|unsupported settings) \(.+\)$/.test(why)) return "refusal";
        if (!child && /^unsupported route: (?:composition source binding|joint source binding|filtered properties|step properties): .+$/.test(why)) return "refusal";
        if (child === "exit=15" && /^(?:joint|filtered) refusal (?:Unsupported|Exhausted): .+$/.test(why)) return "refusal";
        if (child && /^(?:filtered (?:identity|scope|properties|labels|fairness|duties|cover|statement|loop slot)|recurrence slot|wrong filtered exit)$/.test(why)) return "wrong answer";
        if ((child === "exit=0" || child === "exit=1") &&
            /^joint (?:identity|cover|properties|steps|maps|fairness|clause|undecided duties|scope or outcome)$/.test(why))
            return "wrong answer";
        if (/^(?:joint timeout|filtered timeout|step timeout|composition timeout|unsupported or invalid composition reply: timeout)$/.test(why)) return "timeout";
        if (child && why === "unsupported or invalid composition reply: source binding") return "refusal";
        if (child === "exit=1" && /^(?:family delivery: Replay\((?:Limit|State|Engine)\)|(?:unsupported or invalid composition reply: )?invalid trace value \((?:UnsupportedType|TooDeep|TooLarge|InvalidRational)\))$/.test(why))
            return "not replayable";
        if (why === "timeout" && !child) return "timeout";
        if (why === "request too large" && !child) return "refusal";
        // Only a claimed violation can reach the trace decoder. Even an
        // unavailable decoder cannot excuse a contradiction with ordinary Spock.
        if (why === "unsupported or ill-typed trace field" || why === "step fault replay unavailable" ||
            why === "predicate fault replay unavailable") {
            if (child !== "exit=1") return "crash";
            if (r.expected === "safe") return "wrong answer";
            return why === "unsupported or ill-typed trace field" ? "refusal" : "not replayable";
        }
        if (validatorError.test(why) || protocolError.test(why)) return "crash";
    }
    // Any other failure after a child result or validation is a broken delivery.
    if (child || metrics.some(line => line.startsWith("validation_us=")) || exit === 0 || exit === 1 || exit === 2)
        return "crash";
    return "unclassified";
}

// Only the caller's own metrics and bindings may accompany an answer.
const metric = /^(?:source_us=\d+|copy_us=\d+ hash_us=\d+|checker bytes=\d+ sha256=[a-f0-9]{64}|frame_us=\d+|request_id=[a-f0-9]{64} model=\S+ files=\d+ bytes=\d+ timeout_ms=\d+|exit=\d+|start_unix_us=\d+ spawn_us=\d+ elapsed_us=\d+|validation_us=\d+)$/;

export async function observe(p: Program, r: Request): Promise<Observation> {
    const missing: Observation = { verdict: "missing", reason: r.entry || r.basis, states: null, ms: 0, exit: null };
    if (!r.entry) return missing;
    try { if (!statSync(r.entry, { throwIfNoEntry: false })) return missing; }
    catch (error) { return { ...missing, verdict: "crash", reason: String(error) }; }
    const start = performance.now();
    const { stdout, stderr, exit, problem } = await execute(p, r);
    const ms = Math.round(performance.now() - start);
    p.diagnostic?.(r, stderr);
    const size = stderr.match(/^request_id=\S+ model=\S+ files=\d+ bytes=(\d+) timeout_ms=\d+$/m);
    const bytes = size ? Number(size[1]) : undefined;
    const child = stderr.match(/^exit=(\d+)$/m);
    const childExit = child ? Number(child[1]) : null;
    function failure(verdict: Observation["verdict"], reason: string): Observation {
        if (verdict !== "changed input" && (opposite(childExit, r) || opposite(exit, r)))
            verdict = "wrong answer";
        if (verdict === "wrong answer") {
            const code = opposite(childExit, r) ? childExit : opposite(exit, r) ? exit : childExit ?? exit;
            if (code === 0 || code === 1) reason = "reported " + (code ? "violation" : "safe") + ", " + reason;
        }
        if (["crash", "garbage", "lost reply", "unclassified", "wrong answer", "timeout"].includes(verdict)) {
            // Preserve the evidence separately from the stable failure key.
            writeSync(1, "DIAGNOSTIC " + JSON.stringify({ entry: r.entry, model: r.model, verdict,
                exit, childExit, stderr, stdout: stdout.toString("base64") }) + "\n");
        }
        return { verdict, reason, exit, ms, states: null, bytes };
    }
    if (problem) return failure(problem === "wall timeout" ? "timeout" : "crash", problem);
    const lines = stderr.replace(/\n$/, "").split("\n");
    const first = lines.findIndex(line => !metric.test(line));
    if (first >= 0 && !(first === 0 && stderr === "")) {
        const diagnostic = lines.slice(first).join("\n");
        if (stdout.length) return failure("garbage", "unexpected caller stderr: " + diagnostic);
        return failure(diagnosticVerdict(diagnostic, exit, r, lines.slice(0, first)), diagnostic || "empty output");
    }
    if (lines.some(line => line.startsWith("exit=") && line !== "exit=" + exit))
        return failure("garbage", "reported child exit mismatch");
    if (exit !== 0 && exit !== 1 && exit !== 15) return failure("crash", "unexpected exit " + exit);
    if (stdout.length === 0) return failure("lost reply", "empty output");
    try {
        const result = decode(p, r, stdout, stderr, exit);
        if ((r.expected === "safe" && result.verdict === "violation") ||
            (r.expected === "violation" && (result.verdict === "safe" || result.verdict === "safe under filters"))) {
            console.log("OPPOSITE", JSON.stringify(r), "reply", stdout.toString("base64"));
        }
        if (result.verdict === "garbage") return failure(result.verdict, result.reason);
        return { ...result, exit, ms, bytes };
    }
    catch (error) {
        if (error instanceof UnsupportedSweepSchema) throw error;
        return failure("garbage", error instanceof SyntaxError ? "invalid JSON" : String(error));
    }
}
