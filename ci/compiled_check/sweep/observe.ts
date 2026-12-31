import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { statSync, writeSync } from "node:fs";
import { performance } from "node:perf_hooks";
import { array, object, str, type Request } from "./cases.ts";

export type Limits = { states: number, steps: number, bytes: number, ms: number };
export type Program = { caller: string, checker: string, digest: string, limits: Limits, verify?: () => void, timeFile?: (r: Request) => string, diagnostic?: (r: Request, stderr: string) => void };
export type Observation = {
    verdict: "safe" | "safe under filters" | "lost reply" | "changed input" | "wrong answer" | "violation" | "refusal" | "missing" | "timeout" | "crash" | "garbage"
        | "error as expected" | "source error" | "not replayable" | "unclassified",
    scope?: "full" | "filtered", bytes?: number, reason: string, states: number | null, exit: number | null, ms: number,
};

export function category(r: Observation) {
    if (r.verdict !== "refusal") return r.verdict;
    const why = r.reason.toLowerCase();
    if (why.startsWith("transport refused: unsupported route: ")) {
        const route = why.slice("transport refused: unsupported route: ".length);
        return route.match(/^unsupported settings \(omitted\("([a-z_]+)"\)\)$/)?.[1]
            ?? route.split(" (")[0].replace(/[^a-z ]/g, "").trim();
    }
    // A single broad response cannot identify which unsupported feature was encountered.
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
function decode(p: Program, r: Request, stdout: Buffer, stderr: string, exit: number | null) {
    const text = new TextDecoder("utf8", { fatal: true }).decode(stdout);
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
    const envelope = fields(raw, "schema_version request_id statement model outcome");
    assert(envelope.schema_version === 1 || envelope.schema_version === 2, "unknown schema version");
    assert.equal(envelope.statement, "SourceStatementV11.Claim");
    assert.equal(envelope.model, r.model, "model mismatch");
    // Rust prints the bound request before it supervises NativeMain.
    const request = stderr.match(/^request_id=([a-f0-9]{64}) model=(\S+) files=\d+ bytes=\d+ timeout_ms=(\d+)$/m);
    assert(request && request[2] === r.model && Number(request[3]) === p.limits.ms, "request diagnostics");
    assert.equal(envelope.request_id, request[1], "request mismatch");
    assert(stderr.includes("sha256=" + p.digest + "\n"), "checker digest");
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
        return { verdict: "refusal", reason, states: null } as const;
    }
    const safe = tag === "accepted_safe";
    assert(safe || tag === "accepted_violation", "unknown outcome");
    assert.equal(exit, safe ? 0 : 1, "verdict exit");
    const result = fields(outcome[tag], safe ? "scope duties states" : "scope duties failure slot trace");
    const filtered = envelope.schema_version === 2;
    if (filtered) {
        const scope = fields(result.scope, "kind filters");
        assert.equal(scope.kind, "full_constrained");
        const labels = array(scope.filters);
        assert(labels.length > 0);
        for (const item of labels) {
            const label = fields(item, "key position method");
            assert(label.key === "constraints" || label.key === "step_constraints");
            assert(typeof label.position === "number" && Number.isSafeInteger(label.position) && label.position >= 0);
            assert(str(label.method).length > 0);
        }
    } else assert.equal(result.scope, "full");
    // The connected supervisor validates duties against its IR and replays violations.
    const duties = array(result.duties);
    assert.equal(duties[0], "step");
    if (safe) {
        const states = result.states;
        assert(typeof states === "number" && Number.isSafeInteger(states) && states > 0 && states <= p.limits.states);
        return filtered ? { verdict: "safe under filters", scope: "filtered", reason: "", states } as const
            : { verdict: "safe", scope: "full", reason: "", states } as const;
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
    return { verdict: "violation", scope: filtered ? "filtered" : "full", reason: failure + (slot === null ? "" : " slot " + slot), states: trace.length } as const;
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
        if (!child && /^unsupported route: (?:multiple properties|mixed duties|reserved (?:branching|probability|past|time|step properties)|unsupported settings) \(.+\)$/.test(why)) return "refusal";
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
        return failure("garbage", error instanceof SyntaxError ? "invalid JSON" : String(error));
    }
}
