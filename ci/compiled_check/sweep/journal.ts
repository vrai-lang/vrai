import assert from "node:assert/strict";
import { appendFileSync, closeSync, existsSync, fsyncSync, mkdirSync, openSync, readFileSync, readdirSync,
    statSync, unlinkSync, writeFileSync, writeSync } from "node:fs";
import { join } from "node:path";
import { hostname } from "node:os";
import { callbackCount, measurementOrder, sha, read, str, type Unit, type Request } from "./cases.ts";
import type { Revision } from "./binding.ts";
import { category, fairCategory, observe, occurrenceCategory, recordedOccurrence, type Program, type Observation } from "./observe.ts";

type Task = { unit: Unit, request: Request, key: string };
type Result = { task: Task, version: string, reason: string, verdict: string, group: string, conflict: boolean, scope: string, skipped: boolean, errorKey?: string };
const columns = "suite id side entry model expected basis verdict category reason_json exit states ms comparison scope request_bytes reply_version checksum".split(" ").join("\t");
export function tasks(units: Unit[], index: number, count: number) {
    return units.flatMap((unit, i) => i % count === index ? unit.requests.map((request, j) => ({
        unit, request, key: [unit.suite, unit.id, j + 1, request.entry, request.model,
            request.expected, request.basis].join("\t"),
    })) : []);
}

function comparison(task: Task, verdict: string, scope?: string, group?: string) {
    if (verdict === "wrong answer") return "CONTRADICTION";
    // One failure refutes safety, but says nothing about the other duties.
    if (scope === "one_occurrence" || group === fairCategory)
        return task.request.expected === "safe" ? "CONTRADICTION" : "-";
    if (verdict === "safe under filters") verdict = "safe";
    const expected = task.request.expected;
    if (!["safe", "violation"].includes(verdict) || !["safe", "violation"].includes(expected)) return "-";
    return verdict === expected ? "match" : "CONTRADICTION";
}

function encode(task: Task, r: Observation) {
    const reason = r.scope === "one_occurrence" ? r.reason : JSON.stringify(r.reason);
    const group = category(r);
    const row = [task.key, r.verdict, group, reason, r.exit ?? "-", r.states ?? "-", r.ms,
        comparison(task, r.verdict, r.scope, group), r.scope ?? "-", r.bytes ?? "-", r.version ?? "-"].join("\t");
    return row + "\t" + sha(row);
}

// Keep diagnostics intact in the journal and log. Request paths, identifiers,
// parser offsets and assertion diffs must not split a run of the same error.
export function errorFingerprint(verdict: string, message: string, exit: string) {
    const os = message.match(/\bos error \d+\b/i)?.[0];
    const cause = os ?? message.split("\n")[0]
        .replace(/[^\s'"]*\/[^\s'"]*/g, "<path>")
        .replace(/\b[0-9a-f]{64}\b/g, "<id>")
        .replace(/\b(?:column|position|line) \d+/g, "<offset>");
    return sha(JSON.stringify([verdict, cause, exit]));
}

function decode(task: Task, line: string, binding: Binding): Result {
    assert(!/[\r\n]/.test(line), "embedded newline in journal row");
    const cols = line.split("\t");
    assert.equal(cols.length, 18, "torn row");
    const checksum = cols.pop();
    assert.equal(sha(cols.join("\t")), checksum, "row checksum");
    assert.equal(cols.slice(0, 7).join("\t"), task.key, "unexpected task");
    const [verdict, group, , , , , match] = cols.slice(7);
    const scope = cols[14];
    assert.equal(match, comparison(task, verdict, scope, group));
    const tool = ["crash", "lost reply", "garbage", "timeout", "unclassified"].includes(verdict);
    // Only single findings carry structured evidence instead of a diagnostic string.
    const reason = scope === "one_occurrence" ? cols[9] : str(JSON.parse(cols[9]));
    const errorKey = tool ? errorFingerprint(verdict, reason, cols[10]) : undefined;
    const skipped = ["missing", "source error", "error as expected"].includes(verdict) ||
        (verdict === "refusal" && /^(?:specification error:|transport refused: (?:unsupported route:|request too large))/.test(reason));
    const version = cols[16];
    assert(/^(?:-|[1-9]|10)$/.test(version), "invalid reply version");
    if (verdict === "conditional recurrence") assert(version === "10" && scope === "filtered");
    if (scope === "one_occurrence" || group === occurrenceCategory ||
        (verdict === "violation" && (version === "6" || version === "8"))) {
        assert.equal(scope, "one_occurrence");
        assert.equal(verdict, "violation");
        assert.equal(group, occurrenceCategory);
        assert.equal(cols[10], "1");
        assert.equal(cols[11], "-", "a witness carries no search count");
        assert(/^[1-9]\d*$/.test(cols[15]));
        const v = recordedOccurrence(reason, task.request, Number(cols[15]), binding.limits, binding.checker);
        assert.equal(version, String(v));
    } else if (group === fairCategory || (version === "9" && verdict === "violation")) {
        assert.equal(group, fairCategory);
        assert.equal(version, "9");
        assert.equal(verdict, "violation");
        assert.equal(cols[10], "1");
        assert(scope === "full" || scope === "projected");
        assert.match(reason, /^fairness_false clause \d+ back \d+ base_safety=unproved_by_refutation /);
    } else if (["safe", "safe under filters", "violation"].includes(verdict)) {
        assert(version !== "-", "missing reply version");
        if (version === "2" || version === "10") assert(scope === "filtered" && verdict !== "safe");
        else if (scope === "projected") assert(version === "4" && verdict === "violation");
        else assert.equal(scope, "full");
    }
    return { task, version, reason, verdict, group, scope, skipped, errorKey, conflict: match === "CONTRADICTION" };
}

function metadata(units: Unit[], program: Program, rev: Revision, count: number) {
    assert(/^[a-f0-9]{40}$/.test(rev.commit) && /^[a-f0-9]{40}$/.test(rev.tree), "missing revision binding");
    // Earlier journals can already contain a valid single finding recorded as garbage.
    return { version: 7, commit: rev.commit, tree: rev.tree, caller: sha(readFileSync(program.caller)), checker: program.digest,
        limits: program.limits, inventory: sha(JSON.stringify(units)), count };
}
type Binding = ReturnType<typeof metadata>;

function journal(out: string, binding: Binding, units: Unit[], index: number) {
    const path = join(out, "shard-" + index + ".tsv");
    const header = "# " + JSON.stringify({ ...binding, index }) + "\n" + columns + "\n";
    const assigned = tasks(units, index, binding.count);
    const done: Result[] = [];
    if (existsSync(path)) {
        const contents = read(path);
        assert(contents.startsWith(header), "resume binding mismatch");
        assert(contents.endsWith("\n"), "incomplete last write, inspect before resuming");
        const rows = contents.slice(header.length).split("\n").slice(0, -1);
        assert(rows.length <= assigned.length, "extra results");
        rows.forEach((line, i) => done.push(decode(assigned[i], line, binding)));
    }
    return { path, header, assigned, done };
}

function outcome(r: Result) {
    if (r.conflict) return "difference";
    if (r.verdict === "refusal")
        return /^(?:exhausted:|transport refused: filtered refusal Exhausted:|transport refused: request too large|specification error: source exceeds request limit)/.test(r.reason)
            ? "limit" : "unsupported";
    if (r.verdict === "conditional recurrence") return r.verdict;
    if (r.scope === "one_occurrence") return occurrenceCategory;
    if (r.group === fairCategory) return r.scope + " " + fairCategory;
    if (r.scope === "filtered") return r.verdict === "violation" ? "filtered violation" : "filtered safe";
    if (r.scope === "projected") return "projected violation";
    return r.scope === "full" ? "full " + r.verdict : r.verdict;
}

function totals(units: Unit[], rows: Result[]) {
    const result = [];
    for (const suite of new Set(units.map(u => u.suite))) {
        const subset = units.filter(u => u.suite === suite);
        const items = rows.filter(r => r.task.unit.suite === suite);
        const matches = items.filter(i => i.scope !== "one_occurrence" && i.group !== fairCategory &&
            (i.verdict === "safe" || i.verdict === "safe under filters" || i.verdict === "violation"));
        const complete = subset.map(u => matches.filter(r => r.task.unit === u))
            .filter((answers, i) => answers.length > 0 && answers.length === subset[i].requests.length);
        const full = complete.filter(xs => xs.every(r => r.scope === "full"));
        const projected = complete.filter(xs => xs.some(r => r.scope === "projected"));
        const filtered = complete.filter(xs => xs.some(r => r.scope === "filtered") && xs.every(r => r.scope !== "projected"));
        const matched = (answers: Result[]) => answers.every(r => comparison(r.task, r.verdict, r.scope, r.group) === "match");
        const groups = new Map<string, number>();
        const byVersion: Record<string, Record<string, number>> = {};
        for (const r of items) {
            const counts = byVersion[r.version === "-" ? "no reply" : "v" + r.version] ??= {};
            const label = outcome(r);
            counts[label] = (counts[label] ?? 0) + 1;
            let key: string = r.verdict;
            if (r.verdict === "refusal") key = "refusal/" + r.group;
            if (r.verdict === "violation" && r.scope === "filtered") key = "violation under filters";
            if (r.verdict === "violation" && r.scope === "projected") key = "projected violation";
            if (r.scope === "one_occurrence") key = occurrenceCategory;
            if (r.group === fairCategory) key = fairCategory;
            groups.set(key, (groups.get(key) ?? 0) + 1);
        }
        result.push({ suite, ids: subset.length, answered: full.length, allExpectedMatched: full.filter(matched).length,
            answeredUnderFilters: filtered.length, allExpectedMatchedUnderFilters: filtered.filter(matched).length,
            answeredProjected: projected.length, allExpectedMatchedProjected: projected.filter(matched).length,
            toolErrors: items.filter(r => r.errorKey).length,
            requests: subset.reduce((n, u) => n + u.requests.length, 0), finished: items.length,
            contradictions: items.filter(r => r.conflict).length,
            byVersion, outcomes: Object.fromEntries([...groups].sort((a, b) => b[1] - a[1])) });
    }
    return result;
}

// The coordinator commits completed rows without yielding between the TSV,
// the order record and the stop check. A different error resets the streak.
function checkBudget(out: string, result?: Result) {
    const path = join(out, "order");
    if (result) appendFileSync(path, (result.errorKey ?? (result.skipped ? "." : "-")) + "\n", { flush: true });
    if (!existsSync(path)) return;
    let prior = "", streak = 0;
    for (const key of read(path).trimEnd().split("\n")) {
        if (key === ".") continue; // no checker call, so no evidence of recovery
        assert(/^(?:-|[a-f0-9]{64})$/.test(key), "invalid completion log");
        streak = key === "-" ? 0 : key === prior ? streak + 1 : 1;
        prior = key;
        if (streak === 10) {
            const message = "TEN IDENTICAL TOOL ERRORS " + key;
            stop(out, message);
            throw new Error(message);
        }
    }
}

export function stop(out: string, message: string) {
    mkdirSync(out, { recursive: true });
    const marker = join(out, "STOP");
    if (!existsSync(marker)) appendFileSync(marker, message + "\n", { flush: true });
}

function checkStop(rows: Result[], out: string) {
    const hit = rows.find(r => r.conflict || r.verdict === "changed input");
    const marker = join(out, "STOP");
    if (hit) {
        const label = hit.conflict ? "CONTRADICTION" : "CHANGED INPUT";
        const {entry, model, expected} = hit.task.request;
        const message = label + " " + entry + " " + model + " ordinary " + expected + " got " + hit.verdict +
            " " + JSON.stringify({version: hit.version, scope: hit.scope, result: outcome(hit), reason: hit.reason});
        if (hit.conflict) writeSync(1, "DIFFERENCE " + message + "\n");
        stop(out, message);
        throw new Error(message);
    }
    if (existsSync(marker)) throw new Error("sweep stopped\n" + read(marker));
}

export function summary(out: string, units: Unit[], p: Program, rev: Revision, count: number) {
    const binding = metadata(units, p, rev, count);
    const all: Result[] = [];
    for (let index = 0; index < count; index++) {
        const { done } = journal(out, binding, units, index);
        checkStop(done, out);
        all.push(...done);
    }
    checkBudget(out);
    return totals(units, all);
}

// One writer per shard. A dead local writer leaves a resumable, flushed prefix.
function lock(path: string) {
    if (existsSync(path)) {
        const [host, pid] = read(path).split("\t");
        assert(host === hostname() && /^\d+$/.test(pid), "inspect foreign writer lock");
        try {
            process.kill(Number(pid), 0);
            throw new Error("active shard writer");
        } catch (e) {
            if (!(e instanceof Error && "code" in e && e.code === "ESRCH")) throw e;
            unlinkSync(path);
        }
    }
    writeFileSync(path, hostname() + "\t" + process.pid, { flag: "wx" });
}

export async function sweep(out: string, units: Unit[], p: Program, rev: Revision, count: number, index: number,
    prefixOnly = false) {
    assert(index >= 0 && index < count && count <= units.length, "shard bounds");
    mkdirSync(out, { recursive: true });
    const guard = join(out, "shard-" + index + ".lock");
    lock(guard);
    try {
        const binding = metadata(units, p, rev, count);
        for (const name of readdirSync(out)) {
            if (!/^shard-\d+\.tsv$/.test(name)) continue;
            const sibling = Number(name.slice(6, -4));
            assert(sibling < count && name === "shard-" + sibling + ".tsv", "unexpected shard");
            const expected = "# " + JSON.stringify({ ...binding, index: sibling }) + "\n";
            assert(read(join(out, name)).startsWith(expected), "resume binding mismatch");
        }
        const { path, header, assigned, done } = journal(out, binding, units, index);
        checkStop(done, out);
        if (prefixOnly) done.slice(0, 2).forEach(checkCallback);
        checkBudget(out);
        if (!existsSync(path)) writeFileSync(path, header, { flag: "wx", flush: true });
        // A portable job can also retain the exact TSV via its stdout log.
        writeSync(1, read(path));
        const pinned = [p.caller, p.checker].map(path => ({ path, before: statSync(path, { bigint: true }) }));
        function verify() {
            for (const { path, before } of pinned) {
                const now = statSync(path, { bigint: true });
                assert(now.ino === before.ino && now.ctimeNs === before.ctimeNs, "program changed");
            }
            p.verify?.();
        }
        const fd = openSync(path, "a");
        try {
            for (const task of assigned.slice(done.length, prefixOnly ? 2 : undefined)) {
                checkStop([], out);
                verify();
                const line = encode(task, await observe(p, task.request));
                const result = decode(task, line, binding);
                appendFileSync(fd, line + "\n");
                fsyncSync(fd);
                writeSync(1, line + "\n");
                done.push(result);
                verify();
                checkStop([result], out);
                checkBudget(out, result);
                if (prefixOnly) checkCallback(result);
            }
        } finally { closeSync(fd); }
        return totals(units.filter((_, i) => i % count === index), done);
    } catch (error) {
        stop(out, "EXECUTION ERROR " + String(error));
        throw error;
    } finally { unlinkSync(guard); }
}

// Use the same journal, row checks and shard assignment for both phases.
// Only the coordinator may extend the initial prefixes, one pair at a time.
export const shardCount = 16;
function checkCallback(row: Result) {
    const request = row.task.request;
    assert(row.version === "5" && row.scope === "full" && comparison(row.task, row.verdict) === "match",
        "callback gate failed " + request.entry + " " + request.model + " " + row.verdict + " " + row.reason);
}

export function requireCallbacks(out: string, ordered: Unit[], p: Program, rev: Revision) {
    const binding = metadata(ordered, p, rev, shardCount);
    for (let i = 0; i < callbackCount; i++) {
        const {done} = journal(out, binding, ordered, i);
        checkStop(done, out);
        assert(done.length >= 2, "missing callback pair " + ordered[i].id);
        done.slice(0, 2).forEach(checkCallback);
    }
}

export async function runCallbacks(out: string, ordered: Unit[], p: Program, rev: Revision) {
    for (let i = 0; i < callbackCount; i++)
        await sweep(out, ordered, p, rev, shardCount, i, true);
    requireCallbacks(out, ordered, p, rev);
    console.log("PASS serial callback gate", 2 * callbackCount, "full v5 matches");
}

export async function measure(out: string, units: Unit[], p: Program, rev: Revision, width: number) {
    const ordered = measurementOrder(units);
    await runCallbacks(out, ordered, p, rev);
    console.log("FULL", width === 4 ? "parallel 4" : "serial 1", new Date().toISOString());
    return batch(out, ordered, p, rev, shardCount, width);
}

// One coordinator, one live Rust process per lane. Await already running
// requests on STOP so their completed rows survive before artifact export.
export async function batch(out: string, units: Unit[], p: Program, rev: Revision, count: number, width: number) {
    assert(Number.isInteger(width) && width >= 1 && width <= 4);
    let next = 0;
    async function lane() {
        while (next < count) {
            checkStop([], out);
            const shard = next++;
            console.log("SHARD", out, shard, new Date().toISOString());
            await sweep(out, units, p, rev, count, shard);
        }
    }
    const lanes = await Promise.allSettled(Array.from({ length: width }, lane));
    const failure = lanes.find(x => x.status === "rejected");
    if (failure) throw failure.reason;
    return summary(out, units, p, rev, count);
}

export function finish(report: { toolErrors: number }[]) {
    const errors = report.reduce((n, row) => n + row.toolErrors, 0);
    console.error("complete with " + errors + " tool errors");
    return errors ? 3 : 0;
}

// Parallelism is optional. The same request must be in each position.
// A timing-induced change of outcome disqualifies the four-lane setup.
export function measurementWidth(serial: string[][], parallel: string[][]) {
    assert.equal(serial.length, 38);
    assert.equal(parallel.length, serial.length);
    let width = 4;
    for (const [i, row] of serial.entries()) {
        const other = parallel[i];
        assert.deepEqual(row.slice(0, 7), other.slice(0, 7), "sample inputs differ");
        if (JSON.stringify(row) !== JSON.stringify(other)) {
            console.log("PARITY DIFFERENCE", JSON.stringify({ serial: row, parallel: other }));
            width = 1;
        }
    }
    return width;
}
