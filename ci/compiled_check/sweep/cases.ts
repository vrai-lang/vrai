// Inputs and expectations are for observation only. The caller receives entry and model.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { existsSync, readFileSync, readdirSync } from "node:fs";

export const sha = (data: string | Buffer) => createHash("sha256").update(data).digest("hex");
export const read = (path: string) => readFileSync(path, "utf8");
const lines = (path: string) => read(path).trimEnd().split(/\r?\n/);
const coverage = "ci/language_coverage/";
const pairs = "ci/language_pairs/";
const frontend = "formal/experimental/f0/frontend/";

export function object(x: unknown): Record<string, unknown> {
    assert(typeof x === "object" && x !== null && !Array.isArray(x));
    return Object.fromEntries(Object.entries(x));
}
export function array(x: unknown): unknown[] {
    assert(Array.isArray(x));
    return x;
}
export function str(x: unknown) {
    assert(typeof x === "string");
    return x;
}
export type Expected = "safe" | "violation" | "error" | "unknown" | "symbolic";
export type Request = { entry: string, model: string, expected: Expected, basis: string };
export type Unit = { suite: "language" | "corpus", id: string, requests: Request[] };

function frozen() {
    const raw = read(coverage + "snapshot.json");
    assert.equal(sha(raw), object(JSON.parse(read(coverage + "snapshot.lock"))).sha256);
    const result = new Map<string, Request[]>();
    for (const [id, cases] of Object.entries(object(object(JSON.parse(raw)).cases))) {
        const requests = array(cases).map((x): Request => {
            const c = object(x);
            const [, verb, entry, flag, model] = array(c.command).map(str);
            assert(verb === "check" && flag === "--model");
            for (const [file, digest] of Object.entries(object(c.files))) {
                if (existsSync(file)) assert.equal(sha(readFileSync(file)), digest, "stale stock input " + file);
            }
            const report = object(array(c.stock)[1]);
            assert.deepEqual(report.unchecked, []);
            const kind = str(object(report.outcome).kind);
            assert(["ok", "invariant", "property", "step_property"].includes(kind));
            return { entry, model, expected: kind === "ok" ? "safe" : "violation", basis: "snapshot/" + kind };
        });
        assert.deepEqual(requests.map(r => r.expected), ["safe", "violation"]);
        result.set(id, requests);
    }
    return result;
}

// Diagnostic registrations fill gaps only. Read the documented ordinary errors,
// including both halves of lowerings the ordinary command rejects.
function diagnostics() {
    const result = new Map<string, Request[]>();
    const first = pairs + "first/";
    const table = read(first + "README.md").split("| ID | Source and first blocker |")[1];
    const refusals = new Set(table.trim().split("\n\n")[0].split("\n").flatMap(line => {
        const m = line.match(/^\| ([^ ]+) \| \[.*\]\(.*\.spock\)/);
        return m ? [m[1]] : [];
    }));
    assert.equal(refusals.size, 10, "first ordinary refusal table changed");
    const middle = pairs + "middle/";
    const atom = read(middle + "README.md").match(/## Source refusal\s+- .just probe (\S+?)\x60 runs/);
    assert(atom, "missing middle refusal record");
    refusals.add(atom[1]);
    const last = pairs + "last/";
    const view = read(last + "README.md").match(/^\| \[([^\]]+)\].*doesn't check views/m);
    assert(view, "missing view refusal record");
    refusals.add(view[1]);
    function register(id: string, entry: string, prefix: string, negative = "invariant") {
        assert(!result.has(id), "duplicate diagnostic " + id);
        const source = existsSync(entry) ? read(entry) : "";
        // A trait law is requested through the generated pair, not the assumption wrappers.
        const generated = /^\s*law\s+\w+\(/m.test(source) ? "_laws" : "";
        result.set(id, ["_ok", "_bad"].map((suffix, i): Request => {
            const model = prefix + suffix + generated;
            const error = refusals.has(id) || (i === 1 && negative === "empty_init");
            const expected = error ? "error" : negative === "unbound" ? "symbolic" : i ? "violation" : "safe";
            return { entry, model, expected, basis: entry.split("/")[2] + "/probe" };
        }));
    }
    for (const file of readdirSync(first).sort()) {
        if (!file.endsWith(".spock")) continue;
        const id = lines(first + file)[0].match(/^\/\/ (\S+)$/)?.[1];
        if (id) register(id, first + file, file.slice(0, -6));
    }
    for (const dir of [middle, last]) {
        for (const line of lines(dir + "pairs.tsv").slice(dir === last ? 1 : 0)) {
            const [id, file, prefix, negative] = line.split("\t");
            register(id, dir + file + ".spock", prefix, negative);
        }
    }
    return result;
}

function language(): Unit[] {
    const primary = frozen();
    const other = diagnostics();
    const units: Unit[] = [];
    for (const line of lines(coverage + "catalog.tsv")) {
        const [area, id] = line.split("\t");
        if (area === "Excluded") continue;
        const requests = primary.get(id) ?? other.get(id);
        units.push({ suite: "language", id, requests: requests ?? ["ok", "bad"].map(side =>
            ({ entry: "", model: side, expected: "unknown", basis: "missing registration" })) });
    }
    assert.equal(units.length, 455, "language inventory changed");
    return units;
}

function corpus(): Unit[] {
    // corpus.tsv stores the old checker status. Recover ordinary observations by
    // exact join, including failed excluded duties even when a projection succeeded.
    const records = new Map<string, { status: string, expected: Expected, basis: string }>();
    for (const line of lines(frontend + "ledger/claims.jsonl")) {
        const c = object(JSON.parse(line));
        const key = str(c.entry) + "#" + str(c.model);
        const r = object(c.result);
        const status = str(r.status);
        const note = str(c.ordinary);
        let expected: Expected = "unknown";
        if (note === "agrees, excluded setting fails" || status === "refuted") expected = "violation";
        else if (note.startsWith("agrees")) {
            if (status === "assumptions-checked" && r.failure != null) {
                expected = Object.hasOwn(object(r.failure), "false") ? "violation" : "error";
            } else expected = "safe";
        }
        assert(!records.has(key), "duplicate ordinary record " + key);
        records.set(key, { status, expected, basis: note });
    }
    const rows = lines(frontend + "cli/corpus.tsv");
    assert(rows[0].startsWith("entry\tmodel\tstatus\t"));
    const units = rows.slice(1).map((row): Unit => {
        const [entry, model, status] = row.split("\t");
        const id = entry + "#" + model;
        const prior = records.get(id);
        if (prior) assert.equal(prior.status, status, "ordinary record drift " + id);
        return { suite: "corpus", id, requests: [{ entry, model, expected: prior?.expected ?? "unknown",
            basis: prior?.basis ?? "no ordinary record" }] };
    });
    assert.equal(units.length, 294, "corpus inventory changed");
    return units;
}

export function inventory() {
    const units = [...language(), ...corpus()];
    assert.equal(new Set(units.map(u => u.suite + "/" + u.id)).size, units.length, "duplicate ID");
    for (const u of units) {
        assert.equal(new Set(u.requests.map(r => r.entry + "#" + r.model)).size, u.requests.length);
        for (const r of u.requests) {
            if (r.entry) assert(/^(ci|spock)\/[\w./-]+\.spock$/.test(r.entry) && !r.entry.includes(".."));
            assert(!/[\t\n\r]/.test(u.id + r.model + r.basis));
        }
    }
    return units;
}

// Scheduling only. Expectations still come from inventory(), and the caller
// receives exactly the same entry and model as for any other request.
const callbacks = [
    ["option.try-callback", "coverage/callbacks", "optional"],
    ["method.map.all", "coverage/maps", "every_entry"],
    ["method.map.any", "coverage/maps", "some_entry"],
    ["method.seq.all", "pairs/middle/seq_all", "all_small"],
    ["method.seq.any", "pairs/middle/seq_any", "any_small"],
    ["method.seq.map", "pairs/middle/seq_map", "increment_each"],
    ["method.set.all", "coverage/sets", "every_member"],
    ["method.set.any", "coverage/sets", "some_member"],
    ["method.set.map", "coverage/sets", "images"],
];
export const callbackCount = callbacks.length;

export function measurementOrder(units: Unit[]) {
    const first = callbacks.map(([id, path, prefix]) => {
        const pair = units.filter(u => u.suite === "language" && u.id === id);
        assert.equal(pair.length, 1, "callback pair " + id);
        const entry = "ci/language_" + path + ".spock";
        assert.deepEqual(pair[0].requests.map(r => [r.entry, r.model, r.expected]), [
            [entry, prefix + "_ok", "safe"], [entry, prefix + "_bad", "violation"],
        ], "callback inventory drift " + id);
        return pair[0];
    });
    const keys = first.flatMap(u => u.requests.map(r => r.entry + "#" + r.model));
    assert.equal(new Set(keys).size, 18, "duplicate callback request");
    return [...first, ...units.filter(u => !first.includes(u))];
}
