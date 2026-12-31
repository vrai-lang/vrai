// Only the explicit full mode may expand, after equivalence and timing gates.
import assert from "node:assert/strict";
import { existsSync, statSync, readdirSync, writeFileSync, writeSync } from "node:fs";
import { join } from "node:path";
import { prebuilt, revision } from "./binding.ts";
import { inventory, read, sha, type Request, type Unit } from "./cases.ts";
import { batch, finish, measurementWidth, sweep } from "./journal.ts";

const units = inventory();
const all = units.flatMap(u => u.requests.map(r => ({ ...u, requests: [r] })));
assert.equal(all.length, 1204);
// Odd stride alternates the selected sides of consecutive language pairs.
const stride = 31;
const sample = all.filter((_, i) => (i + 1) % stride === 0);
assert.equal(sample.length, 38);
console.log("TRIAL every 31st, one-based, inventory", sha(JSON.stringify(all)));
console.log("SAMPLE sha256", sha(JSON.stringify(sample)));
sample.forEach((u, i) => console.log("PREDICT", stride * (i + 1), u.suite, u.id, u.requests[0].model, u.requests[0].expected));

const [scratch, native, mode] = process.argv.slice(2);
const full = mode === "full";
const source = read("ci/compiled_check/counter.spock");
const large = source.replaceAll("1024", "10001");
assert.notEqual(source, large);
const fixtures = [
    ["safe", "ci/language_coverage/sets.spock", "empty_set_ok", "safe"],
    ["violation", "ci/language_coverage/sets.spock", "empty_set_bad", "violation"],
    ["constraint", "ci/language_coverage/pilot.spock", "boundary", "safe under filters"],
    ["filtered violation", "ci/language_pairs/last/cuts.spock", "step_cut_bad", "violation"],
    ["temporal", "ci/language_coverage/visits.spock", "visits_ok", "unsupported"],
    ["large", join(scratch, "large.spock"), "counter_ok", "exhausted"],
    ["missing", join(scratch, "missing.spock"), "absent", "missing"],
] as const;
const controls = fixtures.map(([id, entry, model, want]): Unit => {
    console.log("CONTROL", id, model, want);
    return { suite: "corpus", id, requests: [{ entry, model, basis: "control/" + want,
        expected: want === "safe under filters" ? "safe" : want === "safe" || want === "violation" ? want : "unknown" }] };
});
if (!native) process.exit(0);

const commit = revision();
const program = prebuilt(join(scratch, "bound"), native, commit);
assert.deepEqual(program.limits, { states: 10000, steps: 10000, bytes: 67108864, ms: 30000 });
if (full) assert.equal(program.digest, process.env.NATIVE_SHA256, "checker changed during build");
// Capture the staged source files (including imports) and the two executables.
// A change during measurement invalidates every shard.
const files = [program.checker, program.caller,
    ...readdirSync(".", { recursive: true }).filter(path => path.endsWith(".spock"))];
const identities = files.map(file => statSync(file, { bigint: true }));
function verify() {
    for (const [i, path] of files.entries()) {
        const now = statSync(path, { bigint: true });
        assert(now.ino === identities[i].ino && now.ctimeNs === identities[i].ctimeNs, "changed input " + path);
    }
}
let phase = "controls";
const timings: [Request, string, string][] = [];
function timeFile(request: Request) {
    const path = join(scratch, "time-" + timings.length);
    timings.push([request, path, phase]);
    return path;
}
const rss = existsSync("/usr/bin/time");
if (!rss) console.log("RSS unavailable, using wall times only");
let callsStarted = 0;
const measured = { ...program, verify, timeFile: rss ? timeFile : undefined, diagnostic(request: Request, stderr: string) {
    callsStarted++;
    if (full && callsStarted === 1) console.log("PROFILE optimized", request.model, stderr);
} };
writeFileSync(join(scratch, "large.spock"), large, { flag: "wx" });
const pilot = join(scratch, "controls"), swapped = join(scratch, "swapped"), out = join(scratch, "sample");
const parallel = join(scratch, "parallel");
const destination = join(scratch, "full");
const rows = (path: string) => read(path).trimEnd().split("\n").slice(2).map(line => line.split("\t"));
// The serial and parallel probes differ only in elapsed time and checksum.
function observations(dir: string, count: number) {
    return Array.from({ length: count }, (_, index) => rows(join(dir, "shard-" + index + ".tsv")))
        .flat().map(row => [...row.slice(0, 12), ...row.slice(13, -1)]);
}
try {
    await sweep(pilot, controls, measured, commit, 1, 0);
    const results = rows(join(pilot, "shard-0.tsv"));
    assert.equal(results.length, fixtures.length);
    for (const [i, [, , , want]] of fixtures.entries()) {
        const row = results[i];
        if (want === "unsupported" || want === "exhausted") {
            assert.equal(row[7], "refusal");
            if (want === "unsupported") {
                assert.match(JSON.parse(row[9]), /^transport refused: unsupported route: reserved time /);
            } else assert.equal(JSON.parse(row[9]), "exhausted: states");
        } else assert.equal(row[7], want);
        if (want !== "missing") assert.equal(row[10], want === "violation" ? "1" :
            want === "unsupported" || want === "exhausted" ? "15" : "0");
        if (fixtures[i][0].startsWith("filtered") || want === "safe under filters") assert.equal(row[14], "filtered");
    }
    console.log("PASS real controls", results.length);
    // In a separate journal only, lie about the known safe case.
    const first = controls[0];
    const wrong: Unit = { ...first, requests: [{ ...first.requests[0], expected: "violation" }] };
    phase = "swapped";
    const trip = () => sweep(swapped, [wrong, controls[1]], measured, commit, 1, 0);
    const before = callsStarted;
    await assert.rejects(trip, /CONTRADICTION .* got safe/);
    await assert.rejects(trip, /CONTRADICTION .* got safe/);
    assert.equal(callsStarted, before + 1);
    assert.equal(rows(join(swapped, "shard-0.tsv")).length, 1);
    assert.match(read(join(swapped, "STOP")), /got safe/);
    console.log("PASS deliberate swap stopped before second call and stayed stopped");

    phase = "sample";
    console.log("SERIAL sample", new Date().toISOString());
    const serial = await batch(out, sample, measured, commit, 4, 1);
    const baseline = observations(out, 4);
    assert.equal(baseline.length, 38);
    const beforeResume = callsStarted;
    await batch(out, sample, measured, commit, 4, 1);
    assert.equal(callsStarted, beforeResume, "resume repeated a request");
    phase = "parallel";
    console.log("PARALLEL sample", new Date().toISOString());
    const concurrent = await batch(parallel, sample, measured, commit, 4, 4);
    const width = measurementWidth(baseline, observations(parallel, 4));
    console.log(width === 4 ? "PASS 38 identical serial and parallel observations" :
        "HOLD parallel, keeping serial execution", sha(JSON.stringify(baseline)));
    const probes = [...serial, ...concurrent];
    console.log("TRIAL complete", JSON.stringify({ serial, parallel: concurrent }));
    if (full) {
        const mean = (suite: string) => {
            const group = [0, 1, 2, 3].flatMap(i => rows(join(out, "shard-" + i + ".tsv"))).filter(r => r[0] === suite);
            return group.reduce((ms, row) => ms + Number(row[12]), 0) / group.length;
        };
        const projected = 910 * mean("language") + 294 * mean("corpus");
        console.log("PROJECTED serial_ms", projected);
        assert(projected > 0 && projected < 3600000, "hold full sweep: projected duration");
        phase = "full";
        console.log("FULL", width === 4 ? "parallel 4" : "serial 1", new Date().toISOString());
        const report = await batch(destination, units, measured, commit, 16, width);
        assert.deepEqual(report.map(r => r.finished), [910, 294]);
        verify();
        assert.equal(revision(), commit);
        console.log("FULL complete", new Date().toISOString(), JSON.stringify(report));
        process.exitCode = finish([...probes, ...report]);
    } else process.exitCode = finish(probes);
} finally {
    // Preserve exact files in the portable log even when a contradiction throws.
    for (const dir of [pilot, swapped, out, parallel, destination]) {
        if (!existsSync(dir)) continue;
        for (const file of readdirSync(dir)) {
            const body = read(join(dir, file));
            writeSync(1, ["ARTIFACT", dir.slice(scratch.length + 1), file, sha(body), Buffer.from(body).toString("base64")].join(" ") + "\n");
        }
    }
    for (const [request, path, label] of timings) {
        const raw = existsSync(path) ? read(path) : "";
        const kb = process.platform === "darwin" ?
            Number(raw.match(/(\d+)\s+maximum resident set size/)?.[1]) / 1024 :
            Number(raw.match(/Maximum resident set size \(kbytes\):\s+(\d+)/)?.[1]);
        writeSync(1, "RSS_KiB " + JSON.stringify([label, request.entry, request.model, kb]) + "\n");
    }
}
