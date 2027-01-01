import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { appendFileSync, chmodSync, existsSync, mkdirSync, readdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { inventory, read, sha, type Expected, type Unit } from "./cases.ts";
import { callerDigest, callerInputs, callerPin, configure, revision } from "./binding.ts";
import { batch, finish, measurementWidth, summary, sweep } from "./journal.ts";
import { category, diagnosticVerdict, observe, type Program } from "./observe.ts";

function bindingControls() {
    const dir = mkdtempSync(join(tmpdir(), "unborn-"));
    const git = (...args: string[]) => execFileSync("git", args, { cwd: dir, encoding: "utf8" }).trim();
    try {
        git("init", "--quiet", "--template=", "--initial-branch=main");
        const path = join(dir, "source");
        writeFileSync(path, "original");
        writeFileSync(join(dir, ".gitignore"), "ignored\ntarget/\n.lake/\n__pycache__/\ntracked.dat\n");
        writeFileSync(join(dir, "tracked.dat"), "pinned");
        git("add", "--force", "tracked.dat");
        git("add", "--all");
        const tree = git("write-tree");
        const pins = { SWEEP_COMMIT: "a".repeat(40), SWEEP_TREE: tree };
        for (const name of ["spock/target/debug", "formal/.lake/build", "pkg/__pycache__"]) {
            mkdirSync(join(dir, name), { recursive: true });
            writeFileSync(join(dir, name, "stale"), "not a source");
        }
        const staged = join(mkdtempSync(join(tmpdir(), "staged-")), "clean");
        try {
            const start = Date.now();
            assert.deepEqual(revision(dir, pins, staged), {commit: pins.SWEEP_COMMIT, tree});
            const elapsed = Date.now() - start;
            assert(elapsed < 60000);
            assert.deepEqual(readdirSync(staged).sort(), [".gitignore", "source", "tracked.dat"]);
            assert.equal(read(join(staged, "tracked.dat")), "pinned");
            assert.deepEqual(revision(staged, pins), {commit: pins.SWEEP_COMMIT, tree});
            writeFileSync(join(staged, "tracked.dat"), "edited");
            assert.throws(() => revision(staged, pins), /synced tree mismatch/);
            console.log("PASS warm unborn checkout staged without build folders", elapsed, "ms");
            console.log("PASS staged copy rechecked, changed ignored input rejected");
        } finally { rmSync(dirname(staged), { recursive: true, force: true }); }
        const beside = join(dir, "spock", "extra");
        writeFileSync(beside, "outside target");
        assert.throws(() => revision(dir, pins), /synced tree mismatch .*spock\/extra/);
        rmSync(beside);
        for (let i = 0; i < 21; i++) writeFileSync(join(dir, "drift" + (100 + i)), "extra");
        assert.throws(() => revision(dir, pins), (e: unknown) => {
            assert(e instanceof Error);
            assert(e.message.includes("drift100") && e.message.includes("drift119") && !e.message.includes("drift120"));
            return true;
        });
        for (let i = 0; i < 21; i++) rmSync(join(dir, "drift" + (100 + i)));
        const wrong = "b".repeat(40);
        assert.deepEqual(revision(dir, pins), {commit: pins.SWEEP_COMMIT, tree});
        assert.throws(() => revision(dir, { SWEEP_TREE: tree }), /missing or malformed SWEEP_COMMIT/);
        assert.throws(() => revision(dir, { ...pins, SWEEP_COMMIT: "abc" }), /malformed SWEEP_COMMIT/);
        assert.throws(() => revision(dir, { SWEEP_COMMIT: pins.SWEEP_COMMIT }), /malformed SWEEP_TREE/);
        assert.throws(() => revision(dir, { ...pins, SWEEP_TREE: wrong }), /synced tree mismatch/);
        function mutations(error: RegExp) {
            for (const name of ["extra", "ignored"]) {
                const extra = join(dir, name);
                writeFileSync(extra, "extra");
                assert.throws(() => revision(dir, pins), error);
                rmSync(extra);
            }
            rmSync(path);
            assert.throws(() => revision(dir, pins), error);
            writeFileSync(path, "original", { mode: 0o755 });
            chmodSync(path, 0o755);
            assert.throws(() => revision(dir, pins), error);
            chmodSync(path, 0o644);
            assert.deepEqual(revision(dir, pins), {commit: pins.SWEEP_COMMIT, tree});
        }
        git("config", "core.filemode", "false");
        mutations(/synced tree mismatch/);
        writeFileSync(path, "changed");
        assert.throws(() => revision(dir, pins), /synced tree mismatch .*source/);
        assert.equal(git("write-tree"), tree, "sync check modified the original index");
        git("-c", "user.name=Josh Vera", "-c", "user.email=josh@joshvera.com",
            "-c", "commit.gpgsign=false", "commit", "-qm", "fixture");
        pins.SWEEP_COMMIT = git("rev-parse", "HEAD");
        assert.throws(() => revision(dir, pins), /dirty checkout/);
        writeFileSync(path, "original");
        assert.deepEqual(revision(dir, pins), {commit: pins.SWEEP_COMMIT, tree});
        assert.throws(() => revision(dir, { ...pins, SWEEP_COMMIT: wrong }), /commit mismatch/);
        assert.throws(() => revision(dir, { ...pins, SWEEP_TREE: wrong }), /checkout tree mismatch/);
        mutations(/dirty checkout/);
        console.log("PASS additional, ignored, deleted and executable files in both modes");
        console.log("PASS unborn export, private index, missing and malformed pins, wrong tree, changed file, dirty checkout and wrong HEAD");
    } finally { rmSync(dir, { recursive: true, force: true }); }
}
bindingControls();

const units = inventory();
const bySuite = (name: string) => units.filter(u => u.suite === name).flatMap(u => u.requests);
assert.equal(bySuite("language").length, 910);
assert.equal(bySuite("corpus").length, 294);
for (const suite of ["language", "corpus"]) {
    const requests = bySuite(suite);
    const counts = (keys: string[]) => Object.fromEntries([...new Set(keys)].map(k => [k, keys.filter(x => x === k).length]));
    console.log(suite, requests.length, counts(requests.map(r => r.expected)), counts(requests.map(r => r.basis)));
    for (const r of requests) {
        assert(r.entry && r.model);
        const model = r.model.replace(/_laws$/, "");
        assert(read(r.entry).includes("model " + model), r.entry + " " + model);
    }
}
const rev = revision();
console.log("BOUND", rev.commit, rev.tree);
const defaults = { states: 10000, steps: 10000, bytes: 67108864, ms: 30000 };
const original = read("spock/crates/spock/examples/compiled_source.rs");
assert.equal(callerInputs.length, 18);
assert.equal(new Set(callerInputs).size, 18);
assert.equal(callerDigest(read, true), callerPin);
for (const changed of callerInputs) {
    const changedSource = (path: string) => (path === changed ? "// drift\n" : "") + read(path);
    assert.notEqual(callerDigest(changedSource, true), callerPin, changed);
    assert.notEqual(callerDigest(changedSource), callerDigest(read), changed);
}
const configured = configure(original, defaults);
assert.equal(configured.split("\n").filter((s, i) => s !== original.split("\n")[i]).length, 4);
assert(configured.includes("max_states: 10000,") && configured.includes("timeout_ms: 30000,"));
for (const key of ["states", "steps", "ms"] as const) {
    assert.throws(() => configure(original, {...defaults, [key]: defaults[key] + 1}), /nonuniform policy/);
}
assert.throws(() => configure(configured, defaults), /limits drift/);
console.log("connected caller source and limits checked without a build");

const tmp = mkdtempSync(join(tmpdir(), "fake-sweep-"));
try {
    const caller = join(tmp, "fake.mjs");
    const checker = join(tmp, "fake-checker");
    const calls = join(tmp, "calls");
    writeFileSync(checker, "fixture");
    const program: Program = { caller, checker, digest: sha("fixture"), limits: { ...defaults, ms: 1200 } };
    const faults = [
        "safe reply contradicts initial behavior", "duty mismatch", "foreign trace start",
        "foreign trace edge", "wrong failure slot", "wrong rational tag", "enabled step at claimed deadlock",
        "No space left on device (os error 28)", "Permission denied (os error 13)", "Exec format error (os error 8)",
        "No such file or directory (os error 2)", "program digest mismatch", "checker killed",
        "truncated reply header", "trailing reply bytes", "invalid reply schema", "stderr on verdict",
        "reply exit mismatch", "unsupported trace projection", "unconfirmed trace endpoint", "cannot open trace validator",
    ];
    const gaps = ["unsupported or ill-typed trace field", "request too large"];
    const replay = ["step fault replay unavailable", "predicate fault replay unavailable"];
    const invalid = ["trail start", "unexpected graph data", "unclean tree"];
    writeFileSync(caller, [
        "#!/usr/bin/env node",
        'import { appendFileSync } from "node:fs";',
        'const [checker, digest, entry, model] = process.argv.slice(2);',
        'appendFileSync(' + JSON.stringify(calls) + ', model + "\\n");',
        'const request_id = "a".repeat(64);',
        'console.error("checker bytes=7 sha256=" + digest);',
        'console.error("request_id=" + request_id + " model=" + model + " files=1 bytes=100 timeout_ms=1200");',
        'const transport = ' + JSON.stringify([...faults, ...gaps, ...replay, "timeout", "unknown transport failure"]) + ';',
        'const invalid = ' + JSON.stringify(invalid) + ';',
        'if (model === "noisy") console.error("unexpected message");',
        'if (model === "crash") process.kill(process.pid, "SIGKILL");',
        'if (model === "timeout") { setInterval(() => {}, 1000); }',
        'else if (model === "lost") process.exitCode = 15;',
        'else if (model === "garbage") console.log("not JSON");',
        'else if (model === "ghost") { console.error("specification error: cannot lower selected model: unsupported ghost fields"); process.exitCode = 150; }',
        'else if (model === "mystery") { console.error("unrecognized\\tdiagnostic\\nmore"); process.exitCode = 15; }',
        'else if (model.startsWith("transport")) {',
        ' if (' + JSON.stringify([...faults, gaps[0], ...replay]) + '.includes(transport[Number(model.slice(9))])) console.error("exit=1");',
        ' console.error("transport refused: "+transport[Number(model.slice(9))]); process.exitCode = 15; }',
        'else if (model === "absent" || model === "system" || model === "spec") {',
        ' const why = model === "absent" ? "unknown model" : model === "system" ? "No such file or directory (os error 2)" : \'cannot lower selected model: [Diagnostic { message: "model abstract_ok needs atoms for Seat" }]\';',
        ' console.error("specification error: " + why); process.exitCode = 150; }',
        'else {',
        ' const common = {scope:"full", duties:["step", ["invariant",0],"deadlock"]};',
        ' let outcome = {accepted_safe:{...common,states:2}};',
        ' if (model === "violation") { outcome = {accepted_violation:{...common, trace:[{k:0,a:[0]},{k:0,a:[2]}],failure:"false",slot:0}}; process.exitCode = 1; }',
        ' if (model === "refusal") { outcome = {refused:{kind:"unsupported",reason:"constraint\\there\\nnow"}}; process.exitCode = 15; }',
        ' if (model === "other") { outcome = {refused:{kind:"unsupported",reason:"other\\there\\nnow\\rmore"}}; process.exitCode = 15; }',
        ' if (model.startsWith("invalid")) { outcome = {refused:{kind:"invalid",reason:invalid[Number(model.slice(7))]}}; process.exitCode = 15; }',
         ' if (model==="filtered") outcome.accepted_safe.scope={kind:"full_constrained",filters:[{key:"constraints",position:2,method:"low"}]};',
        ' console.log(JSON.stringify({schema_version:["filtered","badScope"].includes(model)?2:1, model, request_id, statement:"SourceStatementV11.Claim",outcome}));',
        '}',
    ].join("\n"), { mode: 0o700 });
    function unit(model: string, expected: Expected = "unknown"): Unit {
        return { suite: "corpus", id: model, requests: [{
            entry: model === "missing" ? join(tmp, "absent") : checker, model, expected, basis: "fake",
        }] };
    }
    const fixtures = [unit("safe", "safe"), unit("violation", "violation"), unit("refusal"),
        unit("other"), unit("timeout"), unit("absent"), unit("missing"), unit("spec")];
    for (const [i, why] of [...faults, ...gaps, ...replay, "timeout", "unknown transport failure"].entries()) {
        const actual = await observe(program, unit("transport" + i, "violation").requests[0]);
        const refuted = ["safe reply contradicts initial behavior", "duty mismatch", "foreign trace start",
            "foreign trace edge", "wrong failure slot", "wrong rational tag", "enabled step at claimed deadlock",
            "unconfirmed trace endpoint"].includes(why);
        assert.equal(actual.reason, (refuted ? "reported violation, " : "") + "transport refused: " + why);
        assert.equal(actual.verdict, refuted ? "wrong answer" : why === "program digest mismatch" ? "changed input" : why === "timeout" ? "timeout" : gaps.includes(why) ? "refusal" :
            replay.includes(why) ? "not replayable" : why === "unknown transport failure" ? "unclassified" : "crash", why);
    }
    for (const [i, why] of invalid.entries()) {
        const actual = await observe(program, unit("invalid" + i).requests[0]);
        assert.equal(actual.reason, "invalid: " + why);
        assert.equal(actual.verdict, "garbage");
    }
    // One failure must leave a durable row and permit the next call.
    const single = join(tmp, "single");
    const mixed = [unit("crash"), unit("safe", "safe"), unit("lost"), unit("garbage"),
        unit("transport" + faults.indexOf("cannot open trace validator"), "violation"),
        unit("timeout"), unit("filtered", "safe"), unit("badScope"), unit("mystery"), unit("violation", "violation")];
    const result = await sweep(single, mixed, program, rev, 1, 0);
    assert.equal(finish(result), 3);
    assert.equal(result[0].finished, mixed.length);
    assert.equal(result[0].toolErrors, 7);
    assert.equal(result[0].allExpectedMatched, 2);
    assert.equal(result[0].allExpectedMatchedUnderFilters, 1);
    assert.deepEqual(result[0].outcomes, { crash: 2, safe: 1, "lost reply": 1, garbage: 2, timeout: 1,
        "safe under filters": 1, unclassified: 1, violation: 1 });
    assert(!existsSync(join(single, "STOP")));
    const rows = read(join(single, "shard-0.tsv")).trimEnd().split("\n").slice(2).map(line => line.split("\t"));
    assert.equal(rows[6][14], "filtered");
    assert.equal(JSON.parse(rows[8][9]), "unrecognized\tdiagnostic\nmore");
    assert.equal(rows[8][10], "15");
    const sample = Array.from({ length: 38 }, () => [...rows[1].slice(0, 12), ...rows[1].slice(13, -1)]);
    assert.equal(measurementWidth(sample, sample), 4);
    const slowed = sample.slice();
    slowed[37] = [...sample[37].slice(0, 7), ...rows[5].slice(7, 12), ...rows[5].slice(13, -1)];
    assert.equal(measurementWidth(sample, slowed), 1);
    assert.throws(() => measurementWidth(sample, slowed.slice(1)));
    for (const column of [12, 13, 14]) {
        const altered = sample.map(row => row.slice());
        altered[0][column] = "changed";
        assert.equal(measurementWidth(sample, altered), 1);
    }
    console.log("PASS 38 identical observations allow four lanes, timeout difference keeps one");
    console.log("PASS crash followed by answer, lost reply, unreadable, validator failure, timeout and filtered safety distinct");
    const repeated = Array<Unit>(9).fill(unit("crash"));
    const dest = join(tmp, "streak");
    const cases = [{ ...unit("prefix"), requests: [...repeated, unit("garbage"), ...repeated].flatMap(u => u.requests) },
        unit("crash"), { ...unit("empty"), requests: [] }, unit("unreached")];
    const start = (index: number) => sweep(dest, cases, program, rev, 2, index);
    await start(0);
    await start(0);
    assert(!existsSync(join(dest, "STOP")));
    await assert.rejects(start(1), /TEN IDENTICAL TOOL ERRORS/);
    await assert.rejects(start(0), /TEN IDENTICAL TOOL ERRORS/);
    assert.equal(read(join(dest, "shard-1.tsv")).trimEnd().split("\n").length, 3);
    assert(!read(calls).includes("unreached"));
    await assert.rejects(sweep(join(tmp, "digest"), [unit("transport" + faults.indexOf("program digest mismatch")),
        unit("unreached")], program, rev, 1, 0), /CHANGED INPUT/);
    const shared = join(tmp, "shared");
    await assert.rejects(batch(shared, [unit("filtered", "violation"), unit("timeout"), unit("unreached")],
        program, rev, 2, 2), /CONTRADICTION/);
    assert(!read(calls).includes("unreached"));
    assert(read(join(shared, "STOP")).startsWith("CONTRADICTION"));
    console.log("PASS distinct fault resets streak, tenth identical fault stops, changed binary and parallel swapped result stop");
    for (const expected of ["safe", "violation", "error", "symbolic", "unknown"] as const) {
        const source = await observe(program, unit("ghost", expected).requests[0]);
        assert.equal(source.verdict, expected === "error" ? "error as expected" : "source error");
        assert.equal(source.exit, 150);
        assert.equal(source.reason, "specification error: cannot lower selected model: unsupported ghost fields");
    }
    console.log("PASS source errors and unknown text retained");
    const bad = unit("safe");
    bad.requests[0].basis = "bad\tkey";
    const malformed = join(tmp, "malformed");
    await assert.rejects(sweep(malformed, [bad], program, rev, 1, 0), /torn row/);
    assert.equal(read(join(malformed, "shard-0.tsv")).split("\n").length, 3, "only header may be durable");
    const out = join(tmp, "results");
    const run = (index: number) => sweep(out, fixtures, program, rev, 2, index);
    await run(0);
    assert.equal(summary(out, fixtures, program, rev, 2)[0].finished, 4);
    await run(1);
    const report = summary(out, fixtures, program, rev, 2)[0];
    assert.equal(report.answered, 2);
    assert.equal(report.allExpectedMatched, 2);
    assert.deepEqual(report.outcomes, { safe: 1, violation: 1, "refusal/constraints": 1, "refusal/other": 1,
        timeout: 1, missing: 2, "source error": 1 });
    assert.deepEqual(report.byVersion.v1, {"full safe": 1, "full violation": 1, unsupported: 2});
    const path = join(out, "shard-0.tsv");
    assert(read(path).includes(JSON.stringify("unsupported: constraint\there\nnow")));
    const other = read(join(out, "shard-1.tsv")).split("\n").map(line => line.split("\t"))
        .find(cols => cols[1] === "other");
    assert(other);
    assert.equal(other.length, 18);
    assert.equal(other[8], "other");
    assert.equal(JSON.parse(other[9]), "unsupported: other\there\nnow\rmore");
    await run(1);
    console.log("PASS unmatched tab, LF and CR, validation before append and clean resume");
    const before = read(calls);
    await run(0);
    assert.equal(read(calls), before);
    // Restore a durable prefix as if stopped between two cases.
    writeFileSync(path, read(path).split("\n").slice(0, 4).join("\n") + "\n");
    await run(0);
    assert.equal(read(calls), before + "timeout\n");
    for (const changed of [{ ...program, digest: sha("different") },
        { ...program, limits: { ...program.limits, states: 3 } }]) {
        await assert.rejects(sweep(out, fixtures, changed, rev, 2, 0), /binding mismatch/);
    }
    await assert.rejects(sweep(out, fixtures, program, {...rev, commit: "1".repeat(40)}, 2, 0), /binding mismatch/);
    const pair: Unit = { suite: "language", id: "pair", requests: [unit("safe", "safe").requests[0],
        unit("refusal", "violation").requests[0]] };
    const partial = await sweep(join(tmp, "pair"), [pair], program, rev, 1, 0);
    assert.equal(partial[0].answered, 0);
    for (const [model, wrong] of [["safe", "violation"], ["violation", "safe"]] as const) {
        const destination = join(tmp, model);
        const conflict = () => sweep(destination, [unit(model, wrong), unit("unreached")], program, rev, 1, 0);
        await assert.rejects(conflict(), /CONTRADICTION/);
        const after = read(calls);
        assert(!after.includes("unreached"));
        await assert.rejects(conflict(), /CONTRADICTION/);
        assert.equal(read(calls), after);
    }
    appendFileSync(caller, "\n");
    await assert.rejects(run(1), /binding mismatch/);
    const filtered = unit("filtered").requests[0];
    assert.equal(diagnosticVerdict("transport refused: filtered timeout", 15, filtered, ["exit=0"]), "timeout");
    const limit = "transport refused: filtered refusal Exhausted: steps";
    assert.equal(diagnosticVerdict(limit, 15, filtered, ["exit=15"]), "refusal");
    assert.equal(diagnosticVerdict(limit, 15, filtered, []), "unclassified");
    for (const [why, group] of [[limit, "size"], ["empty start", "start set"], ["integer width", "number format"],
        ["states exhausted", "size"], ["projection", "projection"], ["temporal", "temporal"],
        ["evaluation gap", "unsupported expression"]]) {
        assert.equal(category({ verdict: "refusal", reason: why, exit: 15, states: null, ms: 5 }), group);
    }
    console.log("PASS fake programs, both contradictions, pair completeness, partition, resume and drift");
} finally { rmSync(tmp, { recursive: true, force: true }); }
