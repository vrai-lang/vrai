import assert from "node:assert/strict";
import { inventory, measurementOrder } from "./cases.ts";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { build, differences, positive, prebuilt, revision } from "./binding.ts";
import { requireCallbacks, runCallbacks, shardCount, finish, stop, summary, sweep } from "./journal.ts";

const [mode, dir, checker, out, parts, shard, ...rest] = process.argv.slice(2);
if (mode === "stage") {
    // Also bound directory traversal and cleanup, outside the synchronous Git calls.
    execFileSync(process.execPath, [process.argv[1], "verify", dir],
        { timeout: 60000, killSignal: "SIGKILL", stdio: "inherit" });
    process.exit(0);
}
if (mode === "verify") {
    const {commit, tree} = revision(process.cwd(), process.env, dir);
    console.log("BOUND", commit, tree);
    process.exit(0);
}
if (mode === "diagnose") {
    const packed = readFileSync(dir, "utf8").match(/^SWEEP_INDEX (\S+)$/m);
    if (packed) {
        const expected = execFileSync("git", ["--no-replace-objects", "ls-files", "--stage", "-z"],
            { encoding: "utf8", maxBuffer: 16 << 20 });
        const actual = gunzipSync(Buffer.from(packed[1], "base64")).toString("utf8");
        console.log("Paths differing from launch index (first 20)", JSON.stringify(differences(expected, actual)));
    }
    process.exit(0);
}
function setup<T>(prepare: () => T) {
    try { return prepare(); }
    catch (error) {
        if (mode === "run" && out) stop(out, "EXECUTION ERROR " + String(error));
        throw error;
    }
}
const rev = setup(() => revision());
if (mode === "caller") {
    build(dir, rev, [checker, out, parts, shard, ...rest]);
} else {
    assert(mode === "run" || mode === "summary" || mode === "callbacks");
    const units = setup(() => measurementOrder(inventory()));
    const count = shardCount;
    const program = setup(() => prebuilt(dir, checker, rev));
    if (mode === "callbacks") {
        await runCallbacks(out, units, program, rev);
        assert.deepEqual(revision(), rev);
        process.exit(0);
    }
    assert.equal(positive(parts, units.length), count);
    requireCallbacks(out, units, program, rev);
    if (mode === "run") {
        const index = positive(shard, count) - 1;
        const report = await sweep(out, units, program, rev, count, index);
        console.error("SHARD", report);
        process.exitCode = finish(report);
    } else {
        const report = summary(out, units, program, rev, count);
        console.log(JSON.stringify(report, null, 2));
        if (report.some(r => r.requests !== r.finished)) {
            console.error("INCOMPLETE sweep");
            process.exitCode = 2;
        } else process.exitCode = finish(report);
    }
}
