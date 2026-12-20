"""Experimental #553 paired installation and transaction measurement."""
from __future__ import annotations

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
from time import monotonic, sleep

HERE = Path(__file__).resolve().parent
STAGE = runpy.run_path(str(HERE / "rust_search_stage.py"))
CASES = runpy.run_path(str(HERE / "rust_capture_cases.py"))
require = STAGE["require"]
digest = STAGE["digest"]
parse = CASES["parse"]
MODES = ("plain", "bundle")
ORDER = (("plain", "first"), ("bundle", "first"), ("bundle", "repeat"), ("plain", "repeat"))
TARGET_MS = 35_000
SETTINGS = sha256(CASES["encode"](CASES["COLLECTOR"]["SETTINGS"])).hexdigest()


def report_path(root: Path, mode: str, phase: str) -> Path:
    stem = "three_rms" if phase == "first" else "three_rms.repeat"
    return root / mode / "samples" / (stem + ".json")


def execute(log: Path, args: list[str]) -> dict:
    while True:
        load = os.getloadavg()
        require(shutil.disk_usage(log.parent).free >= 16 * 2**30, "disk below guard floor")
        if max(load) < 14:
            break
        print("waiting for load", load, flush=True)
        sleep(30)
    env = dict(os.environ, CARGO_BUILD_JOBS="1")
    for key in ("VRAI_CAPTURE", "VRAI_B3_SEAL", "CARGO_TARGET_DIR"):
        env.pop(key, None)
    print(log.name, load, flush=True)
    with log.open("xb") as output:
        start = monotonic()
        child = subprocess.run(args, cwd=HERE, env=env, stdout=output, stderr=subprocess.STDOUT)
        elapsed = monotonic() - start
    require(child.returncode == 0, f"exit {child.returncode}, inspect {log}")
    return dict(load=load, wall_ms=round(elapsed * 1000), log_sha256=digest(log))


def measure(root: Path) -> None:
    require(root.is_absolute() and ":" not in str(root), "expected absolute output directory")
    root.mkdir(mode=0o700)
    costs = {}
    for mode in MODES:
        out = root / mode
        costs[mode] = execute(root / f"{mode}.log",
                              ["just", "-f", "b3.just", "b3-install", str(out), mode])
        (out / "samples").mkdir(mode=0o700)
    # Each process sees only one child CLI. Reverse the order for the repeat.
    for mode, phase in ORDER:
        out = root / mode
        key = f"{mode}-{phase}"
        costs[key] = execute(root / (key + ".log"), [
            sys.executable, "-IB", "rust_search_readiness.py", str(out / "install"),
            "--" + phase, str(out / "samples")])
        costs[key]["report_sha256"] = digest(report_path(root, mode, phase))
        print((root / (key + ".log")).read_text().strip(), flush=True)
    with (root / "costs.json").open("x") as out:
        json.dump(costs, out)


def transaction(log: str, report: dict, seal: str) -> tuple[dict, dict]:
    line = re.fullmatch(
        r"three_rms: engine 0, certified, strict 0, installed wall (\d+\.\d{3})s, "
        r"child peak so far (\d+) bytes, run ([a-f0-9]{64}), receipt ([a-f0-9]{64})", log.strip())
    if line is None:
        raise ValueError("missing or ambiguous transaction log")
    time, rss, run, receipt = line.groups()
    evidence = report["evidence"]
    identity = evidence["identity"]
    claim = report["claim"]
    engine = dict(report["engine"]["report"])
    del engine["seconds"]
    require(report["verdict"] == "certified" and report["exit"] == 0 and report["error"] is None
            and report["engine"]["exit"] == 0 and engine["model"] == "three_rms"
            and engine["passed"] is True and engine["outcome"] == {"kind": "ok"}
            and engine["distinct"] == 34 and not engine["unchecked"] and not engine["trace"]
            and identity["tools"]["checker"] == seal and evidence["outcome"] == "complete"
            and identity["settings"] == SETTINGS
            and identity["model"]["entry"] == "tcommit.spock" and evidence["certified_claims"] == 1
            and evidence["raw"] == dict(exit=0, cached=False)
            and claim == dict(schema="vrai.rust-search-claim/1", input=receipt, model="three_rms",
                              run=run, result=dict(kind="closure", entries=34))
            and run == report["invocation"] == identity["invocation"]
            and evidence["certification"] == dict(obligations=34, receipt=receipt,
                                                   scope="source_model", status="safe"),
            "measured invocation differs from checked result")
    row, = evidence["claims"]
    key = row["key"]
    require(key["model"] == identity["model"] and key["name"] == "State::consistent" and
            key["occurrence"] == 0 and row["certified"] == {"status": "established"} and
            0 < int(rss) and float(time) > 0, "wrong request or missing measurement")
    common = dict(graph=identity["graph"], settings=identity["settings"], request=key,
                  engine=engine, assumptions=identity["certification"]["assumptions"])
    return dict(wall_ms=int(time.replace(".", "")), peak_bytes=int(rss),
                run=run, receipt=receipt), common


def summary(root: Path) -> dict:
    costs = parse((root / "costs.json").read_bytes())
    require(list(costs) == [*MODES, *(f"{m}-{p}" for m, p in ORDER)], "wrong run schedule")
    logs = {}
    for key, record in costs.items():
        raw = (root / (key + ".log")).read_bytes()
        require(len(record["load"]) == 3 and max(record["load"]) < 14 and record["wall_ms"] > 0
                and sha256(raw).hexdigest() == record["log_sha256"], "invalid run record")
        logs[key] = raw.decode()
    modes = {}
    toolchains = set()
    for mode in MODES:
        install = root / mode / "install"
        checker = install / "checker"
        raw = (checker / "manifest.json").read_bytes()
        seal = sha256(raw).hexdigest()
        bundle = checker / "bundle"
        manifest = parse(raw)
        hashes = manifest["hashes"]
        files = [p for p in install.rglob("*") if p.is_file()]
        members = {str(p.relative_to(checker)) for p in files if p.is_relative_to(checker)}
        require(members == {"manifest.json", *(k for k in hashes if not Path(k).is_absolute())}
                and all(digest(checker / name) == value for name, value in hashes.items()),
                "checker inventory or hash changed")
        lean, = (checker / "tools").read_text().splitlines()
        build = (install / "build.txt").read_bytes()
        lines = build.decode().splitlines()
        require(lines[-2:] == [STAGE["PIN"], seal], "different toolchain record")
        toolchains.add((hashes[lean], hashes[manifest["python"]], *lines[:-2]))
        require(bundle.is_dir() == (mode == "bundle") and
                (install / "seal").read_text().strip() == seal and
                (checker / "sources.sha256").read_text().strip() == STAGE["PIN"],
                "installation differs from measurement plan")
        modes[mode] = dict(seal=seal, build_ms=costs[mode]["wall_ms"],
                           toolchain=sha256(build).hexdigest(),
                           tools=dict(checker=seal, spock=digest(install / "spock"),
                                      exporter=digest(install / "surface_ast_dump")),
                           install_bytes=sum(p.stat().st_size for p in files),
                           bundle_bytes=sum(p.stat().st_size for p in files if bundle in p.parents))
    require(len(toolchains) == 1, "different build toolchains")
    require(modes["plain"]["seal"] != modes["bundle"]["seal"], "same installation twice")
    (size, elapsed), = re.findall(r"^family bundle: three_rms, 32 objects, 280 project modules, "
                                 r"(\d+) bytes, (\d+\.\d{3})s$", logs["bundle"], re.M)
    require(int(size) == modes["bundle"]["bundle_bytes"] > 0, "bundle size changed")
    modes["bundle"]["bundle_ms"] = int(elapsed.replace(".", ""))
    return compare(root, modes, logs, costs)


def compare(root: Path, modes: dict, logs: dict[str, str], costs: dict) -> dict:
    """Join each real strict result to its timing, then check comparability."""
    common = None
    samples = []
    for mode, phase in ORDER:
        path = report_path(root, mode, phase)
        raw = path.read_bytes()
        require(sha256(raw).hexdigest() == costs[f"{mode}-{phase}"]["report_sha256"],
                "changed transaction report")
        report = parse(raw)
        bound = report["evidence"]["identity"]
        require(bound["tools"] == modes[mode]["tools"] and
                bound["certification"]["toolchain"] == modes[mode]["toolchain"],
                "different installed tools")
        sample, identity = transaction(logs[f"{mode}-{phase}"], report, modes[mode]["seal"])
        require(sample["wall_ms"] <= costs[f"{mode}-{phase}"]["wall_ms"],
                "reported transaction exceeds measured process wall time")
        require(common is None or identity == common, "different engine, model, settings or proof scope")
        common = identity
        modes[mode][phase] = sample
        samples.append(sample)
    for key in ("run", "receipt"):
        require(len({s[key] for s in samples}) == len(samples), f"repeated {key}")
    plain, bundle = modes["plain"], modes["bundle"]
    first = plain["first"]["wall_ms"] - bundle["first"]["wall_ms"]
    repeat = plain["repeat"]["wall_ms"] - bundle["repeat"]["wall_ms"]
    return dict(modes=modes, source_pin=STAGE["PIN"], first_saved_ms=first,
                build_plus_first_saved_ms=plain["build_ms"] - bundle["build_ms"] + first,
                repeat_saved_ms=repeat, target_ms=TARGET_MS, target_met=repeat >= TARGET_MS,
                under_3_gib=all(s["peak_bytes"] < 3 * 2**30 for s in samples))


if __name__ == "__main__":
    if len(sys.argv) == 2:
        measure(Path(sys.argv[1]))
    elif len(sys.argv) != 3 or sys.argv[2] != "--report":
        sys.exit("expected a fresh output directory or retained directory and --report")
    print(json.dumps(summary(Path(sys.argv[1])), sort_keys=True, indent=2))
