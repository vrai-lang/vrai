"""Replay the exact installed /3 packet and audit the compiled issuing theorem."""
from hashlib import sha256
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
F = HERE.parent / "f0029"
READY = runpy.run_path(str(F / "rust_search_readiness.py"))
ORDER = runpy.run_path(str(F / "rust_search_order.py"))
require = READY["require"]


def binds(value: object) -> int:
    if isinstance(value, dict):
        return int("Bind" in value) + sum(map(binds, value.values()))
    if isinstance(value, list):
        return sum(map(binds, value))
    return 0


def retain_crossing(out: Path, packet: bytes, original: dict) -> None:
    folder = out / "terminal"
    folder.mkdir(mode=0o700)
    raw = json.loads(packet)
    (folder / "rust-run.json").write_bytes(packet)
    (folder / "input").write_text(sha256(packet).hexdigest())
    (folder / "expected.json").write_text(json.dumps(raw["requested"]))
    (folder / "original.json").write_text(json.dumps(dict(graph=raw["graph"], program=original)))


def validate(out: Path, model: str) -> tuple[dict, bytes]:
    install = out / "install"
    checker = install / "checker"
    report = json.loads((out / (model + ".json")).read_bytes())
    packet, = [line.removeprefix(b"p2-packet ") for line in
               (out / (model + ".log")).read_bytes().splitlines() if line.startswith(b"p2-packet ")]
    raw = json.loads(packet)
    digest = sha256(packet).hexdigest()
    seal = sha256((checker / "manifest.json").read_bytes()).hexdigest()
    require(report["order"]["packet_sha256"] == digest and raw["schema"] == "vrai.rust-search/3"
            and raw["requested"] == raw["observed"] and raw["requested"]["run"] == report["invocation"]
            and raw["contract"] == report["claim"]["contract"], "wrong packet binding")
    if model == "b0_safe":
        source, code, count, invariant = ORDER["FIXTURES"] / "b0_safe.spock", 0, 2, ""
    elif model == "b0_bad":
        source, code, count, invariant = ORDER["FIXTURES"] / "b0_bad.spock", 12, 2, "Lamps::daylight"
    else:
        source, code, count, invariant = READY["MODELS"][model]
    normal, original = ORDER["execute"](install / "spock", source, model, code)
    program = raw["program"]
    require(normal == ORDER["stable"](report["engine"]["report"]) and raw["exit"] == code
            and report["engine"]["exit"] == code and not binds(program)
            and sha256(READY["CASES"]["encode"](program)).hexdigest() == report["order"]["ir_sha256"],
            "engine or executed program mismatch")
    if model == "mc":
        require(binds(original) == 2 and len(program["terminal_calls"]) == 2
                and len(raw["cover"]) == 4 and raw["mandatory"] == ["initialization", "type_checks", "deadlock"]
                and program["model"]["deadlock"], "expected complete terminal cover")
        actions = original["actions"]
        next_id = original["model"]["next"]
        expected = [actions[c["target"]]["body"] for c in program["terminal_calls"]]
        require(program["actions"][next_id]["body"] == {"Any": expected}, "helper mismatch")
        evidence = report["evidence"]
        require([r["key"]["name"] for r in evidence["claims"]] == ["State::inv"]
                and [r["obligation"] for r in evidence["mandatory"]] == raw["mandatory"]
                and all(r["certified"]["status"] == "established" for r in evidence["mandatory"]),
                "wrong certified inventory")
    elif model == "three_rms":
        # Compare all source positions and helper bodies against the independent
        # differential capture, including the filenames erased by semantic decoding.
        src, expanded, rows = json.loads((out / "quantified/rows.json").read_bytes())
        encode = READY["CASES"]["encode"]
        require(original == src and program == expanded and binds(src) == 2
                and len(program["terminal_calls"]) == 2 and not program["model"]["deadlock"]
                and raw["requested"]["entry"] == source.name
                and raw["requested"]["graph"] == "49bdc2f8876f9ad784aefeae79dec51afaf32e825cf4b2f372488c120ec14bff",
                "quantified source or expansion mismatch")
        require(len(rows) == len(raw["cover"]) == count
                and len({encode(s) for s, _ in rows}) == count
                and {encode(s) for s, _ in rows} == set(map(encode, raw["cover"]))
                and sum(len(edges) for _, edges in rows) == normal["generated"] - 1 == 93,
                "quantified closure differs from ordered replay")
        evidence = report["evidence"]
        require([r["key"]["name"] for r in evidence["claims"]] == [invariant]
                and raw["mandatory"] == ["initialization", "type_checks"]
                and [r["obligation"] for r in evidence["mandatory"]] == raw["mandatory"]
                and all(r["certified"]["status"] == "established" for r in evidence["mandatory"]),
                "wrong quantified inventory")
    if model == "halt":
        READY["check_deadlock"](report, source, invariant, seal, True)
    READY["check_issuer"](report, model, digest, seal, code, count, invariant)
    require(report["verdict"] == ("certified" if code == 0 else "certified_violation")
            and report["evidence"]["certification"]["scope"] == "source_model", "wrong verdict or scope")
    return original, packet


def audit(out: Path, model: str) -> None:
    require(model != "three_rms" or not (out / "install/checker/tcommit").exists(),
            "use tcommit-audit for the structural installation")
    original, packet = validate(out, model)
    if model == "mc":
        retain_crossing(out, packet, original)
    work = out / ("audit-" + model)
    work.mkdir(mode=0o700)
    checker = out / "install/checker"
    if model == "three_rms" and (checker / "quantified").is_dir():
        checker = checker / "quantified"
    report = json.loads((out / (model + ".json")).read_bytes())
    digest = sha256(packet).hexdigest()
    script = checker / "rust_search_check.py"
    require(script.read_bytes() == (F / script.name).read_bytes(), "installed checker drift")
    result = runpy.run_path(str(script))["versioned"](work, packet)
    require(dict(schema="vrai.rust-search-claim/3", input=digest, **result) == report["claim"],
            "replayed answer differs")
    shutil.copyfile(HERE / "InstalledAudit.lean", work / "InstalledAudit.lean")
    lean = (checker / "tools").read_text().strip()
    subprocess.run([lean, "-j1", "-M16384", "-DwarningAsError=true", "InstalledAudit.lean"],
                   env={"LEAN_PATH": f"{work}:{checker / 'modules'}"}, cwd=work, check=True)
    print(model, digest, result)


def quantified_refusals(out: Path) -> None:
    cli = out / "install/spock"
    source = READY["MODELS"]["three_rms"][0]
    with TemporaryDirectory() as tmp:
        altered = Path(tmp).resolve() / source.name
        altered.write_bytes(source.read_bytes() + b"\n")
        program = ORDER["check"](cli, altered, "three_rms", 0, False)
        require(binds(program) == 2, "altered graph lost its continuations")
    ORDER["enabled_through_bind"](cli)
    for fixture, model, code in (("continuation", "bounded", 0),
                                 ("continuation", "stationary", 12),
                                 ("continuation_identity", "test", 12)):
        ORDER["check"](cli, ORDER["FIXTURES"] / (fixture + ".spock"), model, code, False)


def controls(out: Path) -> None:
    install = out / "install"
    seal = sha256((install / "checker/manifest.json").read_bytes()).hexdigest()
    cases = READY["MODELS"].copy()
    del cases["mc"]  # Checked by audit against the terminal packet.
    for model in ("continuation_free", "b0_safe"):
        cases[model] = (ORDER["FIXTURES"] / (model + ".spock"), 0, 2, "")
    for model, (source, code, count, inv) in cases.items():
        normal, program = ORDER["execute"](install / "spock", source, model, code)
        result = READY["invoke"](install, model, source)
        (out / (model + ".json")).write_text(json.dumps(result))
        require(result["engine"]["exit"] == code and ORDER["stable"](result["engine"]["report"]) == normal
                and result["order"]["ir_sha256"] == sha256(READY["CASES"]["encode"](program)).hexdigest(),
                f"{model}: execution changed")
        if model in ("halt", "continuation_free", "b0_safe"):
            READY["check_issuer"](result, model, result["order"]["packet_sha256"], seal, code, count, inv)
            if model == "halt":
                READY["check_deadlock"](result, source, inv, seal, True)
        else:
            READY["require_withheld"](model, result)
        print(model, code, result["exit"], result["verdict"], flush=True)


if __name__ == "__main__":
    directory = Path(sys.argv[1]).resolve()
    if sys.argv[2] == "controls":
        controls(directory)
    elif sys.argv[2] == "quantified-refusals":
        quantified_refusals(directory)
    else:
        audit(directory, sys.argv[2])
