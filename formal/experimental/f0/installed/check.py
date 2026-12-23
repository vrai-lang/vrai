"""Exercise the installed command from a fresh directory, outside the source tree."""
import json
import shutil
import subprocess
import sys
import time
from pathlib import Path

from stage import ALLOW, REVISION, SIGNED, digest


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def main() -> None:
    out, work = [Path(x).resolve() for x in sys.argv[1:]]
    work.mkdir(mode=0o700)
    cli = out / "install/spock"
    checker = cli.parent / "proof-source"
    seal = digest(checker / "manifest.json")
    require((out / "seal").read_text() == seal, "wrong seal")
    default = subprocess.run([out / "default-spock", "--help"],
                             cwd=work, capture_output=True, text=True)
    attempt = subprocess.run([out / "default-spock", "proof-source", "hour_clock.spock",
                              "--model", "hc", "--out", "absent"], cwd=work, capture_output=True)
    require(default.returncode == 0 and "proof-source" not in default.stdout
            and attempt.returncode != 0 and not (work / "absent").exists(),
            "default build exposed proof-only command")
    models = {name: model for name, model, _ in SIGNED}
    models["weak"] = "weak"
    for name in models:
        src = (out / "signed/formal/experimental/f0/contract/weak.spock" if name == "weak"
               else out / f"signed/spock/specs/{name}.spock")
        shutil.copyfile(src, work / (name + ".spock"))

    def run(name: str, source: str, expected: str, packet: Path | None = None,
            swap: Path | None = None, binary: Path = cli) -> Path:
        dst = work / name
        cmd = [binary, "proof-source", source + ".spock", "--model", models[source], "--out", name]
        if packet:
            cmd.extend(["--packet", packet])
        with subprocess.Popen(cmd, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True) as proc:
            if swap and packet:
                # Wait for the actual first read, then replace only the external packet.
                while proc.poll() is None and not any(dst.glob("*/ProofAdmission.packet")):
                    time.sleep(0.02)
                require(proc.poll() is None, "no substitution window")
                replacement = work / "replacement"
                shutil.copyfile(swap, replacement)
                replacement.replace(packet)
            log, _ = proc.communicate()
        (work / (name + ".log")).write_text(log)
        code = {"verified": 0, "unresolved": 2}.get(expected, 1)
        require(proc.returncode == code and expected in log, f"{name}: {proc.returncode} {log}")
        require((dst / "verified.json").exists() == (code == 0), f"{name}: receipt")
        if code:
            require("verified" not in log and "claim" not in log and not list(dst.glob("*claim*")),
                    f"{name}: unexpected claim")
        print(name, expected, flush=True)
        return dst

    for name, model, pin in SIGNED:
        d = run(name, name, "verified")
        receipt = json.loads((d / "verified.json").read_bytes())
        packet = (d / "packet.json").read_bytes()
        obj = json.loads(packet)
        require(digest(d / "packet.json") == pin and receipt == dict(
            theorem="ProofSource.Run.verified", status="safe", packet=obj, packet_sha256=pin,
            reviewed=REVISION, allowlist_sha256=ALLOW, checker_sha256=seal,
            source_sha256=digest(work / (name + ".spock"))), name)
        require(obj["model"] == model and obj["tag"] == "vrai.proof-source/2"
                and set(obj) == {"graph", "model", "tag", "binding"}, "unexpected evidence")
        log = (d / "ProofAudit.log").read_text()
        for stem, root in [("verified", "verified"), ("reading", "sourceReading")]:
            require(f"AXIOMS ProofSource.Run.{root} [propext, Classical.choice, Quot.sound]" in log,
                    "axioms")
            require(digest(d / (stem + ".modules")) == ALLOW, "allowlist")
            cs, ms = [json.loads((d / f"{stem}-{kind}.json").read_bytes())
                      for kind in ("constants", "imports")]
            prefixes = ("Pipeline.Surface.Tr", "Pipeline.Surface.Verify")
            require(not any(v.startswith(prefixes) for pair in cs for v in pair), "legacy constant")
            require(not any(v.startswith(prefixes) for m, deps in ms for v in (m, *deps)),
                    "legacy import")
            print(stem, len(cs), len(ms), flush=True)

    def corrupt(binding: dict) -> None:
        binding["starts"][0][0]["table"]["entries"][1][1] = 2

    for case, source, edit in [
        ("crossed-domain", "asynch_interface", lambda b: b["starts"][0][0]["atom"].update(domain="RM")),
        ("corrupt-map", "tcommit", corrupt),
        ("omitted-start", "hour_clock", lambda b: b["starts"].pop()),
    ]:
        obj = json.loads((work / source / "packet.json").read_bytes())
        edit(obj["binding"])
        path = work / (case + ".json")
        path.write_text(json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False))
        run(case, source, "ProofAdmission failed", path)
    first = work / "external.json"
    shutil.copyfile(work / "asynch_interface/packet.json", first)
    run("substitution", "asynch_interface", "ProofVerify failed", first, work / "tcommit/packet.json")
    bad = work / "altered"
    shutil.copytree(cli.parent, bad)
    policy = bad / "proof-source/statement.modules"
    with policy.open("a") as f:
        f.write("TupleProof\n")
    run("policy", "hour_clock", "checker input changed: statement.modules", binary=bad / "spock")
    manifest = bad / "proof-source/manifest.json"
    changed = json.loads(manifest.read_bytes())
    changed["files"]["statement.modules"] = digest(policy)
    manifest.write_text(json.dumps(changed, sort_keys=True, separators=(",", ":")))
    run("resealed", "hour_clock", "checker manifest mismatch", binary=bad / "spock")
    weak = run("weak-control", "weak", "unresolved")
    require("weakCandidate" in (weak / "ProofWeak.log").read_text(), "missing preservation control")
    print("checker", seal, "cli", digest(cli))


if __name__ == "__main__":
    main()
