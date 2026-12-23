"""Private pending-only issuer. The unsealed observer owns each fresh input."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
from time import monotonic

from capture import HERE, MODEL, ROOT, TAG, capture, digest, encode, require

sys.path.insert(0, str(HERE.parent / "structural"))
import replay  # noqa: E402

POLICY = dict(contract=TAG, pending=[ROOT], active=[])
MODULES = ("Quantified", "QuantifiedRows", "MapRows", "StructuralRecursion",
           "TCommitStatement", "TCommitData", "MapInput", "MapPlain", "MapCorrespondence",
           "MapClosure", "MapEstablished", "TCommitKernel", "RustSearchVerify",
           "MapControls", "TCommitAudit")


def compile_module(lean: Path, work: Path, name: str, library: Path,
                   refusal: bytes | None = None, *, installed: bool = False) -> None:
    paths = [work] if work == library else [work, library]
    paths.append(library / "modules")
    require(all(":" not in str(p) for p in paths), "ambiguous Lean search path")
    env = dict(LEAN_PATH=":".join(map(str, paths)), VRAI_QUANTIFIED_ROWS=str(library / "quantified"))
    if installed:
        env["VRAI_TCOMMIT_INSTALLED"] = "1"
    args = [lean, "-j1", "-s65536", "-M12000", "-DwarningAsError=true",
            "-o", name + ".olean", name + ".lean"]
    result = subprocess.run(args, cwd=work, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=600)
    (work / (name + ".log")).write_bytes(result.stdout)
    if refusal is not None:
        require(result.returncode == 1 and refusal in result.stdout and
                not any((work / file).exists() for file in
                        (name + ".olean", "verified.json", "proposal.json")),
                f"wrong refusal in {work}")
        print(work.name, refusal.decode().splitlines()[0], "no answer", flush=True)
        return
    if result.returncode:
        print(result.stdout[:1600].decode(errors="replace"))
        result.check_returncode()


def prepare(lean: Path, checker: Path, seal: str, raw: Path, folder: Path) -> str:
    start = monotonic()
    packet = capture(raw, folder)
    print(folder.name, packet, flush=True)
    replay.stage_modules(checker, folder, lean, seal)
    replay.sources(folder, "TCommitKernel")
    for file in HERE.glob("*.lean"):
        shutil.copyfile(file, folder / file.name)
    shutil.copyfile(HERE / "policy.json", folder / "policy.json")
    for name in MODULES:
        compile_module(lean, folder, name, folder)
    print(folder.name, f"checked in {monotonic() - start:.2f}s", flush=True)
    return packet


def read(folder: Path, name: str) -> dict:
    return json.loads((folder / name).read_bytes())


def unique_fields(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate policy field")
    return result


def candidate(folder: Path, packet: str) -> dict:
    wire = read(folder, "rust-run.json")
    parent = read(folder, "parent.json")
    expected = parent["identity"]
    require(digest((folder / "rust-run.json").read_bytes()) == packet and wire["contract"] == TAG
            and wire["packet"]["requested"] == wire["packet"]["observed"] == expected
            and wire["packet"]["capture"] == digest(encode(parent["trace"])), "changed input")
    policy = (folder / "policy.json").read_bytes()
    require(policy == (HERE / "policy.json").read_bytes() and
            json.loads(policy, object_pairs_hook=unique_fields) == POLICY,
            "changed draft policy")
    answer = read(folder, "proposal.json")
    require(answer == dict(contract=TAG, model=MODEL, run=expected["run"],
                           result=dict(kind="closure", entries=34)), "wrong proposed result")
    return dict(answer, input=packet)


def controls(lean: Path, folder: Path, other: Path, *, installed: bool = False) -> None:
    def attempt(label: str, module: str) -> Path:
        target = folder / label
        target.mkdir(mode=0o700)
        shutil.copyfile(folder / (module + ".lean"), target / (module + ".lean"))
        return target

    policies = (
        ("empty", dict(POLICY, pending=[])),
        ("active", dict(POLICY, active=[ROOT])),
        ("wrong-tag", dict(POLICY, contract="vrai.recording/1")),
    )
    reason = b"expected only the pending tcommit endpoint"
    if installed:
        signed = read(folder, "policy.json")
        reason = b"expected signed tcommit endpoint"
        policies = (
            ("empty", dict(signed, active=[])),
            ("pending", POLICY),
            ("wrong-revision", dict(signed, signedAt="0" * 40)),
            ("wrong-tag", dict(signed, contract="vrai.recording/1")),
        )
    for label, policy in policies:
        work = attempt(label, "TCommitAudit")
        (work / "policy.json").write_bytes(encode(policy))
        compile_module(lean, work, "TCommitAudit", folder, reason, installed=installed)

    for label in ("crossed-contract", "crossed-run", "corrupt-map", "dropped-arm"):
        work = attempt(label, "RustSearchVerify")
        src = other if label == "crossed-run" else folder
        shutil.copyfile(src / "parent.json", work / "parent.json")
        wire = read(src, "rust-run.json")
        reason = b"(kernel) let-declaration type mismatch 'same'"
        if label in ("corrupt-map", "dropped-arm"):
            # These edits preserve the packet projection. The full subject
            # equality fails when attaching the already compiled theorem.
            reason = b"Type mismatch\n  Kernel.established\nhas type\n  TCommit.V1.Certifies"
        if label == "crossed-contract":
            wire["contract"] = "vrai.b0-source/1"
            reason = b"crossed tcommit contract"
        elif label == "corrupt-map":
            # A well-formed map, wrong value, unchanged shape and count.
            fields = wire["emissions"][0][1][0][3]["Struct"][1]
            tag = fields[0]["Map"][0][1]["Ctor"]
            require(tag[1] == 1, "expected prepared")
            tag[1] = 3
        elif label == "dropped-arm":
            edges = wire["emissions"][19][1]
            require(len(edges) == 6 and edges[1][:2] == [1, 1], "expected both arms")
            del edges[1]
        (work / "rust-run.json").write_bytes(encode(wire))
        compile_module(lean, work, "RustSearchVerify", folder, reason)


def main(lean: Path, checker: Path, raw: Path, seal: str, out: Path) -> None:
    # Each directory is created exclusively by the recipe. No output is
    # published until both independent gate and policy compilations succeed.
    a, b = out / "a", out / "b"
    packets = [prepare(lean, checker, seal, raw, f) for f in (a, b)]
    controls(lean, a, b)
    answers = [candidate(f, packet) for f, packet in zip((a, b), packets)]
    require(answers[0]["run"] != answers[1]["run"] and packets[0] != packets[1],
            "duplicate invocation")
    require((a / "statement.json").read_bytes() == (b / "statement.json").read_bytes(),
            "statement module drift")
    for folder, answer in zip((a, b), answers):
        with (folder / "verified.json").open("xb") as dest:
            dest.write(encode(answer))
        print(encode(answer).decode())


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(),
         Path(sys.argv[3]).resolve(), sys.argv[4], Path(sys.argv[5]).resolve())
