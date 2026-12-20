"""#579. Bind one committed declaration to the fixed worker harness."""

import os
from pathlib import Path
import subprocess
import sys

from driver import decode, digest, encode, require


HERE = Path(__file__).resolve().parent
LAYOUT = HERE / "fixtures/publish.spock"
TEMPLATES = {
    "InductionSelect.lean": "DriverSelect.lean",
    "ParametricInput.lean": "ParametricInput.lean",
    "FamilyActionEvidence.lean": "FamilyActionEvidence.lean",
}


def assemble(declaration: bytes) -> bytes:
    """Keep the declaration bytes intact, including their line endings."""
    declaration.decode("utf-8")
    layout = LAYOUT.read_bytes()
    start = b"    action publish("
    end = b"    action next("
    call = b"self.publish(w)"
    require(layout.count(start) == layout.count(end) == layout.count(call) == 1,
            "worker harness changed")
    # Exclude the development example's introductory comment.
    prefix = layout[layout.index(b"type Worker;"):layout.index(start)]
    suffix = layout[layout.index(end):].replace(call, b"self.advance(w)")
    return prefix + declaration + b"\n\n" + suffix


def prepare(path: Path, expected: str, out: Path) -> None:
    declaration = path.read_bytes()
    require(digest(declaration) == expected, "action digest mismatch")
    source = assemble(declaration)
    out.mkdir(mode=0o700)
    (out / "declaration.action").write_bytes(declaration)
    (out / "trial.spock").write_bytes(source)


def nominal(ty: dict, name: str) -> bool:
    match ty:
        case {"kind": {"Path": [{"segments": [{"text": actual}]}, []]}}:
            return actual == name
        case _:
            return False


def inspect(dump: Path, expected: str, out: Path) -> None:
    """Check the exported declaration boundary without predicting its translation."""
    declaration = (out / "declaration.action").read_bytes()
    require(digest(declaration) == expected, "retained action digest mismatch")
    source = (out / "trial.spock").read_bytes()
    require(source == assemble(declaration), "assembled worker source changed")
    proof = out / "proof"
    require((proof / "selection").read_bytes() == b"workers", "wrong worker selection")
    export = (proof / "surface.json").read_bytes()
    # A changed operator can leave every span and identifier unchanged.
    fresh = subprocess.check_output([dump.resolve(strict=True), "trial.spock"],
                                    cwd=out, env=dict(os.environ, VRAI_CAPTURE="1"))
    require(export == fresh, "export differs from the committed source")
    graph = decode(export)
    require(graph["entry"] == "trial.spock", "wrong worker entry")
    unit, = graph["files"]
    _, _, _, impl, _ = unit["ast"]["items"]
    methods = impl["Impl"]["items"]
    require([m["name"]["text"] for m in methods] == ["init", "advance", "next", "recorded"],
            "expected exactly one advance declaration")
    action = methods[1]
    span = action["span"]
    require(source[span["lo"]:span["hi"]] == declaration.strip(),
            "declaration does not match the parsed action")
    require(action["kind"] == "Action" and not action["is_spec"] and not action["type_params"]
            and action["self_param"] is not None and action["self_param"]["mode"] == "Move"
            and len(action["params"]) == 1 and action["params"][0]["name"]["text"] == "w"
            and nominal(action["params"][0]["ty"], "Worker") and nominal(action["ret"], "State"),
            "wrong worker action interface")
    call = methods[2]["body"]["tail"]["kind"]["Any"]["body"]["Block"]["tail"]["kind"]["Method"]
    require(call["method"]["text"] == "advance", "worker dispatch changed")
    templates: dict[str, str] = {}
    for name, original in TEMPLATES.items():
        content = (proof / name).read_bytes()
        require(content == (HERE / original).read_bytes(), f"changed proof input {name}")
        templates[name] = digest(content)
    record = encode(dict(declaration_sha256=expected, source_sha256=digest(source),
                         export_sha256=digest(export), selection="workers",
                         proof_sha256=templates))
    with (out / "input.json").open("xb") as stream:
        stream.write(record)
    print(record.decode())


if __name__ == "__main__":
    if sys.argv[1] == "prepare":
        prepare(Path(sys.argv[2]), sys.argv[3], Path(sys.argv[4]))
    elif sys.argv[1] == "inspect":
        inspect(Path(sys.argv[2]), sys.argv[3], Path(sys.argv[4]))
    else:
        raise SystemExit("expected prepare or inspect")
