"""What Lean says of the root of a proof: its claim, the ordinary audit, and whether its form is general.

The proof is only read. `make.py` asks for the record, and `verify.py` asks again.
"""
import json
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from types import SimpleNamespace
from typing import Any

HERE = Path(__file__).resolve().parent
SYM = HERE.parent
sys.path[:0] = [str(SYM / "auto")]
import propose  # noqa: E402

cache_build = propose.prove["cache_build"]
HEADER = propose.prove["HEADER"]
OPTIONS = "".join(x for x in HEADER.splitlines(keepends=True) if x.startswith("set_option"))  # the audits open no namespace
FORM = "form_general"  # the field of `auditGeneralOf` that says so, and of the record. Its name stands only here


@dataclass(frozen=True)
class Audited:
    scope: str
    constraints: list[str]
    audit_passed: bool
    form_general: bool | None  # None if the library has no audit of the form


class Unread(Exception):
    """Lean does not say what the root claims."""


def lean(build: Path, program: Path, cwd: Path, proof: Path, name: str, text: str) -> tuple[bool, str]:
    """The library comes first, so no file beside a proof can take the place of an audit."""
    (cwd / f"{name}.lean").write_text(text)
    done = subprocess.run([program, "-j1", "-M8000", "-s262144", "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"],
                          cwd=cwd, env=cache_build.lean_environment(f"{build / 'lib'}:{cwd}:{proof}"), text=True, timeout=1800,
                          stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (cwd / f"{name}.log").write_text(done.stdout)
    return done.returncode == 0, done.stdout


def one(word: str, said: str) -> dict[str, Any]:
    found = re.findall(rf"^(?:.*: )?{word} (\{{.*\}})$", said, re.M)
    if len(found) != 1:
        raise Unread(f"{len(found)} answers {word}: {' '.join(said.split())[:300]}")
    return json.loads(found[0])


def needs(options: list[str]) -> str:
    """What the ordinary audit asks of a root with these parts, as `prove.py` has it."""
    parts = dict(x.split("=", 1) for x in options if x.startswith(("edges=", "maps=")))
    asked = propose.prove["Model"].needs(SimpleNamespace(edges=parts.get("edges"), maps=parts.get("maps")))
    return f"([``F0.V11.prepare, ``F0.V11.readC, ``F0.V11.Program.look] ++ {asked})"


def audited(build: Path, program: Path, proof: Path, cwd: Path, graph: bytes, model: str, options: list[str]) -> Audited:
    """`cwd` is a new directory, and `graph` is what the claim has to be about."""
    cwd.mkdir()
    (cwd / "graph.json").write_bytes(graph)
    ok, said = lean(build, program, cwd, proof, "Bound", f"""import Proof
import CanonicalQuote
{HEADER}
example : graph = (inputGraph% "graph.json") := rfl
example : model = {json.dumps(model)} := rfl
""")
    if not ok:
        raise Unread(f"the claim is about another source or model: {' '.join(said.split())[:300]}")
    ok, said = lean(build, program, cwd, proof, "Claimed", (HERE / "Claimed.lean").read_text())
    if not ok:
        raise Unread(f"Claimed.lean: {said[:1000]}")
    asked = needs(options)
    ok, said = lean(build, program, cwd, proof, "Said",
                    f"import Claimed\n{OPTIONS}\n#eval Origin.auditOf `Proof `result {asked} \"result\"\n")
    claim = one("CLAIM", said)
    passed = ok and all(x in said.splitlines() for x in propose.AUDIT)
    form = None
    if (build / "lib/SymGeneral.olean").is_file():
        ok, said = lean(build, program, cwd, proof, "Form",
                        f"import SymGeneral\n{OPTIONS}\n#eval auditGeneralOf `Proof [`result] {asked} \"result\"\n")
        form = ok and one("GENERALITY", said).get(FORM) is True
    return Audited(claim["scope"], claim["constraints"], passed, form)
