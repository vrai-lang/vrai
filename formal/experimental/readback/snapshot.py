"""Prepare the read-back proof from this checkout and the retained Rust inputs."""
from __future__ import annotations

from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
FRONT = HERE.parent / "f0029"
SEM = HERE.parent / "semantics"
ROLES = ("tail", "zero", "one_proc", "two_procs", "three_rms")
# These roots include adversarial tests. They must never become issuer imports.
CHECKS = {"ReadBackChecks": 19, "ReadBackAudit": 17, "ReadBackProductionChecks": 19,
          "ReadBackEvidenceChecks": 22, "ReadBackTranslationChecks": 17,
          "ReadBackBoundChecks": 13, "ReadBackObserved": 11, "ReadBackPaths": 18,
          "ReadBackTransfer": 20, "ReadBackReplay": 8, "ReadBackRefusals": 8,
          "ReadBackFirewall": 0, "ReadBackReceiptChecks": 19,
          "ReadBackOutcomeChecks": 13, "ReadBackStatementAudit": 0}


def specialization(step: str, role: str, scope: str) -> str:
    return ((HERE / f"ReadBack{step}.lean.in").read_text()
            .replace("@MODEL@", role.lower()).replace("@ROLE@", role)
            .replace("@NAMESPACE@", scope)
            .replace("@EXACT_GRAPH@", role.lower() + "Input.exactGraph," if scope == "Tests" else "")
            .replace("@SITES@", "import ReadBackSites\n" if scope == "Tests" else ""))


def substitution(module: str, origin: str) -> str:
    return ((HERE / "ReadBackSubstitute.lean.in").read_text()
            .replace("@INPUT@", module).replace("@ORIGIN@", origin))


def proposals(header: str, scope: str, graph: str) -> str:
    return ((HERE / "ReadBackProposals.lean.in").read_text().replace("@HEADER@", header)
            .replace("@NAMESPACE@", scope).replace("@GRAPH@", graph))


def checker_modules(role: str, scope: str) -> dict[str, str]:
    result = {}
    for step in ("Decl", "Sweep", "Publish", "Translate"):
        text = specialization(step, role, scope)
        if step in ("Publish", "Translate"):
            result[f"ReadBack{step}{role}"] = text
        else:
            for mode in ("Plain", "Recorded"):
                case = role + mode
                result[f"ReadBack{step}{case}"] = text.replace("@CASE@", case).replace(
                    "@RECORD@", str(mode == "Recorded").lower())
    return result


def specializations() -> dict[str, str]:
    result = {"ReadBackSubstitute": substitution("ReadBackIndependent", "SourceSem.Fixtures")}
    result["ReadBackProposals"] = proposals("ReadBackIndependent", "Tests",
                                           "pure SourceSem.Fixtures.writeRead")
    for role in ("Tail", "Zero"):
        result.update(checker_modules(role, "Tests"))
    return result


def snapshot() -> tuple[dict[str, str], dict[str, list[str]]]:
    audit = runpy.run_path(str(FRONT / "rust_imports.py"))
    parser = runpy.run_path(str(SEM / "firewall.py"))
    parser["COMMANDS"].add("run_cmd")
    templates = specializations()
    sources: dict[str, str] = {}
    edges: dict[str, list[str]] = {}

    def visit(name: str) -> None:
        if name in edges:
            return
        if name in templates:
            text = templates[name]
        else:
            if name.startswith("ReadBack"):
                path = HERE / (name + ".lean")
            else:
                origin = HERE.parent / "scope" if name.startswith("Scope") else SEM
                path = audit["source"](name, origin)
            if path.resolve() != path or not path.is_relative_to(FORMAL):
                raise ValueError(f"indirect module {name}")
            text = path.read_text()
        edges[name] = sorted(audit["project"](parser["imports"](text)))
        sources[name] = text
        for dep in edges[name]:
            visit(dep)

    for name in CHECKS:
        visit(name)
    # The statement must remain independent of all input and control modules.
    allowed = set((HERE / "receipt.modules").read_text().splitlines())
    audit["check"]({"ReadBackReading"}, edges, allowed)
    planted = {**edges, "ReadBackChecked": [*edges["ReadBackChecked"], "ReadBackIndependent"]}
    try:
        audit["check"]({"ReadBackReading"}, planted, allowed)
    except ValueError as exc:
        if "ReadBackIndependent" not in str(exc):
            raise
    else:
        raise ValueError("fixture entered the generic statement closure")
    if templates.keys() - sources.keys():
        raise ValueError("unused proof template")
    return sources, edges


def manifest(sources: dict[str, str]) -> str:
    return "".join(f"{sha256(sources[n].encode()).hexdigest()}  {n.replace('.', '/')}.lean\n"
                   for n in sorted(sources))


def stage(out: Path, packets: Path) -> None:
    sources, edges = snapshot()
    pins = HERE / "snapshot.sha256"
    if manifest(sources) != pins.read_text():
        raise ValueError("source inventory differs from snapshot.sha256")
    out.mkdir(mode=0o700)
    for name, text in sources.items():
        dest = out / (name.replace(".", "/") + ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(text)
    for role in ROLES:
        (out / role).mkdir()
        shutil.copyfile(packets / role / "rust-run.json", out / role / "rust-run.json")
    shutil.copyfile(HERE / "receipt.modules", out / "receipt.modules")
    shutil.copyfile(pins, out / "sources.sha256")
    (out / "order").write_text("".join(n.replace(".", "/") + "\n"
                                       for n in TopologicalSorter(edges).static_order()))
    (out / "audits").write_text("".join(f"{n} {c}\n" for n, c in CHECKS.items()))


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: snapshot.py NEW-DIRECTORY CAPTURE-DIRECTORY")
    stage(Path(sys.argv[1]), Path(sys.argv[2]))

