"""An opt-in experiment. Prove a conditional renaming law or join it to finite safety.

Search and the engine do not participate in the proof. No coverage verdicts.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from dataclasses import dataclass

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "v11"))

from prove import HEADER, LIMIT, PROOF_SECONDS, SEARCH_SECONDS, turns  # noqa: E402


@dataclass(frozen=True)
class Tools:
    lean: Path
    lib: Path
    dump: Path
    extra: tuple[Path, ...] = ()

    def run(self, d: Path, name: str, *args: str) -> str:
        flags = ["--run", f"{name}.lean", *args] if args else ["-o", f"{name}.olean", f"{name}.lean"]
        result = subprocess.run(
            [self.lean, "-j1", "-M8000", "-s262144", "-DwarningAsError=true", *flags],
            cwd=d, env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (d, self.lib, *self.extra)))),
            capture_output=True, text=True, timeout=SEARCH_SECONDS if args else PROOF_SECONDS,
        )
        (d / f"{name}.log").write_text(result.stdout + result.stderr)
        if result.returncode and not (
            name == "Search" and result.returncode == 1 and result.stdout.splitlines() and
            result.stdout.splitlines()[-1].startswith(("large\t", "refused\t", "gap\t", "hidden\t"))
        ):
            raise RuntimeError(f"{name} exited {result.returncode} {result.stdout[:900]} {result.stderr[:300]}")
        return result.stdout.strip()

    def audit(self, d: Path, module: str, theorem: str, *names: str, reader: str = "Rename.read") -> None:
        needs = ", ".join(f"``F0.V11.{n}" for n in [reader, "readC", *names])
        (d / "Audit.lean").write_text(f"""import {module}
import V11OrbitAudit
#eval auditOrbit ``{theorem} [{needs}] "{theorem}"
""")
        log = " ".join(self.run(d, "Audit").split())
        if not re.search(rf"AUDIT {theorem}: axioms \[[^\]]*\], legacy 0/0, search 0/0", log):
            raise RuntimeError(f"missing audit {log[:300]}")


def export(tools: Tools, d: Path, spec: str) -> str:
    path, model = spec.rsplit("::", 1)
    if not re.fullmatch(r"\w+", model):
        raise ValueError(spec)
    src = Path(path).resolve(strict=True)
    d.mkdir()
    graph = subprocess.check_output([tools.dump, f"{src.parent.name}/{src.name}"],
                                    cwd=src.parent.parent, timeout=90)
    (d / "graph.json").write_bytes(graph)
    return model


def prove(tools: Tools, d: Path, spec: str, join: bool) -> str:
    model = export(tools, d, spec)
    (d / "Probe.lean").write_bytes((HERE / "Probe.lean").read_bytes())
    probe = tools.run(d, "Probe", "graph.json", model)
    preamble = f"""import RenameQuote
import CanonicalQuote
{HEADER}
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
"""
    if not probe:
        raise RuntimeError("no probe output")
    if probe.splitlines()[-1].startswith("refused "):
        (d / "Result.lean").write_text(preamble + """
theorem refused : Rename.candidate graph model = false := kernel_rfl%
""")
        tools.run(d, "Result")
        tools.audit(d, "Result", "refused")
        *factors, refusal = probe.splitlines()
        return " ".join([refusal, *factors])
    if probe.splitlines()[-1] != "candidate":
        raise RuntimeError(probe)
    (d / "Result.lean").write_text(preamble + f"""
def names : List Grouping := groupings% "graph.json" "{model}"
theorem supplement : Rename.Supplement graph model names := Rename.checked kernel_rfl%
theorem noOmission : (Rename.check graph model names.tail).isSome = false := kernel_rfl%
""")
    tools.run(d, "Result")
    tools.audit(d, "Result", "supplement", "Rename.symmetric")
    if not join:
        return "conditional"
    (d / "Search.lean").write_text("import V11RefineSearch\ndef main := F0.V11.Search.mainR\n")
    report = tools.run(d, "Search", "graph.json", model, str(LIMIT), "cert.json")
    outcome = report.splitlines()[-1]
    if not outcome.startswith("safe\t"):
        return f"conditional only ({outcome})"
    finite(tools, d, model, int(outcome.split("\t")[1]))
    return f"joined {outcome}"


def partitions(count: int) -> tuple[list[str], list[str]]:
    """Split the certificate's balanced tree as in v11/prove.py."""
    depth = max(0, count.bit_length() // 2 - 1)
    leaves = turns(depth)
    inner = [p for level in reversed(range(depth)) for p in turns(level)]
    return leaves, inner


def finite(tools: Tools, d: Path, model: str, count: int) -> None:
    """Split the certificate's balanced tree halfway down, as in v11/prove.py.

    Both checks cover the same complete tree. Only their unit of compilation
    changes. Each inner node needs its own state and refinement proofs too.
    """
    leaves, inner = partitions(count)
    data = f"""import Result
import V11RefineQuote
{HEADER}
def context : RefineContext := refine% "graph.json" "{model}"
theorem same : BoundR graph model .finite context.steps.context.base.scope context :=
  ⟨kernel_rfl%, rfl⟩
def program := context.steps.context.base
"""
    data += "".join(f'def t{p} : Tree := subtree% "cert.json" "{p}"\n' for p in leaves)
    data += "".join(f'def v{p} : V := treeroot% "cert.json" "{p}"\n'
                    f'def t{p} : Tree := .node t{p}0 v{p} t{p}1\n' for p in inner)
    (d / "States.lean").write_text(data)
    tools.run(d, "States")
    for p in leaves:
        (d / f"Part{p}.lean").write_text(f"""import States
{HEADER}
theorem c{p} : Clean program t t{p} := (kernel_rfl% : clean program t t{p} = true)
theorem m{p} : Refines context t t{p} := (kernel_rfl% : t{p}.every (goodR context t) = true)
""")
        tools.run(d, f"Part{p}")
    joined = "".join(f"import Part{p}\n" for p in leaves) + HEADER
    for p in inner:
        joined += f"""theorem c{p} : Clean program t t{p} :=
  Clean.node c{p}0 (kernel_rfl% : good program t v{p} = true) c{p}1
theorem m{p} : Refines context t t{p} :=
  Refines.node m{p}0 (kernel_rfl% : goodR context t v{p} = true) m{p}1
"""
    (d / "Joined.lean").write_text(joined + """
theorem safety : SafeR graph model .finite context.steps.context.base.scope :=
  closedR (all := t) same ⟨rfl, rfl⟩ kernel_rfl% c kernel_rfl% m
theorem joined : Rename.Combined graph model names .finite context.steps.context.base.scope :=
  Rename.applyRefinement supplement safety
""")
    tools.run(d, "Joined")
    tools.audit(d, "Joined", "joined", "Rename.symmetric", "Rename.product", "readR", "closedR")


def main() -> None:
    args = argparse.ArgumentParser(description=__doc__)
    for name in ("build", "out", "lean", "dump"):
        args.add_argument(name, type=Path)
    args.add_argument("--join", action="store_true", help="also try an existing finite proof of safety")
    args.add_argument("models", nargs="+", metavar="FILE.spock::MODEL")
    options = args.parse_intermixed_args()
    tools = Tools(options.lean.resolve(), options.build.resolve() / "lib", options.dump.resolve())
    options.out.mkdir(parents=True)
    failed = False
    for i, spec in enumerate(options.models):
        try:
            outcome = prove(tools, options.out.resolve() / str(i), spec, options.join)
        except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
            failed = True
            outcome = f"ERROR {exc}"
        print(spec, outcome, sep="\t", flush=True)
    raise SystemExit(int(failed))


if __name__ == "__main__":
    main()
