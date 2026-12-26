"""Extra opt-in check for the stricter quantifier evaluation in RFD0007."""
import argparse
from pathlib import Path

from experimental import HEADER, Tools, partitions, prove
from symbolic import symbolic
from entry import startup
from eager_maps import check_requests
from statement import statement


def compare(tools: Tools, d: Path, spec: str) -> str:
    result = prove(tools, d, spec, join=True)
    if not result.startswith("joined safe\t"):
        return result

    # The candidate is diagnostic only. Replay *every* node of the same
    # closure, including internal nodes, before reporting agreement.
    (d / "CheckLoops.lean").write_text("""import States
import RenameEagerCert
open F0.V11
def main (_ : List String) : IO Unit := do
  IO.println (t.every (Rename.Eager.agrees program))
""")
    answer = tools.run(d, "CheckLoops", "check")
    if answer == "false":
        return "refused eager evaluation"
    if answer != "true":
        raise RuntimeError(answer[:500])

    count = int(result.split("\t")[1])
    leaves, inner = partitions(count)
    combined = "import Joined\n"
    for p in leaves:
        (d / f"Loop{p}.lean").write_text(f"""import States
import RenameEagerCert
{HEADER}
theorem e{p} : t{p}.every (Rename.Eager.agrees program) = true := kernel_rfl%
""")
        tools.run(d, f"Loop{p}")
        combined += f"import Loop{p}\n"
    combined += HEADER
    for p in inner:
        combined += f"""theorem e{p} : t{p}.every (Rename.Eager.agrees program) = true :=
  Rename.Eager.node e{p}0 (kernel_rfl% : Rename.Eager.agrees program v{p} = true) e{p}1
"""
    (d / "Eager.lean").write_text(combined + """
theorem eager : Rename.Combined graph model names .finite program.scope ∧
    Rename.Eager.Checked graph model names :=
  ⟨joined, Rename.Eager.checked joined.2 (Rename.Eager.byTree kernel_rfl% kernel_rfl% c e)⟩
""")
    tools.run(d, "Eager")
    tools.audit(d, "Eager", "eager", "Rename.Eager.ofTree", "Rename.Eager.laws", "closedR")
    return f"eager {result}"


def induction(tools: Tools, auto: Path, native: Path, d: Path, spec: str) -> str:
    result = symbolic(tools, auto, native, d, spec)
    if result != "joined by induction":
        return result
    [proof] = d.glob("*/proof/*/Symmetry.olean")
    case = proof.parent
    (case / "Eager.lean").write_text(f"""import Symmetry
import RenameEager
{HEADER}
theorem eager : Rename.Eager.Checked graph model factors :=
  Rename.Eager.checked joined (Rename.Eager.byEquality kernel_rfl%)
""")
    tools.run(case, "Eager")
    (case / "EagerAudit.lean").write_text("""import Eager
import SymAudit
#eval auditSym `eager [``result, ``F0.V11.Rename.Eager.byEquality,
  ``F0.V11.Rename.Eager.laws, ``F0.V11.Rename.symmetric, ``F0.V11.readC] "eager"
""")
    log = " ".join(tools.run(case, "EagerAudit").split())
    if "SYMBOLIC eager: closures 0" not in log or "legacy 0/0, search 0/0" not in log:
        raise RuntimeError(log[:300])
    return f"eager {result}"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("build", "out", "lean", "dump"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--induction", nargs=2, type=Path, metavar=("AUTO", "NATIVE"))
    parser.add_argument("--startup", action="store_true", help="also check bindings, assumptions and init")
    parser.add_argument("--statement", action="store_true",
                        help="experimental source claim, including startup and all other omissions")
    parser.add_argument("--requests", action="store_true",
                        help="experimental finite statement with eager refinement checks")
    parser.add_argument("models", nargs="+")
    args = parser.parse_args()
    if args.requests and args.induction:
        parser.error("--requests needs a finite closure")
    args.out.mkdir(parents=True)
    extra = (args.induction[0].resolve() / "lib",) if args.induction else ()
    tools = Tools(args.lean.resolve(), args.build.resolve() / "lib", args.dump.resolve(), extra)
    for i, spec in enumerate(args.models):
        d = args.out.resolve() / str(i)
        if args.induction:
            auto, native = (x.resolve() for x in args.induction)
            outcome = induction(tools, auto, native, d, spec)
        else:
            outcome = compare(tools, d, spec)
        if args.startup or args.statement or args.requests:
            outcome = startup(tools, d, outcome, bool(args.induction))
        if args.statement or args.requests:
            outcome = statement(tools, d, outcome, bool(args.induction))
        if args.requests:
            outcome = check_requests(tools, d, outcome)
        print(spec, outcome, sep="\t", flush=True)


if __name__ == "__main__":
    main()
