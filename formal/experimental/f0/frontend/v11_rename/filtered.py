"""Experimental conditional symmetry under state constraints. No coverage verdicts."""
import argparse
from pathlib import Path

from experimental import HEADER, HERE, LIMIT, Tools, export


def filtered(tools: Tools, d: Path, spec: str, join: bool) -> str:
    model = export(tools, d, spec)
    (d / "FilterProbe.lean").write_bytes((HERE / "FilterProbe.lean").read_bytes())
    probe = tools.run(d, "FilterProbe", "graph.json", model)
    preamble = f"""import RenameFiltered
import CanonicalQuote
{HEADER}
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
"""
    if probe.splitlines()[-1].startswith("refused "):
        (d / "Result.lean").write_text(preamble + """
theorem refused : Rename.filteredCandidate graph model = false := kernel_rfl%
""")
        tools.run(d, "Result")
        tools.audit(d, "Result", "refused", reader="Rename.readFiltered")
        return " ".join(reversed(probe.splitlines()))
    if probe.splitlines()[-1] != "candidate":
        raise RuntimeError(probe)
    (d / "Result.lean").write_text(preamble + f"""
def names : List Grouping := filteredNames% "graph.json" "{model}"
theorem supplement : Rename.FilteredSupplement graph model names := Rename.filteredChecked kernel_rfl%
theorem noOmission : (Rename.checkFiltered graph model names.tail).isSome = false := kernel_rfl%
""")
    tools.run(d, "Result")
    tools.audit(d, "Result", "supplement", "Rename.filteredSymmetry", reader="Rename.readFiltered")
    if not join:
        return "conditional"
    (d / "Search.lean").write_text("import V11Search\ndef main := F0.V11.Search.main\n")
    report = tools.run(d, "Search", "graph.json", model, str(LIMIT))
    outcome = report.splitlines()[-1]
    if not outcome.startswith("safe\t"):
        return f"conditional only ({outcome})"
    (d / "Joined.lean").write_text(f"""import Result
import V11Cert
{HEADER}
def context : Context := ⟨program% "graph.json" "{model}", filters% "graph.json" "{model}"⟩
def states : Tree := subtree% "cert.json" ""
theorem same : BoundC graph model context.base.scope context := ⟨kernel_rfl%, rfl⟩
theorem safe : SafeC graph model context.base.scope :=
  safeC same (all := states) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)
theorem verified : SafeC graph model context.base.scope ∧
    ∃ c fs, Rename.readFiltered graph model = .ok (c, fs) ∧ fs.map Prod.fst = names ∧
      c.Filtered ∧ ∀ a ∈ fs, Rename.FilterLaw c a.2.1 a.2.2 :=
  Rename.joined supplement safe
""")
    tools.run(d, "Joined")
    tools.audit(d, "Joined", "verified", "Rename.filteredSymmetry", "closedC", reader="Rename.readFiltered")
    return "joined " + "\t".join(outcome.split("\t")[:2])


def main() -> None:
    args = argparse.ArgumentParser(description=__doc__)
    for name in ("build", "out", "lean", "dump"):
        args.add_argument(name, type=Path)
    args.add_argument("--join", action="store_true", help="also try an existing finite proof of safety")
    args.add_argument("models", nargs="+", metavar="FILE.spock::MODEL")
    options = args.parse_intermixed_args()
    tools = Tools(options.lean.resolve(), options.build.resolve() / "lib", options.dump.resolve())
    options.out.mkdir(parents=True)
    for i, spec in enumerate(options.models):
        outcome = filtered(tools, options.out.resolve() / str(i), spec, options.join)
        print(spec, outcome, sep="\t", flush=True)


if __name__ == "__main__":
    main()
