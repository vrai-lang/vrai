"""Experimental. Ask Spock for a trace, then replay every renaming in the kernel."""
import argparse
import json
from pathlib import Path
import subprocess

from experimental import HEADER, LIMIT, Tools, prove
from filtered import filtered
from prove import ENGINE_SECONDS


def traces(tools: Tools, spock: Path, d: Path, spec: str) -> str:
    result = filtered(tools, d, spec, join=False)
    if result == "conditional":
        reader, context = "Rename.readFiltered", "context"
        quote, theorem, conclusion = "filteredFactors", "replay", "TraceResult"
    else:
        # The ordinary reader requires zero constraints. A rejected
        # constraint cannot be bypassed by proving the ordinary law.
        plain = prove(tools, d / "plain", spec, join=False)
        if plain != "conditional":
            return f"{result} / {plain}"
        d = d / "plain"
        reader, context = "Rename.read", "context.base"
        quote, theorem, conclusion = "plainFactors", "replayPlain", "PlainTrace"
    src, model = spec.rsplit("::", 1)
    run = subprocess.run(
        [spock, "check", Path(src).resolve(), "--model", model, "--json", "--no-cache",
         "--ignore-expect", "--workers", "2"],
        capture_output=True, timeout=ENGINE_SECONDS,
    )
    (d / "engine.json").write_bytes(run.stdout)
    report = json.loads(run.stdout)
    kind = report["outcome"]["kind"]
    if not report.get("trace") or kind in {"property", "step_property"}:
        return f"no state witness ({kind})"
    (d / "Search.lean").write_text("import V11Search\ndef main := F0.V11.Search.main\n")
    replay = tools.run(d, "Search", "graph.json", model, str(LIMIT), "engine.json")
    outcome = replay.splitlines()[-1]
    if not outcome.startswith("violation\t"):
        return f"witness rejected ({outcome})"
    (d / "Data.lean").write_text(f"""import Result
import RenamePlainTrace
import V11Cert
{HEADER}
def context : Context := ⟨program% "graph.json" "{model}", filters% "graph.json" "{model}"⟩
def factors : List Rename.Factor := {quote}% "graph.json" "{model}"
def trace : List V := trace% "cert.json"
def failure : SourceSem.Failure := failure% "cert.json"
theorem bound : BoundC graph model context.base.scope context := ⟨kernel_rfl%, rfl⟩
theorem setting : {reader} graph model = .ok ({context}, factors) := kernel_rfl%
def candidates := trace :: Rename.images factors trace
#eval IO.println candidates.length
""")
    count = int(tools.run(d, "Data"))
    imports = []
    result = f"(Rename.finished (i := {count}) kernel_rfl%)"
    for index in reversed(range(count)):
        name = f"Part{index}"
        (d / f"{name}.lean").write_text(f"""import Data
{HEADER}
theorem part{index} : Rename.Piece context candidates failure {index} :=
  (kernel_rfl% : ((candidates.drop {index}).take 1).all (fun vs => brokenC context vs failure) = true)
""")
        tools.run(d, name)
        imports.append(f"import {name}")
        result = f"(Rename.combine part{index} {result})"
    (d / "Trace.lean").write_text("\n".join(imports) + f"""
{HEADER}
theorem allChecked : Rename.Rest context candidates failure 0 := {result}
theorem violation : Rename.{conclusion} graph model names context.base.scope trace failure :=
  Rename.{theorem} supplement bound setting kernel_rfl% (Rename.complete kernel_rfl% allChecked)
""")
    tools.run(d, "Trace")
    tools.audit(d, "Trace", "violation", f"Rename.{theorem}", "broken_sound", reader=reader)
    return "replayed " + "\t".join(outcome.split("\t")[:2])


def main() -> None:
    args = argparse.ArgumentParser(description=__doc__)
    for name in ("build", "out", "lean", "dump", "spock"):
        args.add_argument(name, type=Path)
    args.add_argument("models", nargs="+", metavar="FILE.spock::MODEL")
    options = args.parse_args()
    tools = Tools(options.lean.resolve(), options.build.resolve() / "lib", options.dump.resolve())
    options.out.mkdir(parents=True)
    for i, spec in enumerate(options.models):
        outcome = traces(tools, options.spock.resolve(), options.out.resolve() / str(i), spec)
        print(spec, outcome, sep="\t", flush=True)


if __name__ == "__main__":
    main()
