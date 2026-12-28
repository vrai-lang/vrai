"""Controls: true invariants that are not inductive must not give a proof.

    python3 -B weak.py BUILD OUT LEAN DUMP WRITER

For each model below the writer gets a hint without the part that makes the invariant inductive, and must
say that something is lost. The writer is untrusted, so the kernel then judges the certificate of the full
hint with the predicates of that hint taken away, and proves that the check is false.
"""
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
prove = runpy.run_path(str(HERE / "prove.py"))
# Model, files with the weaker hint, its name.
WEAK = [("simple::eight", ["controls/weak_simple.spock"], "weak_simple"),
        ("chameneos::four", ["hints/chameneos.spock", "controls/weak_chameneos.spock"], "weak_chameneos")]


def weak(paths: dict[str, Path], row: dict[str, str], files: list[str], hint: str) -> str:
    model = prove["Model"](row, paths)
    model.hint()
    adds = [] if row["adds"] == "-" else [row["adds"]]
    model.graph("weak", *adds, *files)
    options = [] if row["options"] == "-" else row["options"].split()
    try:
        model.run("weakhint", ["graph.json", row["model"], "weak.json", hint, "weakcert.json", *options], None)
    except RuntimeError as error:
        if " is lost" not in str(error):
            raise
        failure = model.diagnosis("weakcert.json", names=[])
        if not failure or failure["phase"] != "step" or (model.dir / "weakcert.json").exists():
            raise
        # Dropping a fact has no predicate index. Dropping the first
        # invariant does, even if the writer reports a misleading message.
        if hint == "weak_simple":
            if failure["lost"] != {"invariant": 0, "clause": 0}:
                raise
        elif failure["lost"] is not None or failure["obligation"] != "a fact is lost":
            raise
    else:
        raise SystemExit(f"{row['model']}: the weaker hint gave a certificate")
    model.data()
    model.module("Weak", f"""import Data
{prove["HEADER"]}
theorem full : stepOwn context hint step 0 0 0 0 = true := kernel_rfl%
theorem refused : stepCheck context {{ hint with preds := [] }} step = false := kernel_rfl%
""")
    return f"refused\t{prove['named'](row)} with only {hint}"


def main() -> None:
    names = ("build", "out", "lean", "dump", "writer")
    paths = {k: Path(x).resolve() for k, x in zip(names, sys.argv[1:], strict=True)}
    paths["out"].mkdir(parents=True)
    rows = {prove["named"](r): r for r in prove["v11"]["table"](HERE / "targets.tsv")}
    for name, files, hint in WEAK:
        print(weak(paths, rows[name], files, hint), flush=True)
    print(len(WEAK), "weak hints refused")


if __name__ == "__main__":
    main()
