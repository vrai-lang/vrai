"""Controls: what slean says never becomes a proof by itself.

    python3 -B recheck.py BUILD OUT LEAN DUMP WRITER

The stand-ins below take the place of slean in `prove.py`. The worst one is stock Lean with its kernel turned off, so it
accepts every piece and writes a good .olean for it. It is asked about a model that loses a unit of stock, with the
certificate of the model that does not. If that one is trusted the false claim passes even the audit, which is
the first control. With slean's place in `prove.py` the model must be open. With SLEAN_BIN the real one is asked too.
"""
import os
import runpy
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
prove = runpy.run_path(str(HERE / "prove.py"))
TARGET = "stock_ledger::large"
# Cancel returns no unit, so the units no longer sum to the stock.
SOUND, BROKEN = "if RETURN_UNIT { 1 } else { 0 }", "if RETURN_UNIT { 0 } else { 0 }"
SCREENED = "stock Lean does not accept what slean did"


def need(holds: bool, why: object) -> None:
    if not holds:
        raise SystemExit(str(why))


def stand_in(at: Path, body: str) -> Path:
    """A program in the place of a compiler. It answers for its name as stock Lean does."""
    at.write_text(f"#!/bin/sh\n{body}\n")
    at.chmod(0o755)
    return at


def attempt(paths: dict[str, Path], row: dict[str, str], label: str, broken: bool, **other: Path) -> tuple[Any, dict[str, Any]]:
    out = paths["out"] / label
    out.mkdir()
    model = prove["Model"](row, {**paths, "out": out, **other})
    if broken:
        text = (prove["ROOT"] / row["entry"]).read_text()
        need(text.count(SOUND) == 1, "the text to replace is not there once")
        hint = model.hint

        def swapped() -> None:
            """The certificate is that of the sound model, and the source is the other one."""
            hint()
            model.source("broken", text.replace(SOUND, BROKEN) + "\n" + (HERE / row["adds"]).read_text())
            (model.dir / "broken.json").replace(model.dir / "graph.json")

        model.hint = swapped
    return model, model.attempt()


def main() -> None:
    names = ("build", "out", "lean", "dump", "writer")
    paths = {k: Path(x).resolve() for k, x in zip(names, sys.argv[1:], strict=True)}
    paths["out"].mkdir(parents=True)
    row = {prove["named"](r): r for r in prove["v11"]["table"](HERE / "targets.tsv")}[TARGET]
    stock = f'"{paths["lean"]}"'
    asked = f'case "$1" in --*) exec {stock} "$@";; esac\n'
    trusting = stand_in(paths["out"] / "trusting", f'{asked}exec {stock} -Ddebug.skipKernelTC=true "$@"')
    failing = stand_in(paths["out"] / "failing", f"{asked}echo no; exit 1")
    killed = stand_in(paths["out"] / "killed", f"{asked}kill -9 $$")
    small = stand_in(paths["out"] / "small", f'{asked}exec {stock} "$@" -M100')
    prefix = paths["out"] / "prefix"
    prefix.mkdir()
    (prefix / "slean-release.json").write_text('{"tag": "v0-slean.0", "commit": "0123456789abcdef"}')
    posing = stand_in(paths["out"] / "posing", f'[ "$1" = --print-prefix ] && echo "{prefix}" && exit\nexec {stock} "$@"')
    found = []

    def says(label: str, record: dict[str, Any], outcome: str, detail: str) -> None:
        need(record["outcome"] == outcome and detail in record["detail"], (label, record))
        need(record["audit_roots"] == (1 if outcome == "safe" else 0), (label, record))
        found.append(f"{outcome}\t{label}: {record['detail'][:90]}")

    _, record = attempt(paths, row, "trusted", True, lean=trusting)
    says("a false claim, if a compiler without a kernel is trusted", record, "safe", "-")
    model, record = attempt(paths, row, "false", True, slean=trusting)
    says("the same claim, if that compiler only has slean's place", record, "open", SCREENED)
    need(list((model.dir / "slean").glob("*.olean")) and not (model.dir / "Proof.olean").exists(), "nothing was screened")
    for label, program, detail in [("slean fails", failing, "slean/"), ("slean is killed", killed, ": -9"),
                                   ("slean runs out of memory", small, "slean/")]:
        model, record = attempt(paths, row, label.replace(" ", "_"), False, slean=program)
        says(f"a true claim, {label}", record, "open", detail)
        need(not (model.dir / "Proof.olean").exists(), (label, "there is a proof"))
    _, record = attempt(paths, row, "posing_as_stock", False, lean=posing)
    says("a true claim, slean in the place of stock Lean", record, "open", "is not stock Lean")
    real = {"slean": Path(os.environ["SLEAN_BIN"]).resolve()} if os.environ.get("SLEAN_BIN") else {}
    for label, program in [("a stand-in", {"slean": trusting}), *([("slean", real)] if real else [])]:
        _, record = attempt(paths, row, f"true_{label.replace(' ', '_')}", False, **program)
        says(f"a true claim, screened by {label}", record, "safe", "-")
        need(all(record[k] != "-" for k in ("compiler", "slean", "memory_mb", "slean_s", "recheck_s")), record)
    if real:
        _, record = attempt(paths, row, "false_slean", True, **real)
        says("the false claim, screened by slean", record, "open", "slean/")
    print("\n".join(found))
    print(len(found), "controls passed" + ("" if real else ", without a real slean"))


if __name__ == "__main__":
    main()
