"""Compare predicate and callback binding with Spock, including the quantified two-state reader."""
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TWO = runpy.run_path(str(HERE.parents[2] / "v11_twostate/run.py"))
ROOT = TWO["ROOT"]


def engine(spock: Path, entry: str, model: str, expected: str) -> int:
    run = subprocess.run([spock, "check", entry, "--model", model, "--json", "--no-cache"],
                         cwd=ROOT, capture_output=True, timeout=90)
    [result] = [json.loads(line) for line in run.stdout.splitlines()]
    assert result["model"] == model and result["outcome"]["kind"] == expected, result
    assert not result["unchecked"] and result["distinct"] and (run.returncode == 0) == (expected == "ok"), result
    return result["distinct"]


def controls(spock: Path, guarded: Path) -> None:
    lane = TWO["Lane"](sys.argv[1:5])
    entry = str((HERE / "pairs.spock").relative_to(ROOT))
    env = dict(os.environ, HOME=str(lane.out), ELAN_HOME=os.environ.get("ELAN_HOME", str(Path.home() / ".elan")))

    def certificate(source: str, model: str, kind: str, constrained: bool = False) -> tuple[dict, int]:
        states = engine(spock, source, model, kind)
        run = subprocess.run([spock, "check", source, "--model", model, "--experimental-source-certificate"],
                             env=env, cwd=ROOT, capture_output=True, timeout=3600)
        record = json.loads(run.stdout)
        result = record["result"]
        print(model, kind, states, result["status"], result.get("engine"), flush=True)
        assert record["model"] == model and record["unsigned"] and result.get("receipt"), record
        assert "experimental-predicate-patterns" in record["profile"], record
        if kind == "ok":
            status = "verified-full-constrained" if constrained else "verified-full"
            assert result["status"] == status and run.returncode == 0, result
        else:
            assert result["status"] == "refuted" and run.returncode == 1, result
        return result, states

    for reader, good, bad, failure in (
        ("temporal", "ordered", "reversed", "invariant"),
        ("past", "remembers", "forgets", "property"),
        ("branching", "can_visit", "too_far", "property"),
        ("confined", "forward", "stays", "step_property"),
    ):
        for model, kind in ((good, "ok"), (bad, failure)):
            result, _ = certificate(entry, model, kind, reader == "confined")
            assert reader in result and result["engine"] == "finite", result
            [prop] = result[reader]["properties"]
            position = 3 if reader == "confined" else 2
            assert prop["index"] == 0 and not prop["open"] and prop["position"] == position, prop
            if kind != "ok":
                assert result["failure"] == {"propertyFalse": dict(position=position, index=0)}, result
                if reader == "confined":
                    assert [s["at_"] for s in result[reader]["trace"]] == [0, 1, 2], result

    history = str((HERE / "history.spock").relative_to(ROOT))
    for model, kind in (("many", "ok"), ("late", "property")):
        result, states = certificate(history, model, kind)
        assert result["receipt"]["statement"] == "PastStatementV11.Claim", result
        [prop] = result["past"]["properties"]
        assert not prop["open"] and prop["position"] == 2 and prop["index"] == 0, prop
        if kind == "ok":
            assert states == 16384 and result["engine"] == "induction", result
        else:
            assert result["failure"] == {"propertyFalse": dict(position=2, index=0)}, result

    for stem, model, kind in (
        ("direct", "prefix", "ok"), ("direct", "fault", "error"), ("direct", "miss", "invariant"),
        ("collections", "collections", "ok"), ("collections", "kept", "ok"),
        ("collections", "order", "invariant"), ("collections", "multiplicity", "invariant"),
        ("collections", "keys", "invariant"),
    ):
        result, states = certificate(str((HERE / f"{stem}.spock").relative_to(ROOT)), model, kind)
        if stem == "direct" and kind == "ok":
            assert states == 12500 and result["engine"] == "induction", result
        if kind != "ok":
            failure = "predicateFault" if kind == "error" else "predicateFalse"
            assert result["failure"] == {failure: {"slot": 0}}, result

    lane.library()
    other = str((HERE.parent / "imports/patterns.spock").relative_to(ROOT))
    for source, model, expected in ((entry, "indexed", "ok"), (entry, "shadowed", "ok"),
                                    (entry, "swapped", "step_property"), (other, "guarded", "ok")):
        engine(guarded if source == other else spock, source, model, expected)
        [row] = TWO["swept"](lane, lane.out, source, model)
        print(*row, flush=True)
        word = "holds" if expected == "ok" else "refuted"
        assert row[2].split()[0].rstrip(",") == word and row[2].endswith(", checked"), row


if __name__ == "__main__":
    controls(Path(sys.argv[5]).resolve(), Path(sys.argv[6]).resolve())
