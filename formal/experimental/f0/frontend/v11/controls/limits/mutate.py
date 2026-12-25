"""Put each old limit back, or break what replaced it, and see that the models of ../limits.spock notice.

    python3 -B mutate.py BUILD OUT LEAN DUMP

BUILD has V11Search. OUT must not exist yet. Every change is of one place in V11Core or V11Elab. All that depends on it is
compiled again, the model is searched, and its result must be the one named here, which is not the right one. No
claim is made from any of it.
"""
import os
import shutil
import subprocess
import sys
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
LANE = HERE.parent.parent
sys.path.insert(0, str(LANE))
import build  # noqa: E402

BUILD, OUT, LEAN, DUMP = (Path(x).resolve() for x in sys.argv[1:5])


class Change(NamedTuple):
    name: str
    module: str
    old: str
    new: str
    results: dict[str, str]


RIGHT = {"ranged": "safe", "ranged_bad": "violation", "near": "safe", "subsets": "safe", "tables": "safe", "sets": "safe",
         "partial": "safe", "some_keys": "safe", "some_keys_bad": "violation", "deep": "safe", "many_subsets": "gap set budget"}
LISTED = ".ok (.list ((List.range ((if inclusive then b + 1 else b) - a).toNat).map"
CHANGES = [
    Change("a range of at most 4,096", "V11Core", LISTED,
           "if 4096 < ((if inclusive then b + 1 else b) - a).toNat then bad \"set budget\" else\n  " + LISTED,
           {"ranged": "gap set budget", "ranged_bad": "gap set budget", "near": "gap set budget"}),
    Change("a range without its last number", "V11Core", LISTED, LISTED.replace(".toNat).map", ".toNat.pred).map"),
           {"ranged_bad": "safe"}),
    Change("the subsets of 12 elements", "V11Core", "def mostSubsetsOf : Nat := 54", "def mostSubsetsOf : Nat := 12",
           {"subsets": "gap set budget"}),
    Change("4,096 maps", "V11Core", "def mostMaps : Nat := 36028797018963967", "def mostMaps : Nat := 4096",
           {"tables": "gap set budget"}),
    Change("1,024 steps", "V11Core", "def budget : Nat := 1099511627776", "def budget : Nat := 1024", {"deep": "gap fuel"}),
    Change("a binder over the sets of 12 values", "V11Elab", "if Nat.ble k 20 then pure (2 ^ k)", "if Nat.ble k 12 then pure (2 ^ k)",
           {"sets": "refused gap: binder budget"}),
    # The old reader. It calls a false property safe.
    Change("a binder over the maps with every key", "V11Elab",
           "pure ((List.range (ks.length + 1)).flatMap fun n => (someMaps vs n ks).map V.list)",
           "pure ((someMaps vs ks.length ks).map V.list)", {"some_keys": "violation", "some_keys_bad": "safe"}),
]


def verdict(lib: Path, graph: Path, model: str) -> str:
    d = graph.parent
    (d / "Run.lean").write_text("import V11Search\ndef main := F0.V11.Search.main\n")
    r = subprocess.run([LEAN, "-j1", "-s262144", "--run", "Run.lean", graph, model, "300"], cwd=d, capture_output=True, text=True,
                       timeout=600, env=dict(os.environ, LEAN_PATH=str(lib)))
    said = (r.stdout.strip().splitlines() or [r.stderr[-300:]])[-1].split("\t")
    return said[0] if said[0] in ("safe", "violation") else " ".join(said)


def main() -> None:
    OUT.mkdir()
    graph = OUT / "limits.json"
    graph.write_bytes(subprocess.run([DUMP, "limits.spock"], cwd=HERE.parent, capture_output=True, check=True, timeout=30).stdout)
    bad = 0
    for model, want in RIGHT.items():
        found = verdict(BUILD / "lib", graph, model)
        bad += found != want
        print("ok" if found == want else "FAILED", "unchanged", model, found, sep="\t", flush=True)
    for i, change in enumerate(CHANGES):
        text = build.locate(change.module).read_text()
        if text.count(change.old) != 1:
            raise SystemExit(f"{change.module} has {text.count(change.old)} of {change.old!r}")
        d, sources = OUT / str(i), OUT / f"{i}-src"
        shutil.copytree(BUILD, d)
        sources.mkdir()
        (sources / f"{change.module}.lean").write_text(text.replace(change.old, change.new))
        build.ROOTS.insert(0, sources)
        build.build(d, LEAN, ["V11Search"], 4)
        build.ROOTS.pop(0)
        for model, want in change.results.items():
            found = verdict(d / "lib", graph, model)
            good = found == want != RIGHT.get(model)
            bad += not good
            print("ok" if good else "FAILED", change.name, model, found, sep="\t", flush=True)
        shutil.rmtree(d)
    print(f"{bad} failed")
    raise SystemExit(bad > 0)


if __name__ == "__main__":
    main()
