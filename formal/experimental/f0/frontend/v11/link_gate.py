"""Compare the fallback linker with the pinned one on the whole corpus.

    python3 -B link_gate.py BUILD OUT LEAN DUMP

OUT must not exist yet. On every model that the pinned linker accepts, the two results and the
refinement requests read against them must be equal. See V11LinkGate.lean.
"""
import os
import subprocess
import sys
from collections import Counter
from pathlib import Path

from prove import export


def main() -> None:
    build, out, lean, dump = (Path(x).resolve() for x in sys.argv[1:5])
    out.mkdir()
    graphs = export(dump)
    (out / "graphs.jsonl").write_bytes(b"\n".join(graphs.values()) + b"\n")
    (out / "Run.lean").write_text("import V11LinkGate\ndef main := F0.V11.LinkGate.main\n")
    r = subprocess.run([lean, "-j1", "-s262144", "--run", "Run.lean", "graphs.jsonl"], cwd=out, capture_output=True,
                       text=True, timeout=900, env=dict(os.environ, LEAN_PATH=str(build / "lib")))
    (out / "links.tsv").write_text("entry\tmodel\tresult\tlinker\trequests\tdetail\n" + r.stdout)
    if r.returncode:
        raise SystemExit(r.stdout[-300:] + r.stderr[-3000:])
    rows = [x.split("\t") for x in r.stdout.splitlines()]
    if len(rows) != 294:
        raise SystemExit(f"{len(rows)} models")
    for x in rows:
        if x[2] != "equal":
            print(*x, sep="\t")
    counts = Counter((x[2], x[3]) for x in rows)
    for key, n in sorted(counts.items()):
        print(*key, n)
    print("with refinement requests", sum(x[2] == "equal" and x[4] not in {"0", "-"} for x in rows))
    raise SystemExit(any(key[0] == "DIFFERS" for key in counts))


if __name__ == "__main__":
    main()
