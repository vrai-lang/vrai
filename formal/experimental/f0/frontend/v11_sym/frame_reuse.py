"""Replay a changed predicate and two later uses of the same frame."""
import json
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
prove = runpy.run_path(str(HERE / "prove.py"))
ENTRY = str((HERE / "controls/frame_reuse.spock").relative_to(prove["ROOT"]))


def main() -> None:
    keys = ("build", "out", "lean", "dump", "writer")
    paths = {k: Path(x).resolve() for k, x in zip(keys, sys.argv[1:], strict=True)}
    paths["out"].mkdir(parents=True)
    for name, expected in (("plain", 0), ("cleared", 0), ("mixed", 1), ("broken", None)):
        row = dict(entry=ENTRY, adds="-", model=name, exclusions="-", states="-", each="8",
                   hint="-", constraints="-", options="-")
        model = prove["Model"](row, paths)
        record = model.attempt()
        if expected is None:
            if record["outcome"] != "open" or "is lost" not in record["detail"]:
                raise SystemExit(f"{name}: expected the changed invariant to fail, got {record}")
            print(f"{name}: {record['detail']}", flush=True)
            continue
        if record["outcome"] != "safe" or record["audit_roots"] != 1:
            raise SystemExit(f"{name}: expected an audited proof, got {record}")
        cert = json.loads((model.dir / "cert.json").read_text())
        count = len(cert["step"][1])
        print(f"{name}: audited, {count} step frames", flush=True)
        if count != expected:
            raise SystemExit(f"{name}: expected {expected} step frames, got {count}")


if __name__ == "__main__":
    main()
