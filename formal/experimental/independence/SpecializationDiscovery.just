# Emit the guarded commands. The host runs the plan separately from just.
plan out:
    #!/usr/bin/env bash
    set -euo pipefail
    just --justfile SpecializationGeneral.just plan {{quote(out)}}
    printf "just --justfile %q inputs %q %q\n" "$PWD/SpecializationDiscovery.just" {{quote(out)}}/matrix {{quote(out)}}
    just --justfile SpecializationDiscovery.just modules {{quote(out)}}
    printf "just --justfile %q compare %q %q\n" "$PWD/SpecializationDiscovery.just" {{quote(out)}}/matrix {{quote(out)}}

modules out:
    #!/usr/bin/env bash
    set -euo pipefail
    python3 -B - {{quote(out)}} <<'PY'
    from pathlib import Path
    import re
    import sys
    from plan import DELIVERY, HERE, LEAN, emit

    lib = Path(sys.argv[1]) / "lib"
    seen: set[str] = set()
    def build(name: str) -> None:
        if name in seen:
            return
        seen.add(name)
        source = HERE / (name + ".lean")
        for dep in re.findall(r'^import (SpecializationDiscovery\w+)$',
                              source.read_text(), re.MULTILINE):
            build(dep)
        emit("python3", "-B", DELIVERY / "lane_lean.py", "--lean-path", lib,
             LEAN, "-j1", "-M16384", "-DwarningAsError=true", "-R", HERE,
             "-o", lib / (name + ".olean"), source)

    emit("cd", lib.parent)
    build("SpecializationDiscoveryRun")
    missing = {p.stem for p in HERE.glob("SpecializationDiscovery*.lean")} - seen
    if missing:
        raise SystemExit(f"missing gate imports: {sorted(missing)}")
    PY

inputs matrix out:
    #!/usr/bin/env bash
    set -euo pipefail
    python3 -B - {{quote(matrix)}} {{quote(out)}} <<'PY'
    import json
    from pathlib import Path
    import sys
    with (Path(sys.argv[2]) / "graphs.jsonl").open("x") as stream:
        for row in (Path(sys.argv[1]) / "inputs.jsonl").read_text().splitlines():
            print(json.dumps({"graph": json.loads(row)["graph"], "model": "m"}), file=stream)
    PY

compare matrix out:
    #!/usr/bin/env bash
    set -euo pipefail
    python3 -B - {{quote(matrix)}} {{quote(out)}} <<'PY'
    import json
    from pathlib import Path
    import sys
    reference = (Path(sys.argv[1]) / "Original/observed.jsonl").read_text().splitlines()
    actual = (Path(sys.argv[2]) / "discovered.jsonl").read_text().splitlines()
    if not reference:
        raise SystemExit("empty discovery matrix")
    counts = dict.fromkeys(("occurrences", "visits", "jobs"), 0)
    scalar = 0
    for before, after in zip(reference, actual, strict=True):
        expected = json.loads(before)
        key = expected.pop("key")
        result = json.loads(after)
        for name in counts:
            counts[name] += result.pop(name)
        if result != expected:
            raise SystemExit(f"{key}: {result} != {expected}")
        scalar += len(result["provider"])
    print(f"{len(actual)} discovered graphs, {counts}, {scalar} scalar provider results")
    PY
