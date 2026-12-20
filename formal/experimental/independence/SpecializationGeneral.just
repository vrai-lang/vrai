# Emit all prior gates and then the general-selector modules in dependency
# order. Run the resulting script separately, one guarded build at a time.
plan out:
    #!/usr/bin/env bash
    set -euo pipefail
    just --justfile SpecializationChains.just plan {{quote(out)}}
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
        for dep in re.findall(r'^import (SpecializationGeneral\w+)$',
                              source.read_text(), re.MULTILINE):
            build(dep)
        emit("python3", "-B", DELIVERY / "lane_lean.py", "--lean-path", lib,
             LEAN, "-j1", "-M16384", "-DwarningAsError=true", "-R", HERE,
             "-o", lib / (name + ".olean"), source)

    build("SpecializationGeneralGate")
    missing = {p.stem for p in HERE.glob("SpecializationGeneral?*.lean")} - seen
    if missing:
        raise SystemExit(f"missing gate imports: {sorted(missing)}")
    PY
