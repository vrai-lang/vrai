# Emit the guarded commands. The host runs the plan separately from just.
plan out:
    #!/usr/bin/env bash
    set -euo pipefail
    just --justfile SpecializationGeneral.just plan {{quote(out)}}
    just --justfile SpecializationDiscovery.just modules {{quote(out)}}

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

    build("SpecializationDiscoveryGate")
    missing = {p.stem for p in HERE.glob("SpecializationDiscovery*.lean")} - seen
    if missing:
        raise SystemExit(f"missing gate imports: {sorted(missing)}")
    PY
