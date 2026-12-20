# Emit the original audit, including the matrix and its three isolated
# controls, followed by the guard-chain proofs. Run the script outside just.
plan out:
    #!/usr/bin/env bash
    set -euo pipefail
    just --justfile SpecializationAudit.just plan {{quote(out)}}
    python3 -B - {{quote(out)}} <<'PY'
    from pathlib import Path
    import sys
    from plan import DELIVERY, HERE, LEAN, emit

    lib = Path(sys.argv[1]) / "lib"
    for suffix in ("Scan", "Arms", "Join", "Checker", "Rules", "Lowering",
                   "Independence", "Regression", "Lengths", "Gate"):
        name = "SpecializationChain" + suffix
        emit("python3", "-B", DELIVERY / "lane_lean.py", "--lean-path", lib,
             LEAN, "-j1", "-M16384", "-DwarningAsError=true", "-R", HERE,
             "-o", lib / (name + ".olean"), HERE / (name + ".lean"))
    PY
