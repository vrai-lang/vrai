# Source recording gate. Emit the unchanged SI-05 plan and then the new
# modules in import order. Run the resulting script separately from just.
plan out:
    #!/usr/bin/env bash
    set -euo pipefail
    python3 -B - {{quote(out)}} <<'PY'
    from pathlib import Path
    import sys
    from plan import DELIVERY, HERE, LEAN, emit, plan

    out = Path(sys.argv[1])
    plan(out, None, 0, 0)
    lib = out / "lib"
    # Compile the structural theorem first, without the closed family tables.
    for suffix in ("Source", "Reduction", "Selector", "Derivation", "Body", "Tree",
                   "Trace", "Execution", "Drain", "Projection", "Allocation", "Lowering",
                   "General", "Instances", "StructuralGate", "Numbers", "Layouts",
                   "Sequences", "Sets", "Production", "Holdout", "Alias", "Audit"):
        name = "Specialization" + suffix
        emit("python3", "-B", DELIVERY / "lane_lean.py", "--lean-path", lib,
             LEAN, "-j1", "-M16384", "-DwarningAsError=true", "-R", HERE,
             "-o", lib / (name + ".olean"), HERE / (name + ".lean"))
    PY
