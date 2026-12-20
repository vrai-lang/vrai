# Independent controls only. No candidate directory or submission argument.
plan out:
    #!/usr/bin/env bash
    set -euo pipefail
    printf 'set -euo pipefail\nmkdir %q\n' {{quote(out)}}
    just --justfile SpecializationDiscovery.just plan {{quote(out)}}/baseline
    just --justfile SpecializationChallenge.just focused {{quote(out)}}/baseline {{quote(out)}}/controls

# Read a completed SI-05 discovery baseline. Emit direct guarded checks.
focused baseline out:
    #!/usr/bin/env bash
    set -euo pipefail
    python3 -B - {{quote(baseline)}} {{quote(out)}} <<'PY'
    from pathlib import Path
    import sys
    from plan import DELIVERY, HERE, LEAN, emit

    baseline, out = map(Path, sys.argv[1:])
    if not (baseline.is_absolute() and out.is_absolute() and not out.exists()
            and out.resolve().is_relative_to("/private/tmp")
            and not out.resolve().is_relative_to(baseline.resolve())):
        raise SystemExit("expected absolute baseline and fresh, separate output under /private/tmp")
    print("set -euo pipefail")
    emit("just", "--justfile", HERE / "SpecializationChallenge.just", "inputs", baseline / "ast_dump", out)
    cmd = ["python3", "-B", DELIVERY / "lane_lean.py", "--lean-path", f"{out}/lib:{baseline}/lib",
           LEAN, "-j1", "-M16384", "-DwarningAsError=true", "-R", HERE]
    emit("cd", out)
    for module in ["SpecializationChallenge", "SpecializationChallengeCorrupt"]:
        emit(*cmd, "-o", out / "lib" / (module + ".olean"), HERE / (module + ".lean"))
    for case in ["budgets", "references", "allocations", "shared", "drop", "extra", "move", "fallback"]:
        emit("echo", "Control", case)
        emit("mkdir", out / case)
        emit("cd", out / case)
        emit(*cmd, HERE / "SpecializationChallengeRun.lean")
    PY

[private]
inputs dump out:
    #!/usr/bin/env bash
    set -euo pipefail
    python3 -B - {{quote(dump)}} {{quote(out)}} <<'PY'
    from pathlib import Path
    import json, subprocess, sys

    dump, out = map(Path, sys.argv[1:])
    out.mkdir()
    (out / "lib").mkdir()

    declarations = """struct Offset<T> { stored: T }
    impl<T> Offset<T> {
        fn choose_value(flag: Bool, trial: Int, backup: T) -> T {
            if flag { trial } else { backup }
        }
        fn echo_value(v: T) -> T { v }
    }
    struct Peer<T> { stored: T }
    impl<T> Peer<T> {
        fn choose_value(flag: Bool, trial: Int, backup: T) -> T { backup }
    }
    struct Register { reading: Int }
    """
    action = """impl Register {
        action start() -> Register {
            let a = Offset::<Int>::choose_value(true, -7, 4);
            let b = Offset::<Int>::choose_value(true, -7, 4);
            let c = Peer::<Int>::choose_value(true, -7, 4);
            Register { reading: a + b + c }
        }
        action stay(self) -> Register { self }
    }
    """
    unused = """fn dormant() -> Nat {
        Offset::<Nat>::choose_value(true, -7, 4)
    }
    """
    model = "model Audit { init = Register::start; next = Register::stay; }\n"
    original = declarations + action + unused + model
    invalid = "let wrong: Bool = 314; "
    queued = original.replace("-> T { backup }", "-> T { false }")
    bad_caller = "expected `Bool`, found `Int`"
    bad_job = "expected `Int`, found `Bool`"
    for label, source, expected in [
        ("original", original, None),
        ("reordered", declarations + unused + action + model, None),
        ("before", original.replace("let a =", invalid + "let a ="), bad_caller),
        ("between", original.replace("let c =", invalid + "let c ="), bad_caller),
        ("queued", queued, bad_job),
        ("precedence", queued.replace("Offset::<Nat>", invalid + "Offset::<Nat>"), bad_job),
    ]:
        path = out / f"{label}.spock"
        path.write_text(source)
        with path.with_suffix(".json").open("xb") as stream:
            subprocess.run([dump, path], stdout=stream, check=True, timeout=30)
        graph = json.loads(path.with_suffix(".json").read_bytes())
        if graph.get("lowered") != {"Audit": expected}:
            raise SystemExit(f"{label}: Rust returned {graph.get('lowered', graph.get('error'))}")
        print(f"Rust {label}: {expected or 'accepted'}")
    PY
