[private]
inputs dump out:
    #!/usr/bin/env bash
    set -euo pipefail
    python3 -B - {{quote(dump)}} {{quote(out)}} <<'PY'
    from pathlib import Path
    import json, subprocess, sys

    dump, out = map(Path, sys.argv[1:])
    out.mkdir()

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
