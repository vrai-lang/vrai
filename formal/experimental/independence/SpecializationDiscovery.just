# Emit the guarded commands. The host runs the plan separately from just.
plan out:
    #!/usr/bin/env bash
    set -euo pipefail
    just --justfile SpecializationGeneral.just plan {{quote(out)}}
    printf "just --justfile %q inputs %q %q\n" "$PWD/SpecializationDiscovery.just" {{quote(out)}}/matrix {{quote(out)}}
    printf "just --justfile %q qualified %q %q\n" "$PWD/SpecializationDiscovery.just" {{quote(out)}}/ast_dump {{quote(out)}}
    printf "just --justfile %q pending %q %q\n" "$PWD/SpecializationDiscovery.just" {{quote(out)}}/ast_dump {{quote(out)}}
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
    from sealed import LEAF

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
    frame = HERE.parent / "f0029"
    emit("python3", "-B", DELIVERY / "lane_lean.py", "--lean-path", lib,
         LEAN, "-j1", "-M16384", "-R", frame, "-o", lib / "Frame.olean", frame / "Frame.lean")
    build("SpecializationDiscoveryRun")
    # The sealed-plan leaf imports this gate and is evaluated in each version's directory.
    missing = {p.stem for p in HERE.glob("SpecializationDiscovery*.lean")} - seen - {LEAF}
    if missing:
        raise SystemExit(f"missing gate imports: {sorted(missing)}")
    PY

# Only emit commands here. Run the plan outside just, like the baseline.
sealed-plan submission model out:
    @python3 -B sealed.py plan {{quote(submission)}} {{quote(model)}} {{quote(out)}}

[private]
sealed-stage submission model out head:
    @python3 -B sealed.py stage {{quote(submission)}} {{quote(model)}} {{quote(out)}} {{quote(head)}}

[private]
sealed-export out:
    @python3 -B sealed.py export {{quote(out)}}

[private]
sealed-judge out:
    @python3 -B sealed.py judge {{quote(out)}}

# Rehearse with the qualified fixture from a previous baseline. No author input.
sealed-rehearsal qualified out:
    #!/usr/bin/env bash
    set -euo pipefail
    python3 -B - {{quote(qualified)}} {{quote(out)}} <<'PY'
    from pathlib import Path
    import shutil
    import sys
    source, out = map(Path, sys.argv[1:])
    out.mkdir()
    text = (source / "entry.spock").read_text()
    original = text.replace("let first =", "let tag = e::Box::<Nat>::pick_value(1, 2);\n        let first =")
    start = original.index("fn unused()")
    end = original.index("model m")
    earlier = original.index("impl S")
    reordered = original[:earlier] + original[start:end] + original[earlier:start] + original[end:]
    nested = original.replace("pick_value(1, 8)", "pick_value(e::Box::<Int>::keep(1), 8)")
    for label, body in [("original", original), ("reordered", reordered), ("nested", nested)]:
        directory = out / label
        directory.mkdir()
        for module in ["east.spock", "west.spock"]:
            shutil.copyfile(source / module, directory / module)
        (directory / "entry.spock").write_text(body)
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
    for before, after in zip(reference, actual[:-2], strict=True):
        expected = json.loads(before)
        key = expected.pop("key")
        result = json.loads(after)
        for name in counts:
            counts[name] += result.pop(name)
        if result != expected:
            raise SystemExit(f"{key}: {result} != {expected}")
        scalar += len(result["provider"])
    print(f"{len(reference)} discovered graphs, {counts}, {scalar} scalar provider results")
    qualified = dict(bodies=[7, 3, 8], provider=[7, 3, 8], occurrences=3, visits=5, jobs=4,
                     current=dict(refused=False, value=4, verdict="safe"))
    if [json.loads(row) for row in actual[-2:]] != [qualified, qualified]:
        raise SystemExit(f"wrong qualified selection: {actual[-2:]}")
    print("2 qualified graphs, both file orders, uncalled sibling retained")
    PY

# The same owner and member spellings in two imported units. Select a
# different member ordinal in each. Both implementations queue two bodies.
qualified dump out:
    #!/usr/bin/env bash
    set -euo pipefail
    python3 -B - {{quote(dump)}} {{quote(out)}} <<'PY'
    import json
    from pathlib import Path
    import subprocess
    import sys

    directory = Path(sys.argv[2]) / "qualified"
    directory.mkdir()
    (directory / "east.spock").write_text("""struct Box<A> { value: A }
    impl<A> Box<A> {
        fn keep(x: A) -> A { x }
        fn pick_value(x: A, y: A) -> A { y }
    }
    """)
    (directory / "west.spock").write_text("""struct Box<B> { value: B }
    impl<B> Box<B> {
        fn pick_value(x: B, y: B) -> B { x }
        fn keep(x: B) -> B { x }
    }
    """)
    entry = directory / "entry.spock"
    entry.write_text("""use west as w;
    use east as e;
    struct S { n: Int }
    impl S {
        action init() -> S {
            let first = e::Box::<Int>::pick_value(3, 7);
            let second = w::Box::<Int>::pick_value(3, 7);
            S { n: first - second }
        }
        action next(self) -> S { self }
        fn ok(self) -> Bool { self.n == 4 }
    }
    fn unused() -> Int { e::Box::<Int>::pick_value(1, 8) }
    model m { init = S::init; next = S::next; invariants = [S::ok]; deadlock = false; }
    """)
    graph = json.loads(subprocess.check_output([sys.argv[1], entry], text=True))
    if graph.get("lowered") != {"m": None} or len(graph["files"]) != 3:
        raise SystemExit(graph.get("error", graph.get("lowered")))
    with (directory.parent / "graphs.jsonl").open("a") as stream:
        for _ in range(2):
            print(json.dumps({"graph": graph, "model": "m"}), file=stream)
            graph["files"][1:] = reversed(graph["files"][1:])

    bad = directory / "invalid.spock"
    bad.write_text(entry.read_text().replace("let first =", "let wrong: Bool = 5; let first ="))
    invalid = json.loads(subprocess.check_output([sys.argv[1], bad], text=True))
    if invalid.get("lowered") != {"m": "expected `Bool`, found `Int`"}:
        raise SystemExit(f"missing Rust caller refusal: {invalid.get('lowered')}")
    (directory / "invalid.json").write_text(json.dumps(invalid))
    PY

pending dump out:
    #!/usr/bin/env bash
    set -euo pipefail
    python3 -B - {{quote(dump)}} {{quote(out)}} <<'PY'
    import json
    from pathlib import Path
    import subprocess
    import sys
    directory = Path(sys.argv[2]) / "pending"
    directory.mkdir()
    # Independent parser exports for caller rollback and diagnostic order.
    common = """struct Box<A> { value: A }
    impl<A> Box<A> {
        fn keep(x: A) -> A { x }
    }
    struct Dormant<T> { value: T }
    impl<T> Dormant<T> {
        fn unused(x: T) -> T { x }
    }
    struct S { n: Int }
    impl S {
        action init() -> S {
            let a = Box::<Int>::keep(7);
            let b = Box::<Nat>::keep(3);
            S { n: a }
        }
        action next(self) -> S { self }
    }
    model m { init = S::init; next = S::next; deadlock = false; }
    """
    bad_caller = "expected `Bool`, found `Int`"
    bad_method = "expected `Int`, found `Bool`"
    repeated = common.replace("Box::<Nat>", "Box::<Int>")
    queued = repeated.replace("-> A { x }", "-> A { true }")
    spare = "trait Spare { fn spare(self) -> Bool; }\n"
    cases = [
        ("before", common.replace("let a =", "let wrong: Bool = 5; let a ="), bad_caller),
        ("between", common.replace("let b =", "let wrong: Bool = 5; let b ="), bad_caller),
        ("queued", queued, bad_method),
        ("queued_trait", queued + spare, bad_method),
        ("valid_trait", repeated + spare, None),
        ("precedence", queued + "fn later() -> Bool { 6 }\n", bad_method),
        ("repeated", repeated, None),
        ("unused", common.replace("Box::<Int>::keep(7)", "7").replace("Box::<Nat>::keep(3)", "3"), None),
    ]
    for label, source, expected in cases:
        path = directory / (label + ".spock")
        path.write_text(source)
        export = json.loads(subprocess.check_output([sys.argv[1], path], text=True))
        if export.get("lowered") != {"m": expected}:
            raise SystemExit(f"{label}: Rust returned {export.get('lowered', export.get('error'))}")
        path.with_suffix(".json").write_text(json.dumps(export))
    print("Rust checked caller rollback, queued rejection, precedence, repeated and unused cases")
    PY
