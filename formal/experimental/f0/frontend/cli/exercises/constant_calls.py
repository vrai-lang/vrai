"""Resolve function literals after model composition, outside the caller's locals."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def constant_calls(exercise: Exercise) -> None:
    from exercise import ROOT, SLOT

    source = "ci/language_pairs/first/function_const.spock"
    local = exercise.mutate(
        "lexical.spock", source,
        ("const accept: fn(Int) -> Bool;",
         "const limit: Int = 2;\nconst accept: fn(Int) -> Bool = fn(x) { x < limit };"),
        ("    const accept = fn(x: Int) -> Bool { x < 2 };", ""),
        ("accept(self.n)", "let limit = 0; accept(self.n)"),
    )
    for path, cwd in [(source, ROOT), (local, exercise.home)]:
        for suffix, status in [("ok", "verified-full"), ("bad", "refuted")]:
            model = "function_const_" + suffix
            stock = exercise.report(str(cwd / path), model)
            result = exercise.run(path, model, status, cwd=cwd, room=())
            if suffix == "ok":
                assert stock["outcome"] == {"kind": "ok"}, stock
            else:
                assert stock["outcome"] == {"kind": "invariant", "name": "State::safe"}, stock
                assert result["failure"] == SLOT and result["states"] == len(stock["trace"]) == 2, result

    for old, new in [
        ("fn(x: Int)", "fn(x: Bool)"),
        ("-> Bool { x", "-> Int { x"),
        ("fn(x: Int)", "fn(x: Int, y: Int)"),
        ("x < 2", "x < missing"),
        ("const accept: fn(Int) -> Bool;", "const accept: fn(Int) -> Bool = fn(x) { true };"),
    ]:
        path = exercise.mutate("bad_constant.spock", source, (old, new))
        graph = exercise.graph(path, exercise.home)
        result = exercise.finite(dict(graph=graph, model="function_const_ok", consent=False, limit=10000))
        assert result["status"] == "unverified", (new, result)

    constant_names(exercise)
    constant_cycles(exercise)


def constant_names(exercise: Exercise) -> None:
    """Value lookup must not turn a function constant into a constructor, atom or predicate."""
    import subprocess

    state = """
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { self }
    fn safe(self) -> Bool { TEST }
}
model m { init = State::init; next = State::next; invariants = [State::safe]; EXTRA }
"""
    functions = """
const A: fn(Int) -> Bool = fn(x: Int) -> Bool { x < 2 };
const B: fn(Int) -> Bool = fn(x: Int) -> Bool { x < 3 };
"""
    cycle = "const F: fn(Int) -> Int = fn(x: Int) -> Int { if x <= 0 { 0 } else { G(x - 1) } };"
    unexpected = []
    for name, declarations, test, extra in [
        ("variant", "type Tag = B | A;" + functions, "choose x in {A, B} { true } == B", ""),
        ("atom", "type P;" + functions, "choose x in {A, B} { true } == B", "type P = {B, A};"),
        ("assumption", "const F: fn() -> Bool = fn() -> Bool { true };", "true", "assumptions = [F];"),
        ("stateless", "const F: fn() -> Bool = fn() -> Bool { true };", "", "assumptions = [F];"),
        ("self", cycle.replace("G(", "F("), "F(2) == 0", ""),
        ("mutual", cycle + "const G: fn(Int) -> Int = fn(x: Int) -> Int { F(x) };", "F(2) == 0", ""),
        ("parameter", "const F: fn(Int) -> Bool = fn(F: Int) -> Bool { F < 2 };", "true", ""),
        ("unused", "const F: fn(Int) -> Bool = fn(x: Int) -> Bool { x < missing };", "true", ""),
    ]:
        path = exercise.home / f"constant_{name}.spock"
        body = state.replace("TEST", test) if test else "model m { EXTRA }"
        path.write_text(declarations + "\n" + body.replace("EXTRA", extra))
        if name in ("variant", "atom"):
            ordinary = exercise.report(str(path), "m")
            assert ordinary["outcome"] == {"kind": "invariant", "name": "State::safe"}, ordinary
        else:
            proc = subprocess.run([exercise.binary, "check", str(path), "--model", "m", "--no-cache"],
                                  capture_output=True, timeout=60)
            assert proc.returncode == 150, (name, proc)
        graph = exercise.graph(str(path))
        result = exercise.finite(dict(graph=graph, model="m", consent=False, limit=10000))
        if result["status"] != "unverified":
            unexpected.append((name, result["status"]))
    assert not unexpected, unexpected


def constant_cycles(exercise: Exercise) -> None:
    """Spock refuses constants that need each other, also where a local hides the name, and before it links files."""
    import subprocess

    state = """
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { self }
    fn safe(self) -> Bool { TEST }
}
model m { init = State::init; next = State::next; invariants = [State::safe]; EXTRA }
"""
    hidden = "const X: Int = { let X = 1; X };"
    mutual = "const X: Int = { let Y = 1; Y };\nconst Y: Int = { let X = 1; X };"
    echo = "fn echo<T>(x: T) -> T { x }\n"
    given = "use lib { const N = N; }\nconst N: Int = 1;"
    # Name, declarations, invariant, entries of the model, the file lib.spock, and whether Spock takes it.
    cases = [
        ("let", hidden, "X == 1", "", "", False),
        ("closure", "const X: Int = [1].filter(fn(X: Int) { X > 0 }).len();", "X == 1", "", "", False),
        ("quantifier", "const X: Int = sum X in {1, 2} { X };", "X == 3", "", "", False),
        ("mutual closure", "const X: Int = Y;\nconst Y: Int = [1].filter(fn(X: Int) { X > 0 }).len();", "X == 1", "", "", False),
        ("mutual let", mutual, "X == Y", "", "", False),
        ("model", "const X: Int;", "X == 3", "const X = sum X in {1, 2} { X };", "", False),
        ("match", "const X: Int = match 1 { X => X };", "X == 1", "", "", False),
        ("set", "const X: Int = { X for X in {1, 2} }.len();", "X == 2", "", "", False),
        ("map", "const X: Int = { X -> X for X in {1} }[1];", "X == 1", "", "", False),
        ("unused", hidden, "self.n == 0", "", "", False),
        ("generic", echo + hidden, "echo(X) == 1", "", "", False),
        ("stateless", hidden + "\nfn one() -> Bool { X == 1 }", "", "assumptions = [one];", "", False),
        ("imported", "use lib;", "lib::X == 1", "", hidden, False),
        ("imported mutual", "use lib;", "lib::X == 1", "", mutual, False),
        ("imported unused", "use lib;", "lib::one() == 1", "", hidden + "\nfn one() -> Int { 1 }", False),
        ("imported generic", "use lib;", "lib::echo(lib::X) == 1", "", echo + hidden, False),
        ("imported stateless", "use lib;\nfn one() -> Bool { lib::X == 1 }", "", "assumptions = [one];", hidden, False),
        ("chain", "const X: Int = Y + 1;\nconst Y: Int = Z + 1;\nconst Z: Int = 1;", "X == 3", "", "", True),
        ("hides another", "const X: Int = 1;\nconst Y: Int = { let X = 2; X };", "Y == 2", "", "", True),
        ("imported chain", "use lib;", "lib::X == 1", "", "const X: Int = Y;\nconst Y: Int = 1;", True),
        ("imported hides another", "use lib;\nconst X: Int = lib::A;", "X == 1", "", "const A: Int = { let X = 1; X };", True),
        ("given of the same name", given, "lib::N == 1", "", "const N: Int;", True),
        ("generic given of the same name", given, "lib::echo(lib::N) == 1", "", echo + "const N: Int;", True),
    ]
    unexpected = []
    for name, declarations, test, extra, library, accepted in cases:
        home = exercise.home / ("cycle_" + name.replace(" ", "_"))
        home.mkdir()
        if library:
            (home / "lib.spock").write_text(library + "\n")
        body = state.replace("TEST", test) if test else "model m { EXTRA }"
        (home / "main.spock").write_text(declarations + "\n" + body.replace("EXTRA", extra))
        proc = subprocess.run([exercise.binary, "check", "main.spock", "--model", "m", "--no-cache"], cwd=home,
                              capture_output=True, text=True, timeout=60)
        said = proc.stdout + proc.stderr
        if proc.returncode != (0 if accepted else 150) or not accepted and "is defined in terms of itself" not in said:
            raise AssertionError((name, proc))
        graph = exercise.graph("main.spock", home)
        result = exercise.finite(dict(graph=graph, model="m", consent=False, limit=10000))
        status, reason = result["status"], result.get("reason") or ""
        print("constant cycle", name, status, reason, sep="\t", flush=True)
        if status != ("verified-full" if accepted else "unverified") or not accepted and "constant cycle" not in reason:
            unexpected.append((name, status, reason))
    if unexpected:
        raise AssertionError(unexpected)
