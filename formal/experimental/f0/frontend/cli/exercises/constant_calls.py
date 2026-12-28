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
