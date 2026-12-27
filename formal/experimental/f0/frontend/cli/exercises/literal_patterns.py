"""Cross-check literal patterns and Rational zero against ordinary Spock."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def literal_patterns(exercise: Exercise) -> None:
    cases = {
        "letter": "match 'x' { 'x' => true, _ => false }",
        "word": 'match "x" { "x" => true, _ => false }',
        "prefix": 'match "ab" { "a" => false, "abc" => false, "ab" => true, _ => false }',
        "empty": 'match "" { "a" => false, "" => true, _ => false }',
        "nested": """match (Some("λb"), 'c') { (Some("z" | "λb"), 'b' | 'c') => true, _ => false }""",
        "one": "let r: Rational = 1.0; r == Rational::new(1, 1)",
        "zero": "let r: Rational = 0.0; r == Rational::new(0, 1)",
        "integer_arm": "let r: Rational = 0.0; match r { 0 => true, _ => false }",
        "decimal_arm": "let r = Rational::new(0, 1); match r { 0.0 => true, _ => false }",
    }
    failures = []
    for name, body in cases.items():
        source = f"trial_{name}.spock"
        exercise.place(source, f"""struct S {{ n: Int }}
impl S {{
    action init() -> S {{ S {{ n: 2 }} }}
    action next(self) -> S {{ require self.n < 4; S {{ n: self.n + 1 }} }}
    fn ok(self) -> Bool {{ {body} }}
}}
model m {{ init = S::init; next = S::next; deadlock = false; invariants = [S::ok]; }}
""")
        report = exercise.report(str(exercise.home / source), "m")
        assert report["outcome"]["kind"] == "ok" and report["distinct"] == 3, report
        try:
            exercise.run(source, "m", "verified-full", cwd=exercise.home, room=())
        except AssertionError as error:
            failures.append((name, str(error)))
    for name, match, other in [("char", "'λ'", "'z'"), ("word", '"λ"', '"z"')]:
        source = f"alias_{name}.spock"
        exercise.place(source, f"""type Char = 0..3;
struct State {{ n: Int }}
impl State {{
    action init() -> State {{ State {{ n: 0 }} }}
    action toggle(self) -> State {{ State {{ n: 1 - self.n }} }}
    action jump(self) -> State {{ State {{ n: 2 - self.n }} }}
    fn valid(self) -> Bool {{
        let s = if self.n == 2 {{ {other} }} else {{ {match} }};
        match s {{ {match} => true, _ => false }}
    }}
}}
model good {{ init = State::init; next = State::toggle; invariants = [State::valid]; }}
model bad {{ ..good; next = State::jump; }}
""")
        for model, outcome, status in [("good", "ok", "verified-full"), ("bad", "invariant", "refuted")]:
            report = exercise.report(str(exercise.home / source), model)
            assert report["outcome"]["kind"] == outcome, report
            try:
                result = exercise.run(source, model, status, cwd=exercise.home, room=())
                if model == "bad":
                    assert result["states"] == len(report["trace"]) == 2, result
            except AssertionError as error:
                failures.append((source, model, str(error)))
    assert not failures, failures

    # The source's Char is a numeric range, even beside a built-in literal.
    alias = "formal/experimental/f0/frontend/v11/controls/own_char.spock"
    for i, (expr, why) in enumerate((
        ("match self.last { 'λ' => true, _ => false }", "pattern type"),
        ('match self.last { "λ" => true, _ => false }', "pattern type"),
        ("match self.last { Char::A => true, _ => false }", "unknown constructor"),
        ("match 'a' { 'a' => Char::from_code(97) == None, _ => false }", "reserved name"),
    )):
        path = exercise.mutate(f"alias_guard{i}.spock", alias, ("self.last < 2", expr))
        request = dict(graph=exercise.graph(path, exercise.home), model="large_letter", consent=False, limit=10000)
        result = exercise.finite(request)
        assert result["status"] == "unverified" and why in result["reason"], (expr, result)
    # An integer arm still reads the alias as the range that it names.
    path = exercise.mutate("alias_range.spock", alias, ("self.last < 2", "match self.last { 0 | 1 => true, _ => false }"))
    report = exercise.report(str(exercise.home / path), "large_letter")
    assert report["outcome"]["kind"] == "invariant", report
    exercise.run(path, "large_letter", "refuted", cwd=exercise.home, room=())
