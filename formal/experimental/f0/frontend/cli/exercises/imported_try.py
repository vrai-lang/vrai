"""The imported module resolves read locally and propagates its own failure."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


ENTRY = """use validate as v;
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action step(self) -> State { State { n: 2 - self.n } }
    fn ok(self) -> Bool { v::checked(self.n).CHECK() == (self.n <= 1) }
    fn bad(self) -> Bool { v::checked(self.n).CHECK() }
}
model both { init = State::init; next = State::step; invariants = [State::ok]; }
model broken { ..both; invariants = [State::bad]; }
"""


def imported_try(exercise: Exercise) -> None:
    home = exercise.home / "imported_try"
    home.mkdir()
    for ty, success, failure, check in (
        ("Option<Int>", "Some", "None", "is_some"),
        ("Result<Int, Int>", "Ok", "Err(n)", "is_ok"),
    ):
        (home / "validate.spock").write_text(f"""fn read(n: Int) -> {ty} {{
    if n <= 1 {{ {success}(n) }} else {{ {failure} }}
}}
fn checked(n: Int) -> {ty} {{ let x = read(n)?; {success}(x) }}
""")
        (home / "entry.spock").write_text(ENTRY.replace("CHECK", check))
        for model, status in (("both", "verified-full"), ("broken", "refuted")):
            report = exercise.report(str(home / "entry.spock"), model)
            expected = {"kind": "ok"} if model == "both" else {"kind": "invariant", "name": "State::bad"}
            assert report["outcome"] == expected, report
            result = exercise.run("imported_try/entry.spock", model, status, cwd=exercise.home, room=())
            if status == "refuted":
                assert result["states"] == len(report["trace"]) == 2, result
