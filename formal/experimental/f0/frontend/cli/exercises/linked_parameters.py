"""Repeated uses retain their bindings across shared helpers and importing files."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


DIRECT = """
use level as low { const N = 0; }
use level as high { const N = 1; }
"""

SOURCE = """
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action toggle(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn small(self) -> Bool {
        low::bound() <= self.n && self.n <= high::bound() && low::bound() < high::bound()
    }
}
model good { init = State::init; next = State::toggle; invariants = [State::small]; }
model bad { ..good; next = State::jump; }
"""


def linked_parameters(exercise: Exercise) -> None:
    folder = exercise.home / "levels"
    folder.mkdir()
    entry = folder / "entry.spock"

    def check_bounds() -> None:
        for model, kind, status in (("good", "ok", "verified-full"), ("bad", "invariant", "refuted")):
            report = exercise.report(str(entry), model)
            assert report["outcome"]["kind"] == kind, report
            result = exercise.run(str(entry), model, status, room=())
            if status == "refuted":
                assert result["failure"] == {"predicateFalse": {"slot": 0}} and result["states"] == 2, result

    entry.write_text(DIRECT + SOURCE)
    helper = folder / "extra.spock"
    helper.write_text("fn plus(x: Int) -> Int { x + 1 }\n")
    level = folder / "level.spock"
    for use, call in (("use extra;", "extra::plus"), ("use extra::{plus as bump};", "bump")):
        level.write_text(f"{use}\nconst N: Int;\nfn bound() -> Int {{ {call}(N) - 1 }}\n")
        check_bounds()

    # A changed helper also changes the instance bounds, even though the
    # entry and its arguments stay the same.
    helper.write_text("fn plus(x: Int) -> Int { x + 2 }\n")
    shifted = exercise.run(str(entry), "good", "refuted", room=())
    assert shifted["states"] == 1, shifted

    # Each copy passes its own N to the child. Reach the child both from
    # the parent and by walking the complete path from the entry.
    helper.write_text("const M: Int;\nfn value() -> Int { M }\n")
    level.write_text("const N: Int;\nuse extra { const M = N; }\nfn bound() -> Int { extra::value() }\n")
    check_bounds()
    entry.write_text(DIRECT + SOURCE.replace("::bound()", "::extra::value()"))
    check_bounds()
    # Change just the argument in the middle of the chain.
    level.write_text(level.read_text().replace("M = N", "M = 1 - N"))
    assert exercise.report(str(entry), "good")["outcome"]["kind"] == "invariant"
    changed = exercise.run(str(entry), "good", "refuted", room=())
    assert changed["states"] == 1, changed

    # The two parents use the same alias and a constant of the same name.
    # Resolving either import in the other parent's scope breaks the bounds.
    entry.write_text("use low;\nuse high;\n" + SOURCE)
    level.write_text("const N: Int;\nfn bound() -> Int { N }\n")
    for value, name in enumerate(("low", "high")):
        (folder / f"{name}.spock").write_text(
            f"const K: Int = {value};\nuse level as inner {{ const N = K; }}\n"
            "fn bound() -> Int { inner::bound() }\n")
    check_bounds()

    # A type argument and a call through the same local alias in each file.
    level.write_text("type T;\nfn keep(x: T) -> T { x }\n")
    for value, name in enumerate(("low", "high")):
        (folder / f"{name}.spock").write_text(
            f"const K: Int = {value};\nuse level as inner {{ type T = Int; }}\n"
            "fn bound() -> Int { inner::keep(K) }\n")
    check_bounds()

    # Each Tag and Full belongs to its own parent, just as each T belongs
    # to a particular instance of level.
    level.write_text("type T;\nfn keep(x: T) -> T { x }\n")
    for value, name in enumerate(("low", "high")):
        (folder / f"{name}.spock").write_text(
            f"type Tag = Empty | Full;\nconst K: Int = {value};\n"
            "use level as inner { type T = Tag; }\n"
            "fn bound() -> Int { if inner::keep(Full) == Full { K } else { 4 } }\n")
    check_bounds()
