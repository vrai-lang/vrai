"""Two direct instances retain their own bindings and share ordinary imports."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


SOURCE = """
use level as low { const N = 0; }
use level as high { const N = 1; }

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
    entry.write_text(SOURCE)
    helper = folder / "extra.spock"
    helper.write_text("fn plus(x: Int) -> Int { x + 1 }\n")
    level = folder / "level.spock"
    for use, call in (("use extra;", "extra::plus"), ("use extra::{plus as bump};", "bump")):
        level.write_text(f"{use}\nconst N: Int;\nfn bound() -> Int {{ {call}(N) - 1 }}\n")
        for model, kind, status in (("good", "ok", "verified-full"), ("bad", "invariant", "refuted")):
            report = exercise.report(str(entry), model)
            assert report["outcome"]["kind"] == kind, report
            result = exercise.run(str(entry), model, status, room=())
            if status == "refuted":
                assert result["failure"] == {"predicateFalse": {"slot": 0}} and result["states"] == 2, result

    # A changed helper also changes the instance bounds, even though the
    # entry and its arguments stay the same.
    helper.write_text("fn plus(x: Int) -> Int { x + 2 }\n")
    shifted = exercise.run(str(entry), "good", "refuted", room=())
    assert shifted["states"] == 1, shifted

    # Each copy needs a different child here. Reusing the first one would
    # lose a binding, so keep refusing these until the linker models both.
    helper.write_text("const M: Int;\nfn value() -> Int { M }\n")
    level.write_text("const N: Int;\nuse extra { const M = N; }\nfn bound() -> Int { extra::value() }\n")
    assert exercise.report(str(entry), "good")["outcome"]["kind"] == "ok"
    refused = exercise.run(str(entry), "good", "unverified", room=())
    assert "multiple parameterized instances" in refused["reason"], refused
