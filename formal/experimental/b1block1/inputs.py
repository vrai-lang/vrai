"""Export block controls with the same parser and VM as the feasibility probes."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "b1feas"))
import capture


def duplicates(bounded: bool, explicit: bool) -> str:
    fields = "a: Int, x: 0..=3, b: Bool, y: 0..=4" if bounded else "a: Int, x: Int, b: Bool, y: Int"
    policy = "deadlock = true;" if explicit else ""
    return f"""struct T {{ {fields}, }}
impl T {{
    action start() -> T {{ T {{ a: 1, x: 0, b: true, y: 2 }} }}
    action tick(self) -> T {{ T {{ ..self, x: self.x }} }}
    fn stable(self) -> Bool {{ self.b }}
    fn holds(self) -> Bool {{ self.a == 1 }}
}}
model probe {{
    init = T::start;
    next = T::tick;
    invariants = [T::stable, T::holds, T::stable];
    {policy}
}}
"""


def main(install: Path, out: Path) -> None:
    if not __debug__:
        raise RuntimeError("controls require enabled assertions")
    for bounded in (False, True):
        for explicit in (False, True):
            capture.one(install, out, f"dup{int(bounded)}{int(explicit)}", duplicates(bounded, explicit))


if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
