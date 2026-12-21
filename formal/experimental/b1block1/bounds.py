"""Real twenty-state cycles visiting the last twenty values in a range."""
import json
from pathlib import Path
import sys

from inputs import capture


def cycle(width: int) -> str:
    lo, hi = width - 20, width - 1
    return f"""struct S {{ x: 0..={hi}, y: Int, }}
impl S {{
    action init() -> S {{ S {{ x: {lo}, y: 0 }} }}
    action next(self) -> S {{
        S {{ ..self, x: if self.x < {hi} {{ self.x + 1 }} else {{ {lo} }} }}
    }}
    fn inv(self) -> Bool {{ self.y == 0 }}
}}
model probe {{ init = S::init; next = S::next; invariants = [S::inv]; }}
"""


def main(install: Path, out: Path) -> None:
    if not __debug__:
        raise RuntimeError("controls require enabled assertions")
    for width in (256, 1024):
        key = f"bounds{width}"
        capture.one(install, out, key, cycle(width))
        reply = json.loads((out / key / "result.json").read_bytes())
        assert reply["outcome"]["kind"] == "ok"
        assert (reply["distinct"], reply["generated"]) == (20, 21)
        assert reply["distinct_by_depth"] == list(range(1, 21))
        print(key, reply["distinct"], "states")


if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
