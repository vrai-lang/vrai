"""Source-only controls. Synthetic signed leaves exercise the decoded graph boundary."""
import copy
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "b1feas"))
from capture import DIE, MIN, sample, update


def repeated(extra: bool) -> str:
    # Every helper body doubles the preceding call. The last two unused
    # definitions put the total on adjacent sides of the node boundary.
    helpers = ["fn f0(x: Int) -> Int { x }"]
    for i in range(1, 12):
        call = f"f{i-1}(x)"
        helpers.append(f"fn f{i}(x: Int) -> Int {{ {call} + {call} }}")
    padding = " + ".join(f"f{i}(x)" for i in (11, 8, 7, 5, 2, 0))
    helpers.append(f"fn unused(x: Int) -> Int {{ {padding} }}")
    helpers.append("fn last() -> Bool { " + ("!true" if extra else "true") + " }")
    return sample(update("self.x"), helpers="\n".join(helpers))


def sources() -> dict[str, str]:
    def integer(value: str) -> str:
        return sample(update(value))

    def bounded(x: str, y: str = "Int") -> str:
        return integer("self.x").replace("x: Int, y: Int", f"x: {x}, y: {y}")

    cases = {
        "die_hard": DIE.read_text(),
        "neg": integer("-5"),
        "minimum": integer("-9223372036854775808"),
        "maximum": integer("9223372036854775807"),
        "zero": integer("0"),
        "minus": integer("0 - self.y"),
        "plus": integer("self.x + self.y"),
        "not": sample(update("0"), "!(self.x == 3)"),
        "flat": integer("if self.x < 0 { 1 } else { 2 }"),
        "nested": integer("if self.x < 0 { if true { 1 } else { 0 } } else { 2 }"),
        "conditionalLet": integer("if true { let a = 1; a } else { 2 }"),
        "shadow": sample("let a = 0; let a = a + 1; " + update("a")),
        "crossSort": sample("let a = true; let a = 0; " + update("a")),
        "require": sample("require self.x < 3; " + update("self.x + 1")),
        "singleton": bounded("0..=0"),
        "reversed": bounded("9..=4"),
        "negative": bounded("-1..=1"),
        "exclusive": bounded("0..4"),
        "split": bounded("0..=2047", "0..=2047"),
        "over": bounded("0..=2047", "0..=2048"),
        "point": bounded("0..=255"),
        "pastPoint": bounded("0..=256"),
        "atNodes": repeated(False),
        "overNodes": repeated(True),
        "high": bounded("9223372036854775807..=9223372036854775807"),
        "call": sample(update("min(self.x, self.y)"), helpers=MIN),
        "forbiddenUnused": sample(update("0"), helpers="fn f(x: Int) -> Int { x * 2 }"),
    }
    for op, name in [("*", "mul"), ("/", "div"), ("%", "rem")]:
        cases[name] = integer(f"self.x {op} self.y")
    for op, name in [("==", "eq"), ("!=", "ne"), ("<", "lt"), (">", "gt"),
                     ("<=", "le"), (">=", "ge")]:
        cases[name] = sample(update("0"), f"self.x {op} self.y")
    for op, name in [("&&", "and"), ("||", "or")]:
        cases[name] = sample(update("0"), f"true {op} false")
    return cases


def patch(root: dict, old: int, new: int) -> dict:
    graph = copy.deepcopy(root)
    hits = 0

    def replace(node: object) -> None:
        nonlocal hits
        if isinstance(node, dict):
            if node == {"Int": old}:
                node["Int"] = new
                hits += 1
            else:
                for value in node.values():
                    replace(value)
        if isinstance(node, list):
            for value in node:
                replace(value)

    replace(graph)
    if hits != 1:
        raise ValueError(f"expected a single leaf {old}, got {hits}")
    return graph


def export(install: Path, out: Path) -> None:
    data = {}
    for key, src in sources().items():
        root = out / key
        root.mkdir()
        name = "die_hard.spock" if key == "die_hard" else "probe.spock"
        (root / name).write_text(src)
        graph = subprocess.run([install / "surface_ast_dump", name], cwd=root,
                               capture_output=True, check=True).stdout
        value = json.loads(graph)
        if "error" in value or not value.get("files"):
            raise ValueError((key, value))
        data[key] = value
        (root / "graph.json").write_bytes(graph)
    for key, parent, old, new in [("doubleNeg", "neg", 5, -5),
                                  ("above", "maximum", 2**63-1, 2**63),
                                  ("below", "minimum", -(2**63), -(2**63)-1)]:
        root = out / key
        root.mkdir()
        (root / "graph.json").write_text(json.dumps(patch(data[parent], old, new)))
    print(f"Exported {len(data)} sources and three malformed graph controls")


if __name__ == "__main__":
    export(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
