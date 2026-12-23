"""Parse each mutated source afresh. A parser error never counts as a refusal."""
from pathlib import Path
import shutil
import subprocess
import sys

dump, out = map(Path, sys.argv[1:])
shutil.copytree("cases", out / "cases", dirs_exist_ok=True)
source = Path("cases/checked.spock").read_text()
cases = {
    "valid": ("", ""),
    "outside": ("N = 2", "N = 1"),
    "empty": ("N = 2", "N = -1"),
    "overflow": ("N = 2", "N = 9223372036854775807"),
    "badBound": ("N + 1", "true"),
    "underflow": ("0..N + 1", "0..(-9223372036854775807 - 1)"),
    "badAlias": ("type Index = 0..N + 1;", "type Index = Index;"),
    "oversized": ("State { part: Part { flag: true, x: 2 } }",
                  "any i in 0..65, j in 0..65 { State { part: Part { flag: true, x: 2 } } }"),
    "divisionProduct": ("State { part: Part { flag: true, x: 2 } }",
                        "any i in 0..65, j in 0..(130 / 2) { State { part: Part { flag: true, x: 2 } } }"),
    "oversizedPrefix": ("State { part: Part { flag: true, x: 2 } }",
                        "any i in 0..4097, j in 0..0 { State { part: Part { flag: true, x: 2 } } }"),
    "badPayload": ("struct Part", "type Message = | Put { value: Int } | Empty\n"
                   "fn unused() -> Message { Put {} }\nstruct Part"),
    "missing": ("flag: true, ", ""),
    "wrong": ("x: 2", "x: false"),
    "unknown": ("flag: true", "bogus: true"),
    "duplicate": ("flag: true", "flag: true, flag: false"),
    "unknownRecord": ("part: Part {", "part: Absent {"),
    "wrongOwner": ("part: Part { flag: true, x: 2 }", "part: abstract_model::View { n: 2 }"),
    "badTarget": ("abstract_model::main", "abstract_model::missing"),
    "badMethod": ("State::project", "State::missing"),
    "badReturn": ("-> abstract_model::View", "-> State"),
    "restricted": ("init = State::init;", "init = State::init; constraints = [];"),
    "badEntry": ("init = State::init;", "init = State::init; typo = [];"),
}
for name, (old, new) in cases.items():
    if old and source.count(old) != 1:
        raise ValueError(name)
    (out / "cases/checked.spock").write_text(source.replace(old, new))
    graph = subprocess.check_output([dump, "cases/checked.spock"], cwd=out)
    (out / f"{name}.json").write_bytes(graph)
(out / "cases/checked.spock").write_text(source)
