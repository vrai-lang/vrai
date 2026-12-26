"""Black-box controls. Only tests name examples or compare with an engine."""
import json
from pathlib import Path
import subprocess
import sys

from experimental import HERE, Tools, prove
from prove import ENGINE_SECONDS, ROOT


def engine(spock: Path, src: Path, model: str, expected: str) -> None:
    result = subprocess.run([spock, "check", src, "--model", model, "--no-cache", "--ignore-expect", "--json"],
                            capture_output=True, text=True, timeout=ENGINE_SECONDS)
    if expected == "ok":
        assert result.returncode == 0 and json.loads(result.stdout)["outcome"]["kind"] == "ok", result
    elif expected == "tie":
        assert result.returncode == 150 and "choose" in result.stdout + result.stderr, result
    else:
        assert result.returncode != 0 and expected in result.stdout + result.stderr, result


def main() -> None:
    build, out, lean, dump, spock = (Path(x).resolve() for x in sys.argv[1:])
    tools = Tools(lean, build / "lib", dump)
    out.mkdir(parents=True)
    source = (HERE / "Pairs.spock").read_text()
    insert = "Self { marked: self.marked | {(r, c)} }"
    toggle = """if (r, c) in self.marked {
                Self { marked: self.marked - {(r, c)} }
            } else {
                Self { marked: self.marked | {(r, c)} }
            }"""
    for case, old, new, answer in [
        ("product", "", "", "ok"),
        ("toggle", insert, toggle, "ok"),
        ("else", insert, toggle.replace("else {", "else { require c == c1;"), "can't name atoms"),
        ("edge", "Self { marked:", "require c == c1; Self { marked:", "can't name atoms"),
        ("predicate", "self.marked.len() <= 4", "!( (r1, c1) in self.marked )", "can't name atoms"),
        ("start", "marked: {}", "marked: {(r1, c1)}", "can't name atoms"),
    ]:
        path = out / f"{case}.spock"
        path.write_text(source.replace(old, new))
        engine(spock, path, "grid", answer)
        outcome = prove(tools, out / case, f"{path}::grid", join=True)
        want = "joined safe\t16" if answer == "ok" else "refused"
        assert outcome.startswith(want), (case, outcome)
        if case == "product":
            (out / case / "Baseline.lean").write_text("""import Result
import V11OrbitRefuse
open F0.V11
theorem baseline : SilentO graph model :=
  silentO_of_refused (why := "several symmetric types") kernel_rfl%
""")
            tools.run(out / case, "Baseline")
        if case in ("edge", "else"):
            assert "Row 2 true" in outcome and "Col 2 false" in outcome, outcome
            (out / case / "Counter.lean").write_text("""import Result
import RenameCounter
open F0.V11
theorem asymmetric : ∃ q fs, Rename.read graph model = .ok (q, fs) ∧ ¬ Rename.Laws q fs :=
  Rename.counterexample kernel_rfl%
""")
            tools.run(out / case, "Counter")
            tools.audit(out / case, "Counter", "asymmetric", "not_symmetric")
        print(case, outcome, flush=True)
    fixture = ROOT / "spock/crates/spock/tests/fixtures/symmetry_choose.spock"
    engine(spock, fixture, "sym", "tie")
    outcome = prove(tools, out / "tie", f"{fixture}::sym", join=True)
    assert outcome.startswith("refused"), outcome
    print("tie", outcome, flush=True)


if __name__ == "__main__":
    main()
