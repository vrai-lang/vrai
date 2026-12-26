"""Exercise the proof and the refusals on small sources, including engine counterexamples."""
import json
import subprocess
import sys
from pathlib import Path

from run import HERE, Lane, check, library


def main() -> None:
    lane = Lane(sys.argv[1:5])
    engine = Path(sys.argv[5]).resolve()
    library(lane)
    src = (HERE / "controls/pair.spock").read_text()
    fair = next(line for line in src.splitlines() if "fairness =" in line)
    one = src.replace("type Id;", "type Id; const ONLY: Id;").replace(
        "type Id = {a, b};", "type Id = {a, b}; const ONLY = a;")
    cases = {
        "weak": (src, "ok"),
        "strong": (src.replace("weakly_fair", "strongly_fair"), "ok"),
        "stutter": (src.replace(fair, ""), "property"),
        "one": (one.replace("s.signal(i)", "s.signal(ONLY)"), "property"),
        "disabled": (src.replace("require !", "require "), "property"),
        "illegal": (src.replace("any i: Id { self.signal(i) }", "self"), None),
    }
    for name, (source, expected) in cases.items():
        d = lane.out / name
        d.mkdir()
        (d / "input.spock").write_text(source)
        graph = subprocess.run([lane.dump, "input.spock"], cwd=d, capture_output=True, check=True, timeout=60)
        (d / "input.json").write_bytes(graph.stdout)
        statuses = check(lane, d, "pair")
        wanted = "checked" if expected == "ok" else "open"
        if list(statuses.values()) != [wanted]:
            raise SystemExit(f"{name}: wanted {wanted}, got {statuses}")
        if wanted == "open":
            pos, index = next(iter(statuses))
            code, log = lane.compile(d, "Refused", f'''import QProof
import QQuote
namespace F0.V11.QInd
def pair : TemporalContext × JudgedTwo := qind% "input.json" "pair" {pos} {index}
def b : Box := ⟨sym% "box.json" "shape", sym% "box.json" "dom"⟩
theorem refused : b.check pair.1.base pair.1.fairness pair.2 = false := kernel_rfl%
end F0.V11.QInd
''', seconds=240)
            if code:
                raise SystemExit(log[:1000])
        if expected is None:
            print(f"{name} refused (fair action outside next)")
            continue
        report = subprocess.run([engine, "check", "input.spock", "--model", "pair", "--json", "--no-cache"],
                                cwd=d, capture_output=True, text=True, timeout=120)
        (d / "engine.log").write_text(report.stdout + report.stderr)
        data = json.loads(report.stdout)
        if data["outcome"]["kind"] != expected or data.get("unchecked") or (expected != "ok" and not data["trace"]):
            raise SystemExit(f"{name}: {report.stdout[:600]}")
        print(f"{name}: {wanted}, Spock {expected}", flush=True)


if __name__ == "__main__":
    main()
