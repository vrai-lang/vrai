"""Exercise the proof and the refusals on small sources, including engine counterexamples."""
import json
import subprocess
import sys
from pathlib import Path

from run import HERE, Lane, check, copies, library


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
    run_cases(lane, engine, "pair", cases, 1)
    queue = (HERE / "controls/queue.spock").read_text()
    run_cases(lane, engine, "queue", {
        "queue": (queue, "ok"),
        "duplicate": (queue.replace(".push(k)", ".push(k).push(k)"), "ok"),
    }, 1)
    window = (HERE / "controls/window.spock").read_text()
    run_cases(lane, engine, "window", {
        "window": (window, "ok"),
        "intermittent": (window.replace("strongly_fair", "weakly_fair"), "property"),
        "no_fall": (window.replace("todo: self.todo - {i}", "todo: self.todo")
                          .replace("done: self.done | {i}", "done: self.done"), "property"),
    }, 2)


def run_cases(lane: Lane, engine: Path, model: str, cases: dict[str, tuple[str, str | None]], count: int) -> None:
    for name, (source, expected) in cases.items():
        d = lane.out / name
        d.mkdir()
        (d / "input.spock").write_text(source)
        graph = subprocess.run([lane.dump, "input.spock"], cwd=d, capture_output=True, check=True, timeout=60)
        (d / "input.json").write_bytes(graph.stdout)
        statuses = check(lane, d, model)
        if name == "duplicate":
            # True property, but our candidate queue domain omits reachable states.
            wanted = "open"
        elif expected == "ok":
            wanted = "checked"
        elif expected is None or name == "intermittent":
            wanted = "open"
        else:
            wanted = "refuted"
        if list(statuses.values()) != [wanted] * count:
            raise SystemExit(f"{name}: wanted {wanted}, got {statuses}")
        for pos, index in statuses:
            if wanted == "checked":
                if name == "queue":
                    # Keep the action body and swap only the bound arguments.
                    links = json.loads((d / "box.json").read_text())["properties"][f"{pos}.{index}"]["links"]
                    if len(links) != 2 or links[0] == links[1] or None in links:
                        raise SystemExit(f"expected two distinct shared jobs, got {links}")
                    code, log = lane.compile(d, "Swapped", f'''import Result{pos}_{index}
open F0.V11.QInd F0.V11.QInd.Result
{copies(links[::-1])}
''', seconds=240)
                    if not code or "(kernel)" not in log or "type mismatch" not in log.lower():
                        raise SystemExit(f"swapped binding should fail kernel conversion: {log[:500]}")
                continue
            # Also try the successful proposal on the changed graph. A writer
            # that merely stopped proposing could otherwise hide a false proof.
            box = "../window/box.json" if model == "window" else "box.json"
            shared = ""
            if name == "duplicate":
                shared = """theorem closure_refused :
    (b.next pair.1.base).all (b.shared pair.1.base pair.1.fairness pair.2) = false := kernel_rfl%"""
            code, log = lane.compile(d, f"Refused{index}", f'''import QPlan
import QShared
import QQuote
namespace F0.V11.QInd
def pair : TemporalContext × JudgedTwo := qind% "input.json" "{model}" {pos} {index}
def b : Box := ⟨sym% "{box}" "shape", sym% "{box}" "dom"⟩
def plan : Plan := sym% "{box}" "plan"
{shared}
theorem ranked_refused : plan.check b pair.1.base pair.1.fairness pair.2 = false := kernel_rfl%
theorem refused : b.check pair.1.base pair.1.fairness pair.2 = false := kernel_rfl%
end F0.V11.QInd
''', seconds=240)
            if code:
                raise SystemExit(log[:1000])
        if expected is None:
            print(f"{name} refused (fair action outside next)")
            continue
        report = subprocess.run([engine, "check", "input.spock", "--model", model, "--json", "--no-cache"],
                                cwd=d, capture_output=True, text=True, timeout=120)
        (d / "engine.log").write_text(report.stdout + report.stderr)
        data = json.loads(report.stdout)
        if (data["outcome"]["kind"] != expected or (expected == "ok" and data.get("unchecked"))
                or (expected != "ok" and not data["trace"])):
            raise SystemExit(f"{name}: {report.stdout[:600]}")
        print(f"{name}: {wanted}, Spock {expected}", flush=True)


if __name__ == "__main__":
    main()
