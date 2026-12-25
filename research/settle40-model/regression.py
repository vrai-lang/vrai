"""MultiPaxos #40: a commit notice must carry the chosen command, not only its slot.

The full scaled search needs about 48 GB. --max-distinct bounds it for a 16 GB runner:
Spock stops only between levels, so every behavior up to the reported depth is checked.
"""
import argparse
import json
from pathlib import Path
import subprocess

# The slot-only notice violates linearizable at this depth, so a bounded search must pass it.
VIOLATION_DEPTH = 20


def replace_once(source: str, old: str, new: str) -> str:
    if source.count(old) != 1:
        raise ValueError(f"expected exactly one {old!r}")
    return source.replace(old, new)


def edit_small(source: str, old: str, new: str) -> str:
    start, marker, rest = source.partition("model small {")
    # The replica declarations contain braces. Scope the edit to the entire small entry.
    body, end, tail = rest.partition("\n}")
    return start + marker + replace_once(body, old, new) + end + tail


def with_agreement(source: str) -> str:
    agreement = """impl State {
    fn agreement(self) -> Bool {
        all a: Replica, b: Replica, s: Slot {
            s <= self.node[a].commit_up_to && s <= self.node[b].commit_up_to
                ==> self.node[a].insts[s].cmd == self.node[b].insts[s].cmd
        }
    }
"""
    source = replace_once(source, "impl State {", agreement)
    return edit_small(source, "State::linearizable]", "State::linearizable, State::agreement]")


def inputs(source: str) -> dict[str, str]:
    def scale(text: str) -> str:
        return edit_small(text, "const MAX_BALLOT = 2;", "const MAX_BALLOT = 3;")

    # The rule before the fix: the follower commits and applies its own accepted command.
    slot_only = replace_once(source, "status: Committed, cmd: m.cmd }", "status: Committed }")
    slot_only = replace_once(slot_only, "written(m.cmd, n.kvalue)", "written(n.insts[s].cmd, n.kvalue)")
    scaled = scale(source)
    cases = {
        "small": with_agreement(source),
        "slot-only-small": with_agreement(slot_only),
        "slot-only-scaled": scale(slot_only),
        "scaled": with_agreement(scaled),
    }
    # Each extra negated step property must fail on the intended transition.
    # Blocking delivery or manufacturing a new vote cannot satisfy both controls.
    delivery = """
        !exists r: Replica, w: Write, rd: Read {
            self.node[r].leader != Some(r)
                && self.node[r].commit_up_to == 0
                && self.node[r].insts[1].cmd == Some(VOTE)
                && self.node[r].insts[1].voted.cmd == Some(VOTE)
                && next.node[r].commit_up_to == 1
                && next.node[r].insts[1].status == Committed
                && next.node[r].insts[1].cmd == Some(Put(w))
                && next.node[r].insts[1].voted == self.node[r].insts[1].voted
                && next.node[r].kvalue == Some(w)
        }"""
    finish = """
        !exists w: Write, rd: Read {
            next.terminated()
                && next.ack_pos(Put(w)) < next.req_pos(Get(rd))
                && next.result_of(Get(rd)) == Some(w)
        }"""
    for name, predicate in [("matching", delivery.replace("VOTE", "Put(w)")),
                            ("stale", delivery.replace("VOTE", "Get(rd)")), ("finish", finish)]:
        probe = "impl State {\n    fn no_witness(self, next: State) -> Bool {" + predicate + "\n    }\n"
        marker = "model small {"
        cases[name] = replace_once(replace_once(scaled, "impl State {", probe), marker,
                                   marker + "\n    step_properties = [State::no_witness];")
    return cases


# Raw exit, outcome and, for a witness, the action of its last step.
VIOLATIONS = {
    "slot-only-small": (12, {"kind": "invariant", "name": "State::agreement"}, None),
    "slot-only-scaled": (12, {"kind": "invariant", "name": "State::linearizable"}, None),
    "matching": (13, {"kind": "step_property", "name": "State::no_witness"}, "State::handle_commit_notice"),
    "stale": (13, {"kind": "step_property", "name": "State::no_witness"}, "State::handle_commit_notice"),
    "finish": (13, {"kind": "step_property", "name": "State::no_witness"}, "State::handle_accept_replies"),
}


def check(name: str, status: int, report: dict, bounded: bool) -> None:
    outcome = report["outcome"]
    if report["model"] != "small" or report["unchecked"] != [] or report["distinct"] <= 0:
        raise SystemExit(f"{name}: incomplete search")
    if name in VIOLATIONS:
        exit_code, expected, action = VIOLATIONS[name]
        if status != exit_code or outcome != expected or not report["trace"]:
            raise SystemExit(f"{name}: expected {expected}, got exit {status} and {outcome}")
        if action is not None and report["trace"][-1]["action"] != action:
            raise SystemExit(f"{name}: the witness does not end in {action}")
        if name == "slot-only-scaled" and report["depth"] != VIOLATION_DEPTH:
            raise SystemExit(f"{name}: violation moved to depth {report['depth']}")
    elif name == "scaled" and bounded and outcome.get("cause") == "budget":
        if status != 20 or report["depth"] < VIOLATION_DEPTH:
            raise SystemExit(f"{name}: stopped at depth {report['depth']}, before {VIOLATION_DEPTH}")
    elif status != 0 or outcome != {"kind": "ok"}:
        raise SystemExit(f"{name}: expected complete success, got exit {status} and {outcome}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("spock", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("--max-distinct", type=int, help="bound the scaled search")
    parser.add_argument("--lower-only", action="store_true")
    args = parser.parse_args()
    args.out.mkdir()
    for name, source in inputs(args.source.read_text()).items():
        path = args.out / f"{name}.spock"
        path.write_text(source)
        cmd = [args.spock, "check", path, "--model", "small", "--no-config", "--no-cache"]
        if args.lower_only:
            subprocess.run([*cmd, "--ir-json", args.out / f"{name}.ir.json"], check=True)
            continue
        bounded = name == "scaled" and args.max_distinct is not None
        if bounded:
            cmd += ["--max-distinct", str(args.max_distinct)]
        raw = args.out / f"{name}.json"
        with raw.open("wb") as stdout, (args.out / f"{name}.stderr").open("wb") as stderr:
            status = subprocess.run([*cmd, "--ignore-expect", "--json"], stdout=stdout, stderr=stderr).returncode
        if not raw.stat().st_size:
            raise SystemExit(f"{name}: no report, exit {status}, see {args.out / f'{name}.stderr'}")
        report = json.loads(raw.read_bytes())
        print(name, status, report["outcome"], f"distinct={report['distinct']}",
              f"generated={report['generated']}", f"depth={report['depth']}", flush=True)
        check(name, status, report, bounded)


if __name__ == "__main__":
    main()
