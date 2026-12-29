"""Compare a qualified Seq.all predicate with its free equivalent after specialization."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import run
from inventory import require
from receipt_checks import audited, exact
from validate import CORPUS


SOURCE = Path(__file__).resolve().relative_to(Path.cwd()).with_name("mixed.spock")
# Bind the two reachable values, opposing small definitions and sole invariant to the checks.
DIGEST = "90fe2ff693dbf44393665bd6fb5b7c4d18c934e1a4a0e016c5484d52b3342b00"
JUMP = [dict(action=None, args=[], state=dict(n=0)),
        dict(action="State::jump", args=[], state=dict(n=2))]
MEMBER = "fn small(x: Int) -> Bool { x < 2 }"


def check(entry: Path, broken: bool, log: Path, requests: set[str]) -> str | None:
    model = "mixed_bad" if broken else "mixed_ok"
    case = run.collect(str(entry), model, log)
    print(json.dumps(case, sort_keys=True), flush=True)
    require(case["lowered"] == ["unsupported generic functions", None], "wrong lowering profiles")
    code, stock = case["stock"]
    outcome = dict(kind="invariant", name="State::safe") if broken else dict(kind="ok")
    exact([code, stock["outcome"], stock["unchecked"], stock["trace"], stock.get("back_to")],
          [int(broken), outcome, [], JUMP if broken else [], None], f"{model}: wrong ordinary result")

    code, record = case["answer"]
    result = record["result"]
    exact(record, dict(model=model, profile=CORPUS["PROFILE"], experimental=True, unsigned=True,
                       result=result), f"{model}: wrong source envelope")
    CORPUS["shaped"](result)
    attempts = case["attempts"]
    require(attempts, f"{model}: no source attempt")
    request = attempts[-1]["request"]
    require(re.fullmatch("[0-9a-f]{64}", request) and request != "0" * 64 and request not in requests,
            f"{model}: invalid or reused request")
    requests.add(request)
    # Preserve refusals for diagnosis, but never accept one as a verdict.
    if result["status"] == "unverified":
        require(code == 15 and all(a["model"] == model and a["request"] == request
                                   and a["status"] == "unverified" for a in attempts),
                f"{model}: inconsistent refusal")
        return f"{entry}::{model}: {result['reason']}"

    exact(code, int(broken), f"{model}: wrong source exit")
    require(result["engine"] == "finite", f"{model}: expected finite composition")
    exact(result["generics"], dict(copies=[dict(function="identity", name="identity<Int>")], idle=[]),
          f"{model}: missing reached identity specialization")
    failure = dict(predicateFalse=dict(slot=0)) if broken else None
    audited(case, model, result, "ComposeStatementV11.Claim", {"spansC"} if broken else {"whole"}, failure)
    return None


def refusals(source: str, directory: Path, build: Path, lean: str) -> None:
    # The installed CLI can stop at Rust lowering. Send the same parsed graph
    # to the specializer so that a refusal upstream cannot mask a wrong copy.
    runner = directory / "Run.lean"
    runner.write_text("import V11SpecializeSearch\ndef main := F0.V11.Search.mainG\n")
    for name, old, new, reason in [
        ("owner", "State::small", "Missing::small", "Missing::small is no function"),
        ("member", "State::small", "State::below_two", "State::below_two is no function"),
        ("arity", MEMBER, "fn small(x: Int, y: Int) -> Bool { x < y }",
         "expected a function of 1 parameters, found 2"),
        ("parameter", MEMBER, "fn small(x: Bool) -> Bool { x }", "the type of a callback parameter"),
        ("result", MEMBER, "fn small(x: Int) -> Int { x }", "a callback of another type"),
        ("receiver", MEMBER, "fn small(self, x: Int) -> Bool { x < self.n }",
         "a callback with a receiver or type parameters"),
    ]:
        require(source.count(old) == 1, f"{name}: ambiguous edit")
        entry = directory / f"{name}.spock"
        entry.write_text(source.replace(old, new))
        code, graph = run.invoke([run.DUMPS[1], str(entry)])
        require(code == 0 and graph["entry"] == str(entry) and graph["lowered"]["mixed_ok"] is not None,
                f"{name}: expected a parsed graph rejected by ordinary lowering")
        path, cert = entry.with_suffix(".json"), entry.with_suffix(".cert")
        path.write_text(json.dumps(graph))
        result = subprocess.run([lean, "-j1", "--run", runner, path, "mixed_ok", "700", cert],
                                env=dict(os.environ, LEAN_PATH=str(build / "lib")),
                                capture_output=True, text=True, timeout=600)
        print(name, graph["lowered"]["mixed_ok"], result.stdout.strip(), flush=True)
        exact([result.returncode, result.stdout, result.stderr, cert.exists()],
              [1, f"refused\tsafe: {reason}\n", "", False], f"{name}: unexpected response {result}")


def main() -> None:
    build, lean = sys.argv[1:]
    print("SHA-256", {tool: run.digest(tool) for tool in (lean, run.BIN, *run.DUMPS)}, flush=True)
    require(run.digest(SOURCE) == DIGEST, "changed mixed fixture")
    source = SOURCE.read_text()
    require(source.count("State::small") == 1, "expected one qualified callback")
    with tempfile.TemporaryDirectory(dir="spock/target") as tmp:
        control = Path(tmp).resolve().relative_to(Path.cwd()) / SOURCE.name
        control.write_text(source.replace("State::small", "below_two"))
        # All three small functions share one signature in one dispatch.
        # Only Other accepts 2 but rejects 3. Only the free function accepts 3.
        owners = control.with_name("owners.spock")
        owners.write_text("struct Other { n: Int }\nimpl Other { fn small(x: Int) -> Bool { x == 2 } }\n"
                          + source.replace(".all(State::small)", ".all(State::small) && [2].all(Other::small)"
                                           " && !([3].all(Other::small)) && [3].all(small)"))
        log = Path(tmp).resolve() / "attempts.jsonl"
        os.environ["SPOCK_SOURCE_COSTS"] = str(log)
        requests: set[str] = set()
        errors = []
        for entry in (control, SOURCE, owners):
            for broken in (False, True):
                if reason := check(entry, broken, log, requests):
                    errors.append(reason)
        if errors:
            raise SystemExit("\n".join(errors))
        require(len(requests) == 6, "expected six distinct audited requests")
        refusals(source, control.parent, Path(build), lean)


if __name__ == "__main__":
    main()
