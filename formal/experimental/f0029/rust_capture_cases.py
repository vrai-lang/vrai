"""Read the same child outputs independently with the #273 collector."""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SPOCK = HERE.parents[2] / "spock"
SOURCE = SPOCK / "specs/lost_update.spock"
SINGLETON = SPOCK / "crates/spock/tests/fixtures/singleton_search.spock"
# Source, engine exit, cover or trace length, requested predicate.
MODELS = {
    "three_rms": (SOURCE.with_name("tcommit.spock"), 0, 34, "State::consistent"),
    "one_proc": (SOURCE, 0, 3, "State::no_lost_update"),
    "two_procs": (SOURCE, 12, 5, "State::no_lost_update"),
    "singleton_safe": (SINGLETON, 0, 1, "State::no_lost_update"),
    "singleton_bad": (SINGLETON, 12, 1, "State::terminated"),
    "b0_safe": (SINGLETON.with_name("b0_safe.spock"), 0, 2, "Lamps::exclusive"),
    "b0_bad": (SINGLETON.with_name("b0_bad.spock"), 12, 2, "Lamps::daylight"),
}
COLLECTOR = runpy.run_path(str(SPOCK / "crates/spock/src/certified_run.py"))
parse = COLLECTOR["parse"]
encode = COLLECTOR["encode"]
require = COLLECTOR["require"]
records = COLLECTOR["records"]
one = COLLECTOR["one"]


def read_child(directory: Path, source: Path, model: str, run: str, pins: dict[str, str],
               stdout: bytes, stderr: bytes, exit_code: int) -> dict:
    env = dict(COLLECTOR["ENV"], VRAI_CAPTURE=run)
    entry = source.name
    export = subprocess.run([directory / "surface_ast_dump", "--inventory", entry],
                            cwd=source.parent, env=env, capture_output=True, timeout=60, check=True)
    graph = parse(export.stdout)
    events = records(export.stderr)
    files = COLLECTOR["sources"](source.parent, graph)
    edges = events["edges"][0]
    bindings = one([b for b in events["bindings"] if b[0] == model], "selected binding")
    inventory = one([i for i in graph["inventory"] if i["model"] == model], "inventory")
    identity = COLLECTOR["identity"](entry, model, bindings, files, edges,
                                     COLLECTOR["SETTINGS"], pins, run)
    argv = ["check", entry, "--root", ".", "--model", model, "--workers", "1",
            "--local", "--no-config", "--no-cache", "--no-gpu", "--ignore-expect", "--json"]
    frozen = COLLECTOR["Frozen"](entry, model, graph, files, edges, inventory, identity,
                                 argv, env, pins)
    child = subprocess.CompletedProcess([directory / "spock", *argv], exit_code, stdout, stderr)
    return COLLECTOR["observe"](frozen, child, parse(stdout)).packet


def compare(directory: Path, scratch: Path, model: str) -> str:
    source, code, entries, invariant = MODELS[model]
    folder = scratch / model
    packet = parse((folder / "rust-run.json").read_bytes())
    raw = (folder / "stderr").read_bytes()
    events = records(raw)
    run = one(events["result"], "result")["run"]
    execution = one(events["execution"], "compiler input")
    pins = {key: sha256((directory / key).read_bytes()).hexdigest()
            for key in ("spock", "surface_ast_dump", "build.txt")}
    manifest = directory / "checker/manifest.json"
    if manifest.is_file():
        pins["checker"] = sha256(manifest.read_bytes()).hexdigest()
    expected = read_child(directory, source, model, run, pins, (folder / "stdout").read_bytes(), raw, code)
    for key in ("requested", "observed", "graph", "program", "kind", "name", "rows", "origin",
                "cached", "unchecked", "distinct", "cover", "exit", "capture"):
        require(encode(packet[key]) == encode(expected[key]), f"{model}: collector disagrees on {key}")
    require(execution["run"] == run and execution["program"] == expected["program"], "executed IR")
    require(packet["options"] == [["experimental-certified-run", ""],
                                  ["experimental-require-certification", ""], ["model", model]],
            "ordered parent invocation")
    require(packet["mandatory"] == ["initialization", "type_checks"], "mandatory checks")
    require(packet["settings"] == COLLECTOR["SETTINGS"], "effective settings")
    require([req["key"]["name"] for req in packet["requests"]] == expected["invariants"],
            "request order")
    require(packet["schema"] == "vrai.rust-search/1", "packet version")
    if code == 0:
        require(len(packet["cover"]) == packet["distinct"] == entries and not packet["rows"], "cover")
    else:
        require(len(packet["rows"]) == entries and not packet["cover"]
                and packet["name"] == invariant, "trace")
    print(f"{model}: #273 agrees, engine {code}, cover {len(packet['cover'])}, "
          f"rows {len(packet['rows'])}, capture only")
    return run


def installed(directory: Path, model: str, code: int) -> None:
    # Separate invocation of the installed parent, including an explicit root.
    args = [directory / "spock", "check", "--experimental-require-certification",
            "--root", SOURCE.parent, "--experimental-certified-run", SOURCE, f"--model={model}"]
    result = subprocess.run(args, capture_output=True, timeout=660)
    public = parse(result.stdout)
    require(result.returncode == public["exit"] == 15 and public["verdict"] == "incomplete"
            and public["evidence"] is None and public["engine"]["exit"] == code
            and public["engine"]["report"]["model"] == model, f"strict refusal: {public}")
    print(f"{model}: installed capture withheld certification, engine {code}, strict 15")


def main(directory: Path, scratch: Path) -> None:
    cases = ("one_proc", "two_procs")
    require(len({compare(directory, scratch, m) for m in cases}) == 2, "reused nonce")
    for model in cases:
        installed(directory, model, MODELS[model][1])


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
