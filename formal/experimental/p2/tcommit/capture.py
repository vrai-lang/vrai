"""Isolated parent for an unsealed VM child. No installed verification."""
from hashlib import sha256
import json
from pathlib import Path
import secrets
import subprocess

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "spock/specs/tcommit.spock"
MODEL = "three_rms"
TAG = "vrai.tcommit-source/1"
ROOT = "F0029.RustSearch.Run.verified"
SETTINGS = dict(backend="Vm", workers=1, gpu=False, progress=False, cache=False,
                max_distinct=None, expected_distinct=None, max_memory_bytes=None, coi=False, por=False)


def require(ok: bool, why: str) -> None:
    if not ok:
        raise ValueError(why)


def encode(obj: object) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def digest(data: bytes) -> str:
    return sha256(data).hexdigest()


def identity(run: str, program: dict, files: dict, tools: dict) -> dict:
    return dict(entry=SOURCE.name, model=MODEL, run=run,
                bindings=digest(encode([MODEL, program["consts"], program["types"]])),
                sources=digest(encode(files)), graph=digest(encode([SOURCE.name, files, []])),
                settings=digest(encode(SETTINGS)), tools=digest(encode(tools)))


def capture(raw: Path, folder: Path) -> str:
    require(not (raw / "checker").exists(), "expected an unsealed VM")
    source = SOURCE.read_bytes()
    require(digest(source) == "24f339d4ea4cc69cc73d68e69d51a799c8ef520e22af381c583bfae10e08f831",
            "source changed")
    files = {SOURCE.name: source.decode()}
    tools = {n: digest((raw / n).read_bytes()) for n in ("surface_ast_dump", "spock")}
    graph = subprocess.check_output([raw / "surface_ast_dump", "--inventory", SOURCE.name],
                                    cwd=SOURCE.parent)
    require(digest(graph) == "94f196b5229223ea636a78c58f06e1fce8488918aaa7d16f4a86f1bb3f5bdd50",
            "source graph changed")
    (folder / "graph.json").write_bytes(graph)
    rows = (folder / "quantified/rows.json").read_bytes()
    original, expanded, ordered = json.loads(rows)
    run = secrets.token_hex(32)
    parent = identity(run, expanded, files, tools)
    args = [str(raw / "spock"), "check", SOURCE.name, "--root", ".", "--model", MODEL,
            "--workers", "1", "--local", "--no-config", "--no-cache", "--no-gpu",
            "--ignore-expect", "--json"]
    env = dict(SPOCK_VM="1", SPOCK_PACK="0", SPOCK_SROA="0", SPOCK_FLAT="0",
               VRAI_CAPTURE=run, VRAI_P2_TERMINAL="quantified")
    proc = subprocess.run(args, env=env, cwd=SOURCE.parent, check=True, capture_output=True, timeout=90)
    (folder / "vm.log").write_bytes(proc.stderr)
    (folder / "vm.json").write_bytes(proc.stdout)
    events = []
    for line in proc.stderr.splitlines():
        prefix, name, body = line.split(b" ", 2)
        require(prefix == b"#273", "unexpected diagnostic")
        events.append((name.decode(), json.loads(body)))
    require([k for k, _ in events] == ["edges", "edges", "input", "execution"] +
            ["row"] * 34 + ["result", "ir"], "wrong event sequence")
    _, _, inp, execution, *cover, result, ir = [v for _, v in events]
    require(events[:2] == [("edges", []), ("edges", [])] and
            inp == dict(entry=SOURCE.name, model=MODEL, root=".", source=source.decode()) and
            SOURCE.read_bytes() == source, "source or import changed")
    require(ir == expanded == execution["program"] and original != expanded and
            execution["run"] == result["run"] == run and execution["check"] is True and
            execution["total_actions"] == [0] and result["files"] == [SOURCE.name] and
            result["model"] == MODEL and result["settings"] == SETTINGS and
            all(execution[k] == v for k, v in SETTINGS.items() if k not in ("gpu", "cache")) and
            not result["cached"] and not result["continuation"], "wrong VM execution")
    report = result["report"]
    public = json.loads(proc.stdout)
    require(public["outcome"] == {"kind": "ok"} and report["outcome"] == "Ok" and
            report["distinct"] == public["distinct"] == len(cover) == 34 and
            public["generated"] == report["generated"] == 94 and
            report["unchecked"] == public["unchecked"] == [] and
            cover == [s for s, _ in ordered] and sum(len(es) for _, es in ordered) == 93,
            "ordered replay differs from VM")
    observed = identity(execution["run"], ir, {inp["entry"]: inp["source"]},
                        {n: digest((raw / n).read_bytes()) for n in tools})
    require(observed == parent, "parent/child disagreement")
    fn, = [ir["fns"][i] for i in ir["model"]["invariants"]]
    lo, hi = fn["span"]["lo"], fn["span"]["hi"]
    key = dict(model=dict(entry=SOURCE.name, binding=dict(model=MODEL, bindings={})),
               kind="invariant", name=fn["name"], specialization=[], occurrence=0,
               origin=dict(setting=dict(site=dict(file=SOURCE.name, lo=lo, hi=hi), position=0)))
    # Scope options express this private parent's requirements. The child argv is
    # retained separately. Never adapt an issued /3 recording packet.
    options = [["experimental-certified-run", ""], ["experimental-require-certification", ""],
               ["model", MODEL]]
    trace = [args, env, tools, digest(proc.stderr), digest(proc.stdout), digest(rows)]
    packet = dict(schema="vrai.rust-search/1", requested=parent, observed=observed,
                  options=options, graph=json.loads(graph), program=ir, settings=SETTINGS,
                  requests=[dict(key=key, resolution="resolved")],
                  mandatory=["initialization", "type_checks"], capture=digest(encode(trace)),
                  cached=False, unchecked=[], distinct=len(cover), exit=proc.returncode,
                  kind="ok", cover=cover, rows=[], name="", origin=None)
    wire = encode(dict(contract=TAG, packet=packet, emissions=json.loads(rows)[2]))
    (folder / "parent.json").write_bytes(encode(dict(identity=parent, trace=trace)))
    (folder / "rust-run.json").write_bytes(wire)
    return digest(wire)
