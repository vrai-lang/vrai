"""Does the record of a request hold? Run by `record.py` in a process of its own, in the job that made the record.

    python3 -B verify.py TOOLS LEAN PLACE record:PATH.spock::model

It takes nothing from the record on trust: what can be found again is found again, and compared. It can only withhold. Without
a reason to do so it copies the record to PLACE/verified.json, which says that the origin and the form hold, for the claim that
the record names. That is no count and no credit: see README.md for what a ledger has to ask besides.
"""
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import opened  # noqa: E402
from audit import FORM, Unread, audited, propose  # noqa: E402
from make import ROOT, graph_of, proof_of, sealed  # noqa: E402

WORD = "record:"
# Each field once, with its type. `None` says that this commit has no audit of the form.
FIELDS: dict[str, tuple[type, ...]] = dict(
    commit=(str,), run_id=(str,), run_attempt=(str,), receipts=(str,), entry=(str,), model=(str,), graph_sha256=(str,),
    policy_sha256=(str,), outcome=(str,), scope=(str,), constraints=(list,), pinned=(str,), audit_passed=(bool,),
    proof_sha256=(str,)) | {FORM: (bool, type(None))}
# What the automatic route reads of the checkout: what `policy.DIGEST` binds, what those files load, and this directory.
ROUTE = ("receipts.py", "../worker_limit.py", "../v11/prove.py", "../canonical/jobs.py", "../../cache_build.py", "origin/make.py",
         "origin/audit.py", "origin/Claimed.lean")
# The census has digests and no hint. `prove.py` reads it when it is loaded and holds its own targets to it, and no request.
CENSUS = str((propose.SYM / "../../census/files.tsv").resolve())
KINDS = (".lean", ".py", ".rs", ".toml", ".lock")  # what the tools are made of


class Withheld(Exception):
    """Why a result may not be counted."""


def need(ok: bool, why: str) -> None:
    if not ok:
        raise Withheld(why)


def requested(run: str) -> list[str]:
    """The requests of a run. One item of another kind spoils all of them."""
    items = run.replace(",", " ").split()
    other = [x for x in items if not x.startswith(WORD)]
    need(not other, f"the run has an item that is not {WORD} but {' '.join(other)[:80]!r}")
    need(bool(items), "the run asks for nothing")
    return items


def parsed(text: str) -> dict[str, Any]:
    def once(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        names = [k for k, _ in pairs]
        need(len(names) == len(set(names)), f"a field is there twice: {sorted({k for k in names if names.count(k) > 1})}")
        return dict(pairs)

    try:
        record = json.loads(text, object_pairs_hook=once)
    except ValueError as e:
        raise Withheld(f"the record is no JSON: {e}") from e
    need(isinstance(record, dict), "the record is no object")
    need(not (missing := FIELDS.keys() - record.keys()), f"missing fields: {sorted(missing)}")
    need(not (unknown := record.keys() - FIELDS.keys()), f"unknown fields: {sorted(unknown)}")
    for name, types in FIELDS.items():
        need(type(record[name]) in types, f"{name} has another type: {record[name]!r}")
    return record


def git(*words: str) -> str:
    done = subprocess.run(["git", "--no-replace-objects", *words], cwd=ROOT, capture_output=True, text=True, check=True)
    return done.stdout.strip()


def clean() -> None:
    changed = git("status", "--porcelain", "--untracked-files=all").splitlines()
    need(not changed, f"the checkout is not the commit: {changed[:3]}")


def tool_rules(at: Path, lean: Path) -> opened.Rules:
    """What may be read while the tools are made: Lean, Rust, and the code of this checkout."""
    home = Path.home()
    cargo = Path(os.environ.get("CARGO_HOME", home / ".cargo"))
    # The locks and the calendar of Cargo. It takes no source and no result from them.
    books = {str(cargo / x) for x in (".package-cache", ".package-cache-mutate", ".global-cache")}
    homes = (lean.parent.parent, cargo,
             Path(os.environ.get("RUSTUP_HOME", home / ".rustup")), Path(sys.base_prefix))

    def ours(path: str) -> bool:
        return any(opened.within(path, x) for x in homes)

    return opened.Rules(at, lambda path: ours(path) or path == CENSUS or opened.within(path, ROOT) and path.endswith(KINDS),
                        lambda path: ours(path) or opened.within(path, ROOT),  # compilers work where their sources are
                        lambda path: path in books)


def request_rules(at: Path, lean: Path, own: Path, graph: bytes) -> opened.Rules:
    """What may be read for one request: the tools of this job, the code of the route, and the source with its imports."""
    decides = propose.runpy.run_path(str(propose.HERE / "policy.py"))["DECIDES"]
    code = {str((propose.SYM / x).resolve()) for x in (*decides, *ROUTE)}
    source = {str((ROOT / x["path"]).resolve()) for x in json.loads(graph)["files"]}
    whole = (at / "build", at / "native", at / "surface_ast_dump", lean.parent.parent, Path(sys.base_prefix))
    known = {CENSUS, *code, *source}
    return opened.Rules(own, lambda path: path in known or any(opened.within(path, x) for x in whole),
                        lambda path: path == str(ROOT))


def tools_hold(at: Path, lean: Path) -> None:
    """The tools were made here from this commit alone, and nothing has changed them since."""
    try:
        opened.check(at.with_name(f"{at.name}.trace"), tool_rules(at, lean), [HERE / "make.py", propose.SYM / "SymHint.lean"])
    except opened.Refused as e:
        raise Withheld(f"the tools: {e}") from e
    need(sealed(at, "target", "tmp") == at.with_name(f"{at.name}.sha256").read_text().strip(), "the tools have changed")


def verify(at: Path, lean: Path, place: Path, item: str) -> None:
    """Withholds with a reason, or returns."""
    env = os.environ
    need(item in requested(env.get("RUN", "")), f"the run did not ask for {item}")
    own = place / "own"
    if not (own / "origin.json").is_file():
        raise Withheld(unmade(place))
    text = (own / "origin.json").read_text()
    record = parsed(text)
    head = git("rev-parse", "HEAD")
    need(record["commit"] == head == env.get("GITHUB_SHA"), f"another commit: {record['commit'][:40]}")
    clean()
    for name, value in (("run_id", env.get("GITHUB_RUN_ID")), ("run_attempt", env.get("GITHUB_RUN_ATTEMPT"))):
        need(record[name] == value, f"another {name}: {record[name][:40]}")
    trust = propose.prove["asked_trust"]().mode
    need(record["receipts"] == trust == "off", f"receipts are {record['receipts'][:10]}, and {trust} in this process")
    need(f"{WORD}{record['entry']}::{record['model']}" == item, f"another request: {record['entry']}::{record['model']}"[:200])
    graph = graph_of(at / "surface_ast_dump", record["entry"])
    need(record["graph_sha256"] == hashlib.sha256(graph).hexdigest(), "another graph than that of the source")
    need(record["policy_sha256"] == propose.DIGEST, "another policy")
    tools_hold(at, lean)
    need(record["proof_sha256"] == sealed(own / "run"), "the files of the proof are not those that the request left")
    try:
        opened.check(place / "trace", request_rules(at, lean, own, graph),
                     [HERE / "make.py", (ROOT / record["entry"]).resolve(), own / "run/proposal.json"])
    except opened.Refused as e:
        raise Withheld(f"trace: {e}") from e
    need(record["outcome"] == "safe", f"the outcome is {record['outcome'][:20]}")
    need(record["pinned"] == "no", "values were pinned")
    options = json.loads((own / "run/proposal.json").read_text())["options"]
    need(not any(x.startswith("pin=") for x in options), "values were pinned, and the record does not say so")
    try:
        found = audited(at / "build", lean, proof_of(own, record["model"]), place / "again", graph, record["model"])
    except Unread as e:
        raise Withheld(str(e)) from e
    for name in ("scope", "constraints", "audit_passed", FORM):
        need(record[name] == getattr(found, name), f"{name} is {record[name]!r}, and the root says {getattr(found, name)!r}")
    need(record["scope"] == "full", "the claim is projected")
    need(record["constraints"] == [], f"the claim is constrained: {record['constraints']}")
    need(record["audit_passed"] is True, "the audit of the root does not pass")
    need(record[FORM] is not None, "this commit has no audit of the form")
    need(record[FORM] is True, "the form is not general")
    (place / "verified.json").write_text(text)


def unmade(place: Path) -> str:
    """Why there is no record."""
    if (place / "refused").is_file():
        return (place / "refused").read_text().strip()
    if (place / "own/unread").is_file():
        return (place / "own/unread").read_text().strip()
    if not (place / "own/receipt.json").is_file():
        return "the request did not run to its end"
    receipt = json.loads((place / "own/receipt.json").read_text())
    return f"{receipt['outcome']}: {receipt['kind']}, {' '.join(str(receipt['detail']).split())[:200]}"


def main() -> None:
    at, lean, place = (Path(x).resolve() for x in sys.argv[1:4])
    try:
        verify(at, lean, place, sys.argv[4])
    except Withheld as e:
        print(f"withheld\t{e}")
        raise SystemExit(1)
    print("verified\t-")


if __name__ == "__main__":
    main()
