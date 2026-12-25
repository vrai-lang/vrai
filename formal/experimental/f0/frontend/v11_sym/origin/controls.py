"""Controls of the origin record: what must not pass as an automatic general proof, each for its own reason.

    python3 -B controls.py BUILD OUT LEAN DUMP

BUILD and DUMP are what `../hosted.py` gives every suite. They are not used, because a record needs tools that its own job has
made. So this makes them, takes real requests, and then changes one thing at a time: a field, a file of the proof, a tool, the
environment, or what a program reads while the request runs. Every change is taken back, and the last check is that the first
records still say what they said before.
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import record  # noqa: E402
from audit import FORM, SYM, propose  # noqa: E402
from make import PYTHON, ROOT  # noqa: E402

LEASE = "record:formal/experimental/f0/frontend/v11_sym/auto/development/lease.spock::six"
BEANS = "record:spock/specs/coffee_can.spock::hundred_beans"  # its fairness and its properties are left out
FIFO = "record:spock/specs/fifo.spock::three_messages"  # it has a constraint
ORDER = "record:spock/examples/order_pipeline.spock::validated_orders"  # full and general, so its record holds
LIGHTS = "record:formal/experimental/f0/frontend/v11_sym/origin/lights.spock::two"  # a list of states, found by the proposer
HINT = SYM / "hints/coffee_can.spock"
LISTED = "the form is not general"
# A native program in the place of the one that reads requests. It does one thing more, and then the same as before.
OTHER = r"""#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <unistd.h>
int main(int argc, char **argv) {
  char here[PATH_MAX], mine[PATH_MAX + 16];
  if (!getcwd(here, sizeof here)) return 7;
  snprintf(mine, sizeof mine, "%s/peeked", here);
  %s
  execv(REAL, argv);
  return 8;
}
"""
READS = 'FILE *f = fopen(FILE_, "r"); if (!f || fgetc(f) == EOF) return 9; fclose(f);'
# It gives a hint a name in its own directory, from the checkout, where the log shows no whole path of it.
LINKS = 'if (chdir(ROOT_) || (link(FILE_, mine) && errno != EEXIST) || chdir(here)) return 9; ' \
        'FILE *f = fopen(mine, "r"); if (!f || fgetc(f) == EOF) return 9; fclose(f);'
WRITES = 'FILE *f = fopen(FILE_, "w"); if (!f || fputs("kept", f) < 0) return 9; fclose(f);'
COUNT = 0


def need(ok: bool, what: str) -> None:
    global COUNT
    if not ok:
        raise SystemExit(f"FAILED {what}")
    COUNT += 1
    print(f"passed\t{what}", flush=True)


@contextmanager
def environment(**values: str) -> Iterator[None]:
    before = {k: os.environ.get(k) for k in values}
    os.environ.update(values)
    try:
        yield
    finally:
        for k, v in before.items():
            if v is None:
                del os.environ[k]
            else:
                os.environ[k] = v


@contextmanager
def written(path: Path, data: bytes) -> Iterator[None]:
    """Another content for a file, or a new file, for a while."""
    before = path.read_bytes() if path.exists() else None
    path.write_bytes(data)
    try:
        yield
    finally:
        if before is None:
            path.unlink()
        else:
            path.write_bytes(before)


class Bench:
    def __init__(self, at: Path, out: Path, lean: Path) -> None:
        self.at, self.out, self.lean = at, out, lean

    def place(self, item: str) -> Path:
        return self.out / record.name_of(item)

    def said(self, item: str) -> str:
        """`verified`, or why not. The second look at the root needs a new directory."""
        shutil.rmtree(self.place(item) / "again", ignore_errors=True)
        word, why = record.verified(self.at, self.lean, self.place(item), item)
        return word if word == "verified" else why

    def refuses(self, what: str, why: str, item: str = LEASE) -> None:
        said = self.said(item)
        need(why in said, f"{what}: {said}")

    def changed(self, item: str, change: Callable[[dict[str, Any]], Any], what: str, why: str) -> None:
        path = self.place(item) / "own/origin.json"
        now = json.loads(path.read_text())
        change(now)
        with written(path, json.dumps(now).encode()):
            self.refuses(what, why, item)


def fields(b: Bench) -> None:
    """The text of a record, one field at a time."""
    path = b.place(LEASE) / "own/origin.json"
    for name in json.loads(path.read_text()):
        b.changed(LEASE, lambda r, name=name: r.pop(name), f"no {name}", f"missing fields: ['{name}']")
    b.changed(LEASE, lambda r: r.update(credit=True), "a field too many", "unknown fields: ['credit']")
    with written(path, path.read_bytes().replace(b"{", b'{"scope": "projected",', 1)):
        b.refuses("a field that is there twice", "a field is there twice: ['scope']")
    with written(path, path.read_bytes()[:-9]):
        b.refuses("half a record", "the record is no JSON")
    zeros = "0" * 64
    for name, value, why in (
            ("commit", "0" * 40, "another commit"), ("receipts", "lane", "receipts are lane"),
            ("graph_sha256", zeros, "another graph"), ("policy_sha256", zeros, "another policy"),
            ("proof_sha256", zeros, "the files of the proof"), ("model", "careless", "another request"),
            ("entry", "spock/specs/fifo.spock", "another request"), ("outcome", "open", "the outcome is open"),
            ("pinned", "yes", "values were pinned"), ("scope", "projected", "scope is 'projected', and the root says 'full'"),
            ("constraints", ["x"], "constraints is ['x'], and the root says []"),
            ("audit_passed", False, "audit_passed is False, and the root says True"),
            ("audit_passed", "true", "audit_passed has another type"), (FORM, "true", f"{FORM} has another type"),
            (FORM, None, f"{FORM} has another type")):
        b.changed(LEASE, lambda r, name=name, value=value: r.update({name: value}), f"{name} is {value!r}"[:60], why)


def runs(b: Bench) -> None:
    """The run that a record is from, and what that run was asked for."""
    for name, field in (("GITHUB_RUN_ID", "run_id"), ("GITHUB_RUN_ATTEMPT", "run_attempt")):
        with environment(**{name: "7"}):
            b.refuses(f"the record of another {field}", f"another {field}")
    with environment(GITHUB_SHA="0" * 40):
        b.refuses("a run of another commit", "another commit")
    with environment(RECEIPTS="lane"):
        b.refuses("receipts that are switched on", "and lane in this process")
        need("receipts must be off" in refused_job(b, LEASE), "with receipts no tools are made")
    auto = LEASE.replace("record:", "auto:")
    for run in (auto, f"{LEASE} {auto}", f"{LEASE} controls", f"{LEASE} coffee_can::hundred_beans"):
        with environment(RUN=run):
            b.refuses(f"a run that ends with {run.split()[-1][:30]}", "the run has an item that is not record:")
    with environment(RUN=FIFO):
        b.refuses("a request that the run did not have", "the run did not ask for")
    # What a job may be given besides requests: nothing.
    run = b.place(BEANS) / "own/run"
    for given in (auto, str(run), str(run / "proof/request_hundred_beans/cert.json"), str(HINT)):
        need("an item that is not record:" in refused_job(b, given), f"no job takes {Path(given).name}")
    with written(ROOT / "left_by_a_control.txt", b"x"):
        b.refuses("a checkout with one file more", "the checkout is not the commit")


def refused_job(b: Bench, given: str) -> str:
    done = subprocess.run([*PYTHON, HERE / "record.py", b.out / "no-tools", b.out / f"no-out{COUNT}", b.lean, given],
                          capture_output=True, text=True)
    need(done.returncode != 0 and not (b.out / "no-tools").exists(), f"the job stops: {done.stderr.strip()[-120:]}")
    return done.stderr


def proofs(b: Bench) -> None:
    """Another proof in the place of the automatic one. Each is a true proof."""
    proof = b.place(BEANS) / "own/run/proof/request_hundred_beans"
    row = next(r for r in propose.prove["v11"]["table"](SYM / "targets.tsv") if r["model"] == "hundred_beans")
    (b.out / "assisted").mkdir()
    paths = dict(build=b.at / "build", out=b.out / "assisted", lean=b.lean, dump=b.at / "surface_ast_dump",
                 writer=b.at / "native/symhint")
    model = propose.prove["Model"](row, paths)
    made = model.attempt()
    need(made["outcome"] == "safe" and row["hint"] != "-", f"the kernel accepts a proof from {row['hint']}")
    earlier = next((b.place(LEASE) / "own/run/proof").iterdir())
    kept = b.out / "kept"
    for what, other in (("an assisted proof of the same model", model.dir), ("the proof of an earlier request", earlier)):
        proof.rename(kept)
        shutil.copytree(other, proof)
        b.refuses(what, "the files of the proof are not those", BEANS)
        shutil.rmtree(proof)
        kept.rename(proof)
    # One file of the assisted proof. Some modules only name the others, and have the same bytes in both proofs.
    others = [x.name for x in sorted(proof.glob("*.olean"))
              if (model.dir / x.name).is_file() and (model.dir / x.name).read_bytes() != x.read_bytes()]
    need(bool(others), f"the two proofs differ in {len(others)} modules of the same name")
    for name in ("cert.json", others[0]):
        with written(proof / name, (model.dir / name).read_bytes()):
            b.refuses(f"the {name} of an assisted proof", "the files of the proof are not those", BEANS)
    # The record of one request with the files of another, as if two jobs that passed were put together.
    with written(b.place(LEASE) / "own/origin.json", (b.place(BEANS) / "own/origin.json").read_bytes()):
        b.refuses("the record of another request", "another request")


def scopes(b: Bench) -> None:
    """Proofs that hold and say less than the whole model."""
    b.refuses("a claim that leaves something out", "the claim is projected", BEANS)
    b.changed(BEANS, lambda r: r.update(scope="full"), "the same, called full", "scope is 'full', and the root says 'projected'")
    b.refuses("a claim with a constraint", "the claim is constrained", FIFO)
    need(json.loads((b.place(FIFO) / "own/receipt.json").read_text())["scope"] == "full", "the proposer calls that one full")
    b.changed(FIFO, lambda r: r.update(constraints=[]), "the same without its constraint",
              "constraints is [], and the root says ['")


def forms(b: Bench) -> None:
    """What the audit of the form says, and the one record that holds."""
    b.refuses("a list of states that the proposer finds", LISTED, LIGHTS)
    b.changed(LIGHTS, lambda r: r.update({FORM: True}), "the same, called general", f"{FORM} is True, and the root says False")
    honest = b.said(ORDER)
    need(honest == "verified", f"a proof from the source alone that is full and general: {honest}")
    kept = (b.place(ORDER) / "own/origin.json").read_bytes()
    need((b.place(ORDER) / "verified.json").read_bytes() == kept, "what is verified is the record that the request left")
    b.changed(ORDER, lambda r: r.update({FORM: False}), "the same, called a list", f"{FORM} is False, and the root says True")
    need(not (b.place(ORDER) / "verified.json").exists(), "a record that is withheld leaves nothing behind")


def tools(b: Bench) -> None:
    """Tools that this job did not make."""
    for what, path in (("writer", b.at / "native/symhint"), ("library", b.at / "build/lib/SymAudit.olean")):
        with written(path, path.read_bytes() + b"\0"):
            b.refuses(f"another {what}", "the tools have changed")
    trace = b.at.with_name(f"{b.at.name}.trace")
    with written(trace, trace.read_bytes()[:-200]):
        b.refuses("tools with half a trace", "the tools: ")


def peeks(b: Bench) -> None:
    """A native program that does what no request may. The guard of the proposer does not see it, and the proof is good."""
    real, kept = b.at / "native/request", b.at / "native/request.real"
    earlier = next((b.place(LEASE) / "own/run").rglob("cert.json"))
    left = b.lean.parent.parent / "left_by_a_control.txt"  # a place that every request may read
    for at, what, body, path, why in (
            ("hint", "reads a hint", READS, HINT, f"opened {HINT}"),
            ("table", "reads a table of models", READS, SYM / "targets.tsv", f"opened {SYM / 'targets.tsv'}"),
            ("earlier", "reads the certificate of an earlier request", READS, earlier, f"opened {earlier}"),
            ("link", "links a hint from the checkout", LINKS, HINT.relative_to(ROOT), "link of a path that is not known"),
            ("write", "leaves a file for a later request", WRITES, left, f"wrote {left}")):
        other = Bench(b.at, b.out / f"peek_{at}", b.lean)
        real.rename(kept)
        try:
            (b.out / "peek.c").write_text(OTHER.replace("%s\n", f"{body}\n"))
            told = [f'-D{name}="{value}"' for name, value in (("FILE_", path), ("ROOT_", ROOT), ("REAL", kept))]
            subprocess.run(["cc", "-o", real, *told, b.out / "peek.c"], check=True)
            record.take(b.at, b.lean, other.place(LIGHTS), LIGHTS)
        finally:
            kept.replace(real)
            left.unlink(missing_ok=True)
        need((other.place(LIGHTS) / "own/origin.json").is_file(), f"a program that {what} does not stop the request")
        other.refuses(f"a native program that {what}", f"trace: {why}", LIGHTS)


def traces(b: Bench) -> None:
    """No trace, or one that does not show everything."""
    trace = b.place(LEASE) / "trace"
    whole = trace.read_bytes()
    lines = whole.splitlines(keepends=True)
    with written(trace, b""):
        b.refuses("an empty trace", "trace: the log does not end with the end of the first process")
    with written(trace, b"".join(lines[:len(lines) // 2])):
        b.refuses("half a trace", "trace: the log ends before")
    with written(trace, whole[:-5]):
        b.refuses("a trace with half a line", "trace: a line of the log cannot be read")
    kept = trace.rename(trace.with_name("kept"))
    b.refuses("no trace", "trace: strace left no log")
    kept.rename(trace)
    path = f"<{b.place(LEASE) / 'own/run/proposal.json'}>".encode()
    with written(trace, b"".join(x for x in lines if path not in x)):
        b.refuses("a trace that does not show the proposal", "trace: the log does not show that")
    other = Bench(b.at, b.out / "untraced", b.lean)
    with tempfile.TemporaryDirectory() as empty, environment(PATH=empty):
        record.take(b.at, b.lean, other.place(LIGHTS), LIGHTS)
    other.refuses("a machine without strace", "strace did not run to its end", LIGHTS)


def main() -> None:
    _build, out, lean, _dump = (Path(x).resolve() for x in sys.argv[1:5])
    out.mkdir(parents=True)
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
    items = [LEASE, BEANS, FIFO, LIGHTS, ORDER]
    at = Path(tempfile.mkdtemp(prefix="origin-")).resolve() / "tools"
    with environment(RECEIPTS="off", RUN=" ".join(items), GITHUB_SHA=head, GITHUB_RUN_ID=os.environ.get("GITHUB_RUN_ID", "1"),
                     GITHUB_RUN_ATTEMPT=os.environ.get("GITHUB_RUN_ATTEMPT", "1")):
        record.make_tools(at, lean)
        b = Bench(at, out, lean)
        for item in items:
            record.take(at, lean, b.place(item), item)
        first = {item: b.said(item) for item in items}
        for item, said in first.items():
            print(f"{said}\t{item}", flush=True)
        need(first[LEASE] in ("verified", LISTED),
             f"nothing but the form can withhold the first request: {first[LEASE]}")
        for control in (fields, runs, proofs, scopes, tools, traces, peeks, forms):
            control(b)
        need({item: b.said(item) for item in items} == first,
             "everything was taken back, and the records say what they said before")
    print(f"{COUNT} controls passed")


if __name__ == "__main__":
    main()
