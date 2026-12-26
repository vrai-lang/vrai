"""Run this lane's proofs as jobs of a hosted workflow (.github/workflows/f0-proofs.yml).

A target is proved whole by prove.py. A heavy one is cut into stages that run on different machines:
`prepare` writes the certificate and compiles Data, each `pieces` job checks its share of the piece
theorems, and `assemble` compiles what joins them and audits the root. The stages run prove.py itself
and only choose which modules to compile. Nothing here is trusted beyond that: a piece that no job
checked fails the assembly, and so does one whose text or .olean is not what its job recorded. A group
that reached the memory limit is assembled from its pieces, each checked alone by the same job. Lean
does not check an imported .olean again, so a split proof trusts the files that pass between the jobs
of one run.
"""
import csv
import hashlib
import json
import math
import os
import re
import resource
import runpy
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
prove = runpy.run_path(str(HERE / "prove.py"))
Model, OverMemory, named, table = prove["Model"], prove["OverMemory"], prove["named"], prove["v11"]["table"]

# The control suites: the script of each recipe of the justfile, and whether it takes the writer.
SUITES = {"toy": False, "controls": False, "weak": True, "diagnose": True, "edges": True, "general": True,
          "constraints": True, "refines": True, "mutants": True, "progress": True, "progress_controls": True,
          "progress_check": True, "progress_check_controls": True, "progress_auto": True,
          "progress_auto_controls": True, "progress_proposed": True,
          "past": False, "past_controls": False, "branch": False, "branch_controls": False,
          "prob": False, "prob_controls": False,
          "confined": False, "confined_controls": False, "number": False, "limits": False, "family": False,
          "auto": True, "origin": False,
          "generic": False, "assume": False, "handle": False, "imports": False, "library": False, "compose": False}
# The suites that also run for some models, as suite:file::model.
MODELS = ("mutants", "general")
# The scripts that do not have the name of their suite: the proofs under fairness, those about the past and deadlines, those of
# branching time, those about chances, those within constraints, the controls of each, the proofs for every size of a type, the
# old limits of the reader put back in turn, the two measurements of the automatic ranks, which pass if they ran, the proposer, and the controls of the
# record of where its proofs come from.
SCRIPTS = {"progress": HERE.parent / "v11_progress/run.py",
           "progress_controls": HERE.parent / "v11_progress/controls.py",
           "progress_check": HERE.parent / "v11_progress/check.py",
           "progress_check_controls": HERE.parent / "v11_progress/check_controls.py",
           "progress_auto": HERE.parent / "v11_progress/auto/propose.py",
           "progress_auto_controls": HERE.parent / "v11_progress/auto/controls.py",
           "progress_proposed": HERE.parent / "v11_progress/auto/proposed.py",
           "past": HERE.parent / "v11_past/run.py", "past_controls": HERE.parent / "v11_past/controls.py",
           "branch": HERE.parent / "v11_branch/run.py", "branch_controls": HERE.parent / "v11_branch/controls.py",
           "prob": HERE.parent / "v11_prob/run.py", "prob_controls": HERE.parent / "v11_prob/controls.py",
           "confined": HERE.parent / "v11_confined/run.py", "confined_controls": HERE.parent / "v11_confined/controls.py",
           "number": HERE.parent / "v11_number/number.py", "limits": HERE.parent / "v11/controls/limits/mutate.py",
           "family": HERE.parent / "v11_family/run.py",
           "auto": HERE / "auto/suite.py", "origin": HERE / "origin/controls.py"}
# Measurements that run only if a person asks for them by name, so `suites` leaves them out.
MEASURES = {"cost": HERE / "cost/bench.py"}
# The controls of the reader that compare Lean with the Rust engine (frontend/v11/controls): the directory whose `just build`
# makes the modules of each, and the engines that it takes, as f0-build names them.
CONTROLS = HERE.parent / "v11/controls"
COMPARED = {"generic": ("generic", ("upstream",)), "assume": ("assume", ("upstream",)),
            "handle": ("handle", ("upstream",)), "imports": ("imports", ("upstream", "narrow")),
            "library": ("generic", ("upstream",)), "compose": ("compose", ("upstream",))}
SCRIPTS.update({name: CONTROLS / name / "run.py" for name in COMPARED})
SUITES.update(dict.fromkeys(MEASURES, True))
SCRIPTS.update(MEASURES)
ROOT = HERE.parents[4]
REQUEST = re.compile(r"[\w./-]+\.spock::\w+")  # what `auto:` takes: a source from the root of the repository, and a model
# The modules of a proof that join the pieces. Every other module is a piece.
JOINS = ("Data", "Loaded", "Begun", "Proof", "ProofAudit")
SPLIT_AT = 400  # CPU seconds of kernel work in the ledger for each job of a heavy target
# Requests of one job of `record:`, which makes its tools once and takes them one after the other. At 45 minutes for each, which
# is the most that origin/record.py gives, they end before the job does.
RECORDS = 4
OPEN_SHARDS = 4  # for a target of open.tsv, which has no figure in the ledger
# What a hosted result must share with the ledger, and what is only shown when it differs.
CLAIMED = ("outcome", "scope", "exclusions", "constraints", "states", "audit_roots")
SHAPE = ("cells", "facts", "predicates", "parts", "cert_kb", "detail")
LIMIT_MB = prove["MEMORY"]  # Lean stops a process here, so one that got this far had no room left


def ident(name: str) -> str:
    """A target in an artifact name, which cannot hold a colon. It is also the directory of prove.py."""
    return name.replace("::", "_")


def ledger() -> dict[str, dict[str, str]]:
    return {named(r): r for r in table(HERE / "results.tsv")}


def plan(run: str) -> dict[str, list[Any]]:
    """The jobs for the items of RUN: `all`, `suites`, file::model, a suite, mutants:file::model and the like, or
    auto:PATH.spock::model, which has the automatic proposer take a request of any source. Or only items
    record:PATH.spock::model, which do the same from a clean build and record where the proof comes from."""
    listed = [named(r) for r in table(HERE / "targets.tsv")]
    unproved = [named(r) for r in table(HERE / "open.tsv")]
    targets: list[str] = []
    suites: list[str] = []
    chosen: dict[str, list[str]] = {suite: [] for suite in MODELS}
    requests: list[str] = []
    recorded: list[str] = []
    for item in run.replace(",", " ").split():
        if item == "all":
            targets += listed
        elif item == "suites":
            suites += (s for s in SUITES if s not in MEASURES)
        elif item in listed or item in unproved:
            targets.append(item)
        elif item in SUITES:
            suites.append(item)
        elif item.partition(":")[0] in MODELS and item.partition(":")[2] in listed:
            chosen[item.partition(":")[0]].append(item.partition(":")[2])
        elif item.startswith("auto:") and asked(item.removeprefix("auto:")):
            requests.append(item.removeprefix("auto:"))
        elif item.startswith("record:") and asked(item.removeprefix("record:")):
            recorded.append(item)
        else:
            raise SystemExit(f"unknown item {item!r}: use all, suites, a suite ({', '.join(SUITES)}), "
                             "mutants:file::model, general:file::model, auto:PATH.spock::model, record:PATH.spock::model, or a "
                             "file::model of targets.tsv or open.tsv")
    others = bool(targets or suites or requests or any(chosen.values()))
    if recorded and others:
        raise SystemExit("a run of record: takes nothing else")
    if not (recorded or others):
        raise SystemExit("nothing to run")
    proofs, split, pieces = [], [], []
    known = ledger()
    for name in dict.fromkeys(targets):
        if name in known:
            shards = math.ceil(float(known[name]["kernel_s"]) / SPLIT_AT)
        else:
            shards = OPEN_SHARDS if name in unproved else 1
        if shards <= 1:
            proofs.append(dict(kind="target", name=name, id=ident(name), models=""))
            continue
        split.append(dict(name=name, id=ident(name), shards=shards))
        pieces += (dict(name=name, id=ident(name), shard=i, shards=shards) for i in range(shards))
    # `mutants` alone is every mutant, so it takes the place of the ones asked for by model.
    for suite in dict.fromkeys(suites):
        proofs.append(dict(kind="suite", name=suite, id=suite, models=""))
    if chosen["mutants"] and "mutants" not in suites:
        proofs.append(dict(kind="suite", name="mutants", id="mutants", models=" ".join(dict.fromkeys(chosen["mutants"]))))
    # `general` alone runs the controls, and with a model it says what the audit finds. So neither holds the other.
    for name in dict.fromkeys(chosen["general"]):
        proofs.append(dict(kind="suite", name="general", id=f"general_{ident(name)}", models=name))
    for request in dict.fromkeys(requests):
        proofs.append(dict(kind="suite", name="auto", id=f"auto-{ident(request).replace('/', '_')}", models=request))
    recorded = list(dict.fromkeys(recorded))
    records = [dict(id=f"record-{i // RECORDS}", requests=" ".join(recorded[i:i + RECORDS]))
               for i in range(0, len(recorded), RECORDS)]
    # The suites that need the engines, which only their jobs download.
    compared = [j["name"] for j in proofs if j["kind"] == "suite" and j["name"] in COMPARED]
    return dict(proofs=proofs, split=split, pieces=pieces, records=records, compared=compared)


def asked(request: str) -> bool:
    """A source of this repository and the name of a model. Whether it has that model is for the proposer to say."""
    file = Path(request.partition("::")[0])
    if not REQUEST.fullmatch(request) or file.is_absolute() or ".." in file.parts:
        return False
    path = (ROOT / file).resolve()
    return path.is_relative_to(ROOT) and path.is_file()


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stages(directory: Path) -> dict[str, tuple[float, float]]:
    """CPU seconds and peak MB of each process that ran in this directory."""
    path = directory / "stages.tsv"
    lines = path.read_text().splitlines() if path.exists() else []
    return {name: (float(seconds), float(peak)) for name, seconds, peak in (x.split("\t") for x in lines)}


def row_of(name: str) -> dict[str, str]:
    rows = table(HERE / "targets.tsv") + table(HERE / "open.tsv")
    return next(r for r in rows if named(r) == name)


def write_results(out: Path, record: dict[str, object]) -> None:
    with (out / "results.tsv").open("w") as f:
        writer = csv.DictWriter(f, prove["FIELDS"], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerow(record)


def write_wall(out: Path, stage: str, started: float) -> None:
    (out / "wall.tsv").write_text(f"{stage}\t{time.monotonic() - started:.0f}\n")


class Prepared(BaseException):
    """Data is compiled. It is not an Exception, so that `attempt` lets it through."""


class Prepare(Model):
    def module(self, name: str, text: str) -> str:
        said = super().module(name, text)
        if name == "Data":
            raise Prepared
        return said


class Resumed(Model):
    """A model whose certificate and Data another job made."""

    def __init__(self, row: dict[str, str], paths: dict[str, Path], prepared: Path) -> None:
        super().__init__(row, paths)
        self.state = json.loads((prepared / "state.json").read_text())
        shutil.copytree(prepared / ident(named(row)), self.dir, dirs_exist_ok=True)
        self.ran = stages(self.dir)

    def count(self, seconds: float, peak: float) -> None:
        with self.lock:
            self.cpu, self.peak = self.cpu + seconds, max(self.peak, peak)

    def hint(self) -> None:
        if "hint" in self.ran:
            self.count(*self.ran["hint"])
        self.record.update(self.state["sizes"])
        if "failed" in self.state:
            raise RuntimeError(self.state["failed"])

    def reuse(self, name: str, text: str) -> str:
        if (self.dir / f"{name}.lean").read_text() != text:
            raise RuntimeError(f"{name}: the prepared text is not the one that this job writes")
        self.count(*self.ran[name])
        return (self.dir / f"{name}.log").read_text()


def deal(loads: list[float], weights: dict[str, int]) -> list[set[str]]:
    """Give each module to the share with the least weight so far, the heaviest first. Adds to LOADS.
    Every job deals the same certificate, so they agree without a word."""
    shares: list[set[str]] = [set() for _ in loads]
    for name, weight in sorted(weights.items(), key=lambda x: -x[1]):
        least = loads.index(min(loads))
        shares[least].add(name)
        loads[least] += weight
    return shares


class Pieces(Resumed):
    """One share of the pieces. It joins nothing, so its record says nothing about the model."""

    def __init__(self, row: dict[str, str], paths: dict[str, Path], prepared: Path, shard: int, shards: int) -> None:
        super().__init__(row, paths, prepared)
        self.shard, self.loads = shard, [0.0] * shards
        self.mine: set[str] = set()
        self.done: list[str] = []
        self.over: list[str] = []  # the modules that reached the memory limit

    def planned(self, weights: dict[str, int]) -> None:
        self.mine |= deal(self.loads, weights)[self.shard]

    def group(self, name: str, texts: list[str]) -> list[str]:
        return super().group(name, texts) if name in self.mine else [name]

    def module(self, name: str, text: str) -> str:
        if name == "Data":
            return self.reuse(name, text)
        if name in JOINS:
            return ""
        try:
            said = super().module(name, text)
        except OverMemory:
            with self.lock:
                self.over.append(name)
            raise
        with self.lock:
            self.done.append(name)
        return said


class Assemble(Resumed):
    """The joins and the audit, over the pieces that the other jobs checked."""

    def __init__(self, row: dict[str, str], paths: dict[str, Path], prepared: Path, shares: list[Path]) -> None:
        super().__init__(row, paths, prepared)
        self.shipped: dict[str, tuple[Path, dict[str, Any]]] = {}
        self.over: dict[str, dict[str, float]] = {}
        self.failures: list[str] = []
        for share in shares:
            found = json.loads((share / "share.json").read_text())
            if found["data"] != digest(self.dir / "Data.olean") or found["cert"] != digest(self.dir / "cert.json"):
                raise SystemExit(f"{share.name}: made from another certificate or Data")
            self.failures += [found["failed"]] if found["failed"] else []
            self.shipped.update({name: (share, piece) for name, piece in found["pieces"].items()})
            self.over.update(found["over"])

    def module(self, name: str, text: str) -> str:
        if name == "Data":
            return self.reuse(name, text)
        if name in JOINS:
            return super().module(name, text)
        if name in self.over:
            # `group` then asks for each piece of it, and those must be shipped like any other.
            self.tally(name, **self.over[name], kept=False)
            raise OverMemory(f"{name}: reached the memory limit in its job")
        if name not in self.shipped:
            raise RuntimeError(self.failures[0] if self.failures else f"{name}: no job checked this piece")
        share, piece = self.shipped[name]
        if (share / f"{name}.lean").read_text() != text or digest(share / f"{name}.olean") != piece["olean"]:
            raise RuntimeError(f"{name}: the piece is not the one that its job recorded")
        for suffix in ("lean", "olean", "log"):
            shutil.copy(share / f"{name}.{suffix}", self.dir)
        self.tally(name, piece["seconds"], piece["peak"])
        return ""


def prepare(paths: dict[str, Path], name: str) -> None:
    started, out = time.monotonic(), paths["out"]
    out.mkdir(parents=True)
    model = Prepare(row_of(name), paths)
    state: dict[str, Any] = {}
    try:
        record = model.attempt()  # it returns only if something failed
        state["failed"] = record["detail"]
    except Prepared:
        pass
    state["sizes"] = {k: model.record[k] for k in ("cells", "facts", "predicates", "hint_s", "cert_kb")
                      if k in model.record}
    (out / "state.json").write_text(json.dumps(state))
    write_wall(out, "prepare", started)
    if "failed" in state:
        # The assembly reports this. Without a certificate there is nothing for the piece jobs to do.
        print(state["failed"])


def pieces(paths: dict[str, Path], name: str, prepared: Path, shard: int, shards: int) -> None:
    started, out = time.monotonic(), paths["out"]
    out.mkdir(parents=True)
    (out / "work").mkdir()
    model = Pieces(row_of(name), {**paths, "out": out / "work"}, prepared, shard, shards)
    failed = None
    try:
        model.prove()
    except (RuntimeError, ValueError, subprocess.SubprocessError) as e:
        failed = " ".join(str(e).split())[-400:]
    ran = stages(model.dir)
    for piece in model.done:
        for suffix in ("lean", "olean", "log"):
            shutil.copy(model.dir / f"{piece}.{suffix}", out)
    share = dict(
        data=digest(model.dir / "Data.olean") if (model.dir / "Data.olean").exists() else None,
        cert=digest(model.dir / "cert.json") if (model.dir / "cert.json").exists() else None,
        failed=failed,
        over={p: dict(seconds=ran[p][0], peak=ran[p][1]) for p in model.over},
        pieces={p: dict(seconds=ran[p][0], peak=ran[p][1], olean=digest(out / f"{p}.olean")) for p in model.done})
    (out / "share.json").write_text(json.dumps(share))
    shutil.rmtree(out / "work")
    write_wall(out, f"pieces {shard}", started)
    print(f"{len(model.done)} pieces of {name}, share {shard} of {shards}")
    if failed:
        raise SystemExit(failed)


def assemble(paths: dict[str, Path], name: str, prepared: Path, shares: list[Path]) -> None:
    started, out = time.monotonic(), paths["out"]
    out.mkdir(parents=True)
    if "failed" in json.loads((prepared / "state.json").read_text()):
        shares = []
    model = Assemble(row_of(name), paths, prepared, shares)
    record = model.attempt()
    write_results(out, record)
    write_wall(out, "assemble", started)
    print(*(f"{k}={v}" for k, v in record.items()), flush=True)
    raise SystemExit(record["outcome"] != "safe")


def script(name: str) -> Path:
    return SCRIPTS.get(name, HERE / f"{name}.py")


def engines(name: str) -> list[Path]:
    """The Rust engines of a suite that compares with them. Without one it would pass and compare nothing, so that is refused."""
    if name not in COMPARED:
        return []
    found = [Path(os.environ.get("ENGINES") or "/nonexistent").resolve() / f"spock-{e}" for e in COMPARED[name][1]]
    for path in found:
        if not path.is_file():
            raise SystemExit(f"{name}: no engine {path.name} in ENGINES, so nothing would be compared")
    return found


def suite(paths: dict[str, Path], name: str, models: list[str]) -> None:
    """One control suite, with what it cost."""
    started, out = time.monotonic(), paths["out"]
    takes = [paths[k] for k in ("build", "out", "lean", "dump", "writer") if k != "writer" or SUITES[name]] + engines(name)
    out.mkdir(parents=True)
    takes[1] = out / "work"
    if name in COMPARED:
        # The library of the run lacks some modules of these suites. This compiles only those, into this job's copy.
        subprocess.run(["just", "--justfile", CONTROLS / COMPARED[name][0] / "justfile", "build", paths["build"], paths["lean"]],
                       check=True)
    with (out / f"{name}.log").open("wb") as log:
        run = subprocess.Popen([sys.executable, "-B", script(name), *takes, *models], cwd=HERE,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        for line in run.stdout:
            log.write(line)
            sys.stdout.buffer.write(line)
            sys.stdout.flush()
        code = run.wait()
    used = resource.getrusage(resource.RUSAGE_CHILDREN)
    peak = used.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10)
    (out / "suite.tsv").write_text(
        "suite\tmodels\texit\twall_s\tcpu_s\tpeak_mb\n"
        f"{name}\t{' '.join(models) or '-'}\t{code}\t{time.monotonic() - started:.0f}\t"
        f"{used.ru_utime + used.ru_stime:.1f}\t{peak:.0f}\n")
    raise SystemExit(code)


def one(path: Path) -> dict[str, str] | None:
    rows = table(path) if path.exists() else []
    return rows[0] if rows else None


def walls(directory: Path) -> list[tuple[str, float]]:
    path = directory / "wall.tsv"
    return [(a, float(b)) for a, b in (x.split("\t") for x in path.read_text().splitlines())] if path.exists() else []


def summary(run: str, found: Path, out: Path) -> int:
    """Join the artifacts of the run under FOUND, one directory each, and hold them to the ledger."""
    jobs, known, rows, bad = plan(run), ledger(), [], []
    targets = [j for j in jobs["proofs"] if j["kind"] == "target"] + jobs["split"]
    lines = []
    if targets:
        lines += ["| target | hosted | ledger | CPU s | ledger CPU s | ratio | peak MB | ledger MB | step wall s | differs |",
                  "|---|---|---|---|---|---|---|---|---|---|"]
    for job in targets:
        name, result = job["name"], found / f"f0-result-{job['id']}"
        record, was = one(result / "results.tsv"), known.get(name)
        if record is None:
            bad.append(f"{name}: no result")
            lines.append(f"| {name} | no result | {was['outcome'] if was else '-'} |" + " |" * 7)
            continue
        rows.append(record)
        # Of a split target, the prepare step, the slowest share and the assembly run one after the other.
        wall = sum(s for _, s in walls(result))
        if "shards" in job:
            wall += sum(s for _, s in walls(found / f"f0-prepared-{job['id']}"))
            wall += max((s for i in range(job["shards"])
                         for _, s in walls(found / f"f0-pieces-{job['id']}-{i}")), default=0)
        claimed = [k for k in CLAIMED if was and record[k] != was[k]]
        # Of a safe outcome, `detail` says what the proof covers: step properties and requests of `refines`.
        if was and record["outcome"] == "safe" and record["detail"] != was["detail"]:
            claimed.append("detail")
        differs = [f"{k} {was[k]} → {record[k]}" for k in (*CLAIMED, *SHAPE) if was and record[k] != was[k]]
        if record["outcome"] != "safe" or claimed:
            bad.append(f"{name}: {record['outcome']}, {', '.join(claimed) or record['detail']}")
        elif record["audit_roots"] != "1":
            # With or without a row in the ledger: a proof that no audit passed is not one.
            bad.append(f"{name}: safe with {record['audit_roots']} audit roots")
        if float(record["peak_mb"]) >= LIMIT_MB:
            bad.append(f"{name}: a process used {record['peak_mb']} MB")
        cpu = float(record["cpu_s"])
        ratio = f"{cpu / float(was['cpu_s']):.2f}" if was else "-"
        lines.append("| " + " | ".join([
            name + (f" ({job['shards']} shares)" if "shards" in job else ""), record["outcome"],
            was["outcome"] if was else "-", record["cpu_s"], was["cpu_s"] if was else "-", ratio, record["peak_mb"],
            was["peak_mb"] if was else "-", f"{wall:.0f}", "; ".join(differs).replace("|", "/") or "-"]) + " |")
    for job in (j for j in jobs["proofs"] if j["kind"] == "suite"):
        record = one(found / f"f0-result-{job['id']}" / "suite.tsv")
        if record is None or record["exit"] != "0":
            bad.append(f"suite {job['name']}: {'no result' if record is None else 'exit ' + record['exit']}")
        if record:
            lines.append(f"\nSuite `{' '.join([job['name'], *job['models'].split()])}`: exit {record['exit']}, wall {record['wall_s']} s, "
                         f"CPU {record['cpu_s']} s, peak {record['peak_mb']} MB.")
    for job in jobs["records"]:
        # A request that is withheld is a result. One without a line is none.
        path = found / f"f0-result-{job['id']}/out/records.tsv"
        said = {r["request"]: r for r in table(path)} if path.exists() else {}
        for item in job["requests"].split():
            if item not in said:
                bad.append(f"{item}: no result")
            else:
                lines.append(f"- {said[item]['verdict']} `{item}` {said[item]['why']}")
    out.mkdir(parents=True)
    with (out / "results.tsv").open("w") as f:
        writer = csv.DictWriter(f, prove["FIELDS"], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    verdict = "".join(f"\n- {x}" for x in bad) if bad else "\nEverything asked for has its result." if jobs["records"] else \
        "\nEverything asked for is as the ledger says."
    (out / "summary.md").write_text("\n".join(lines) + "\n" + verdict + "\n")
    print((out / "summary.md").read_text())
    return int(bool(bad))


def main() -> None:
    command, *args = sys.argv[1:]
    if command == "plan":
        # RUN comes from the workflow's input, so it is read from the environment and not from a shell line.
        for key, jobs in plan(os.environ["RUN"]).items():
            print(f"{key}={json.dumps(jobs)}")
        return
    if command == "summary":
        raise SystemExit(summary(os.environ["RUN"], Path(args[0]), Path(args[1])))
    keys = ("build", "out", "lean", "dump", "writer")
    paths = {k: Path(x).resolve() for k, x in zip(keys, args[:5], strict=True)}
    name, rest = args[5], args[6:]
    if command == "prepare":
        prepare(paths, name)
    elif command == "pieces":
        pieces(paths, name, Path(rest[0]).resolve(), int(rest[1]), int(rest[2]))
    elif command == "assemble":
        assemble(paths, name, Path(rest[0]).resolve(), [Path(x).resolve() for x in rest[1:]])
    elif command == "suite":
        suite(paths, name, rest)
    elif command == "target":
        started = time.monotonic()
        done = subprocess.run([sys.executable, "-B", HERE / "prove.py", *paths.values(), name])
        write_wall(paths["out"], "prove", started)
        raise SystemExit(done.returncode)
    else:
        raise SystemExit(f"unknown command {command}")


if __name__ == "__main__":
    main()
