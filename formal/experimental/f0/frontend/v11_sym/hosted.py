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
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
prove = runpy.run_path(str(HERE / "prove.py"))
Model, OverMemory, named, table = prove["Model"], prove["OverMemory"], prove["named"], prove["v11"]["table"]

SUITE_DIR = HERE / "suites"
CONTROLS = HERE.parent / "v11/controls"
ROOT = HERE.parents[4]
REQUEST = re.compile(r"[\w./-]+\.spock::\w+")  # a source from the root of the repository, and a model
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


@dataclass(frozen=True)
class Suite:
    script: Path
    writer: bool
    schedule: str
    models: str = ""
    strace: bool = False
    build: str = ""
    engines: tuple[str, ...] = ()


def unique_fields(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise ValueError("duplicate field")
    return fields


def read_suite(path: Path) -> Suite:
    if path.is_symlink() or not path.is_file():
        raise ValueError("expected a regular file")
    data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_fields)
    if not isinstance(data, dict) or not {"script", "writer", "schedule"} <= data.keys():
        raise ValueError("expected script, writer and schedule")
    script = data.pop("script")
    if not isinstance(script, str) or not re.fullmatch(r"(?:[a-zA-Z0-9_]+/)*[a-zA-Z0-9_]+[.]py", script):
        raise ValueError("expected a Python script relative to frontend/")
    file = HERE.parent / script
    if not file.resolve().is_relative_to(HERE.parent) or not file.is_file():
        raise ValueError(f"missing or invalid script {script}")
    if "engines" in data or "build" in data:
        build = data.get("build")
        if (not isinstance(build, str) or not re.fullmatch(r"[a-z0-9_]+", build)
                or not (CONTROLS / build / "justfile").is_file()):
            raise ValueError("expected a build directory under v11/controls")
        if data.get("engines") not in (["upstream"], ["upstream", "narrow"]):
            raise ValueError("expected upstream and optionally narrow")
        data["engines"] = tuple(data["engines"])
    suite = Suite(script=file, **data)
    if not isinstance(suite.writer, bool) or not isinstance(suite.strace, bool):
        raise ValueError("writer and strace must be booleans")
    if suite.schedule not in ("suites", "manual") or suite.models not in ("", "batch", "separate", "source"):
        raise ValueError("invalid schedule or model selection")
    return suite


def feedback_suites() -> dict[str, Suite]:
    """Use every entry, in filename order. A bad registration must fail even a partial feedback plan."""
    suites = {}
    path = SUITE_DIR
    try:
        for path in sorted(SUITE_DIR.iterdir()):
            match = re.fullmatch(r"[0-9]{3}-([a-z][a-z0-9_]*)[.]json", path.name)
            if not match:
                raise ValueError("expected NNN-name.json")
            name = match[1]
            if name.startswith("record") or name in ("all", "suites", "baseline", "cli"):
                raise ValueError("reserved suite name")
            if name in suites:
                raise ValueError("duplicate suite name")
            suites[name] = read_suite(path)
    except (OSError, TypeError, ValueError) as error:
        raise SystemExit(f"{path}: {error}") from error
    if not any(s.schedule == "suites" for s in suites.values()):
        raise SystemExit(f"{SUITE_DIR}: no scheduled suites")
    return suites


def plan(run: str) -> dict[str, list[Any]]:
    """Plan feedback jobs or an isolated run of record:PATH.spock::model requests."""
    items = run.replace(",", " ").split()
    if not items:
        raise SystemExit("nothing to run")
    # The summary calls this same planner. Neither path may consult feedback registrations for a record.
    if any(item == "record" or item.startswith("record:") for item in items):
        if not all(item.startswith("record:") for item in items):
            raise SystemExit("a run of record: takes nothing else")
        recorded = list(dict.fromkeys(items))
        for item in recorded:
            if not asked(item.removeprefix("record:")):
                raise SystemExit(f"invalid request {item!r}")
        records = [dict(id=f"record-{i // RECORDS}", requests=" ".join(recorded[i:i + RECORDS]))
                   for i in range(0, len(recorded), RECORDS)]
        return dict(proofs=[], split=[], pieces=[], records=records, compared=[])

    available = feedback_suites()
    listed = [named(r) for r in table(HERE / "targets.tsv")]
    unproved = [named(r) for r in table(HERE / "open.tsv")]
    targets: list[str] = []
    suites: list[str] = []
    chosen: dict[str, list[str]] = {name: [] for name in available}
    for item in items:
        name, _, model = item.partition(":")
        if item == "all":
            targets += listed
        elif item == "suites":
            suites += (name for name, spec in available.items() if spec.schedule == "suites")
        elif item in listed or item in unproved:
            targets.append(item)
        elif item in available:
            suites.append(item)
        elif name in available and available[name].models in ("batch", "separate") and model in listed:
            chosen[name].append(model)
        elif name in available and available[name].models == "source" and asked(model):
            chosen[name].append(model)
        else:
            raise SystemExit(f"unknown item {item!r}: use all, suites, a suite ({', '.join(available)}), "
                             "a suite with a model, record:PATH.spock::model, or a file::model of targets.tsv or open.tsv")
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
    for name in dict.fromkeys(suites):
        proofs.append(dict(kind="suite", name=name, id=name, models=""))
    # A whole batch includes its selected models. Separate jobs and source requests are additional work.
    for mode in ("batch", "separate", "source"):
        for name, models in chosen.items():
            if not models or available[name].models != mode:
                continue
            if mode == "batch":
                if name not in suites:
                    proofs.append(dict(kind="suite", name=name, id=name, models=" ".join(dict.fromkeys(models))))
                continue
            for model in dict.fromkeys(models):
                key = f"{name}-{ident(model).replace('/', '_')}" if mode == "source" else f"{name}_{ident(model)}"
                proofs.append(dict(kind="suite", name=name, id=key, models=model))
    # All of these jobs publish f0-result-<id> with overwrite enabled.
    ids = set()
    for job in proofs + split:
        if job["id"] in ids:
            raise SystemExit(f"duplicate artifact f0-result-{job['id']}")
        ids.add(job["id"])
    compared = [j["name"] for j in proofs if j["kind"] == "suite" and available[j["name"]].engines]
    return dict(proofs=proofs, split=split, pieces=pieces, records=[], compared=compared)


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


def engines(name: str, spec: Suite) -> list[Path]:
    """The Rust engines of a suite that compares with them. Without one it would pass and compare nothing, so that is refused."""
    found = [Path(os.environ.get("ENGINES") or "/nonexistent").resolve() / f"spock-{e}" for e in spec.engines]
    for path in found:
        if not path.is_file():
            raise SystemExit(f"{name}: no engine {path.name} in ENGINES, so nothing would be compared")
    return found


def suite(paths: dict[str, Path], name: str, models: list[str]) -> None:
    """One control suite, with what it cost."""
    spec = feedback_suites()[name]
    if spec.strace:
        subprocess.run(["just", "--justfile", HERE / "origin/justfile", "strace"], check=True)
    started, out = time.monotonic(), paths["out"]
    takes = [paths["build"], out / "work", paths["lean"], paths["dump"]]
    if spec.writer:
        takes.append(paths["writer"])
    takes.extend(engines(name, spec))
    out.mkdir(parents=True)
    if spec.build:
        # The library of the run lacks some modules of these suites. This compiles only those, into this job's copy.
        subprocess.run(["just", "--justfile", CONTROLS / spec.build / "justfile", "build", paths["build"], paths["lean"]],
                       check=True)
    with (out / f"{name}.log").open("wb") as log:
        run = subprocess.Popen([sys.executable, "-B", spec.script, *takes, *models], cwd=HERE,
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
