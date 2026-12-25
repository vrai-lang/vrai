#!/usr/bin/env python3
"""Content-addressed shared .olean cache, guarded Lean builder, SHA256SUMS sealer,
and B0V1Inventory audit runner for formal/experimental/f0/.

Any worktree building the shared F0 Lean layers reuses prebuilt .olean artifacts
keyed by (toolchain digest, flags, module, source_sha256, input files, transitive
dep keys) and fails closed on any digest, manifest, or symlink mismatch.

Lean does not check the proofs in an .olean that it imports, so whoever writes an
entry can fake a result. `Trust` says which entries a run may read.
"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

F0_DIR = Path(__file__).resolve().parent
FORMAL_DIR = F0_DIR.parents[1]
SURFACE_DIR = FORMAL_DIR / "Surface"
DEFAULT_CACHE_DIR = Path(
    os.environ.get("VRAI_F0_OLEAN_CACHE", str(Path.home() / ".cache/vrai-f0-olean"))
)
CACHE_SCHEMA = 2  # 2: the whole toolchain and the input files are in the key
ALLOWED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
MOD_PATH_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*(?:/[A-Za-z_][A-Za-z0-9_]*)*$")
KEY_RE = re.compile(r"[0-9a-f]{64}")
WORD_RE = re.compile(r"[^\s\-/]+")
# Linked or searched, but never loaded by `lean` when it checks a file.
TOOLCHAIN_SKIP = {".a", ".ilean"}
# The run whose entries count for a merge. `gh` checks these against the signed provenance.
MERGE_REPO = "vrai-lang/vrai"
MERGE_WORKFLOW = f"{MERGE_REPO}/.github/workflows/f0-proof-receipts.yml"
MERGE_REF = "refs/heads/main"


class CacheError(RuntimeError):
    """Fail-closed error for cache corruption, symlink injection, or build failure."""


@dataclass(frozen=True)
class Trust:
    """Which cache entries a run may read, and whether it writes any.

    lane:  read and write anything that is intact. Feedback only, never evidence for a merge.
    merge: read only entries that a run on main vouches for. Write nothing.
    fresh: read nothing, write everything. The nightly run on main.
    off:   neither.
    """

    mode: str
    vouched: Mapping[str, str] = field(default_factory=dict)  # key to .olean SHA-256, for `merge`

    def __post_init__(self) -> None:
        if self.mode not in ("lane", "merge", "fresh", "off"):
            raise CacheError(f"unknown trust {self.mode!r}: use lane, merge, fresh or off")

    @property
    def reads(self) -> bool:
        return self.mode in ("lane", "merge")

    @property
    def writes(self) -> bool:
        return self.mode in ("lane", "fresh")

    def admits(self, key: str, olean_sha256: str) -> bool:
        return self.mode == "lane" or (self.mode == "merge" and self.vouched.get(key) == olean_sha256)


LANE = Trust("lane")


# Declarative shared F0 module groups (relative to formal/experimental/f0/).
_GROUPS: dict[str, tuple[tuple[str, str], ...]] = {
    "base": (
        ("../../Surface/Surface", "Syntax Json"),
        ("../scope", "ScopeIdentity"),
        ("../semantics", "SemObservation SemValue SemFrame SemEval SemSystem SemCheck SemQuote"),
        ("../f0029", "B0V1Inventory"),
        (".", "F0Graph F0Input"),
    ),
    "f0-core": (
        (".", "F0Induction F0Fragment F0Obligations F0Discharge"),
    ),
    "frontend": (
        ("frontend/admission", "Frontend Admission Projection Compatibility"),
        ("frontend/modules", "ModuleScope ModuleWalk ModuleResolve"),
        ("frontend/models", "ModelCompose"),
        ("frontend/census/integrated", "Integrated"),
        ("frontend/semantics", "SemEvalMatch SemSystemV2"),
    ),
    "canonical": (
        ("frontend/loading", "LoadingPlan LoadingFrame LoadingBounds LoadingStart"),
        ("frontend/semantics", "ExpandedMatch ExpandedSystem CanonicalEval"),
        ("frontend/canonical", "Canonical CanonicalAgreement CanonicalEngines CanonicalQuote"),
    ),
    "finite": (
        ("frontend/finite", "FiniteCheck ExpandedCheck BoundCheck BoundData BoundIndex Chunks BoundSearch BoundAudit"),
    ),
    "statement": (
        ("frontend/contract-design", "SourceStatement"),
    ),
    "induction": (
        ("frontend/contract-design", "SourceFamily SourceAdapters"),
        ("generic", "TupleIR TupleRead TupleProof TupleDischarge TupleMap "
                    "MapRead MapProof MapDischarge TupleEnum TupleEnumProof "
                    "TupleBatch TupleScatter TupleScatterProof TupleTimer TupleTimerProof TupleSymbolic"),
        ("frontend/census/induction", "CanonicalInduction"),
    ),
    "v11": (
        ("frontend/v11", "V11Value V11Float V11FloatRound V11FloatWider V11FloatCodec V11FloatLiteral V11FloatWire "
                         "V11FloatOps V11FloatOrder V11Core V11Elab V11Link V11Admit V11System V11Replay V11Constrain "
                         "V11ConstrainCert V11Agree V11Quote V11Cert V11Witness V11Search V11Audit V11Refuse "
                         "V11Step V11StepCert V11StepQuote V11Refine V11RefineCert V11RefineQuote V11RefineSearch "
                         "V11Handle V11HandleCommit V11HandleRead V11HandleCert V11HandleQuote V11HandleSearch "
                         "V11AssumeEval V11Assume V11AssumeCert V11AssumeRules V11AssumeQuote V11AssumeSearch "
                         "V11Specialize V11SpecializeRead V11SpecializeCert V11SpecializeQuote V11SpecializeSearch "
                         "V11Temporal V11TemporalCert V11TemporalQuote V11TemporalSearch "
                         "V11Compose V11ComposeCert V11ComposeQuote V11ComposeSearch "
                         "V11FairRefine V11FairRefineCert V11FairRefineQuote V11FairRefineSearch"),
        ("frontend/statement_v11", "SourceStatementV11 StepStatementV11 RefineStatementV11 AssumeStatementV11 "
                                   "LanguageStatementV11 TemporalStatementV11 ComposeStatementV11 "
                                   "FairRefineStatementV11"),
    ),
    "v11-cert": (
        ("frontend/v11_cert", "V11Fast V11FastC V11Slice V11Span V11StepFast V11RefineFast V11Load V11Hint V11FastAudit "
                                "V11AssumeFast V11AssumeHint V11TemporalFast"),
    ),
    "v11-sym": (
        ("frontend/v11_sym", "SymValue SymLinear SymEval SymSound SymTotal SymFrame SymCover SymCert SymStart SymInduct "
                             "SymEdge SymRefine SymRead SymAudit SymHint"),
    ),
    "cli": (
        ("frontend/cli", "Report SymReport Select Release"),
    ),
}

LAYERS: dict[str, tuple[str, ...]] = {
    "base": ("base",),
    "f0-core": ("base", "f0-core"),
    "frontend": ("base", "frontend"),
    "canonical": ("base", "frontend", "canonical"),
    "finite": ("base", "frontend", "canonical", "finite"),
    "induction": ("base", "f0-core", "frontend", "canonical", "finite", "statement", "induction"),
    "v11": ("base", "frontend", "canonical", "statement", "v11"),
    "v11-cert": ("base", "frontend", "canonical", "statement", "v11", "v11-cert"),
    "v11-sym": ("base", "frontend", "canonical", "statement", "v11", "v11-cert", "v11-sym"),
    "cli": ("base", "frontend", "canonical", "statement", "v11", "v11-cert", "v11-sym", "cli"),
}


def resolve_layer(layer: str, extra: list[str] | None = None,
                  extra_dirs: list[str] | None = None,
                  f0_root: Path = F0_DIR) -> dict[str, Path]:
    """Return {module_path: source_path} for a named layer plus optional extra modules."""
    if layer not in LAYERS:
        raise CacheError(f"unknown layer {layer!r}; expected one of {', '.join(LAYERS)}")
    modules: dict[str, Path] = {}
    for group_name in LAYERS[layer]:
        for rel_dir, names in _GROUPS[group_name]:
            prefix = "Surface/" if rel_dir.endswith("/Surface") else ""
            base_dir = (f0_root / rel_dir).resolve()
            for name in names.split():
                mod = prefix + name
                src = base_dir / f"{name}.lean"
                if not src.is_file() or src.is_symlink():
                    raise CacheError(f"missing or symlinked source for {mod}: {src}")
                modules[mod] = src
    for spec in extra or ():
        if "=" not in spec:
            raise CacheError(f"--extra expects MODULE=PATH, got {spec!r}")
        mod, raw_path = spec.split("=", 1)
        if not MOD_PATH_RE.match(mod):
            raise CacheError(f"invalid module path {mod!r}")
        src = Path(raw_path).resolve()
        if not src.is_file() or src.is_symlink():
            raise CacheError(f"missing or symlinked extra source for {mod}: {src}")
        modules[mod] = src
    for raw_dir in extra_dirs or ():
        d = Path(raw_dir).resolve()
        if not d.is_dir() or d.is_symlink():
            raise CacheError(f"invalid --extra-dir: {d}")
        for src in sorted(d.glob("*.lean")):
            if src.is_symlink():
                raise CacheError(f"symlinked extra source: {src}")
            mod = src.stem
            if not MOD_PATH_RE.match(mod):
                raise CacheError(f"invalid module name from file {src}")
            modules[mod] = src
    return modules


def sha256_file(path: Path) -> str:
    """Hash a regular, non-symlink file fail-closed."""
    if path.is_symlink() or not path.is_file():
        raise CacheError(f"expected regular non-symlink file: {path}")
    h = sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def ensure_no_symlinks(root: Path) -> None:
    """Reject symlinks at root or anywhere below it."""
    if root.is_symlink():
        raise CacheError(f"refusing symlink path: {root}")
    if root.is_dir():
        for p in root.rglob("*"):
            if p.is_symlink():
                raise CacheError(f"refusing symlink inside {root}: {p}")


def resolve_lean(lean: str | None = None) -> Path:
    if lean:
        resolved = Path(lean).resolve(strict=True)
    else:
        raw = subprocess.check_output(
            ["elan", "which", "lean"], cwd=SURFACE_DIR, timeout=15, text=True
        ).strip()
        resolved = Path(raw).resolve(strict=True)
    if resolved.is_symlink() or not resolved.is_file():
        raise CacheError(f"invalid lean binary: {resolved}")
    return resolved


def resolve_lane(lane: str | None, no_lane: bool = False) -> Path | None:
    if no_lane:
        return None
    raw = lane if lane is not None else os.environ.get("VRAI_LANE_LEAN")
    if not raw:
        return None
    resolved = Path(raw).resolve(strict=True)
    if resolved.is_symlink() or not resolved.is_file():
        raise CacheError(f"invalid lane guard script: {resolved}")
    return resolved


def header_imports(source_text: str) -> list[str]:
    """Every module that the header of a Lean file imports. A form that is not understood is an error,
    because an import that is missed here is missing from the key."""
    at, found = 0, []

    def word() -> str | None:
        """The next word after space and comments, which nest."""
        nonlocal at
        while at < len(source_text):
            if source_text[at].isspace():
                at += 1
            elif source_text.startswith("--", at):
                end = source_text.find("\n", at)
                at = len(source_text) if end < 0 else end
            elif source_text.startswith("/-", at):
                depth, at = 1, at + 2
                while depth:
                    mark = re.compile(r"/-|-/").search(source_text, at)
                    if mark is None:
                        raise CacheError("unclosed comment in the header")
                    depth, at = depth + (1 if mark[0] == "/-" else -1), mark.end()
            else:
                match = WORD_RE.match(source_text, at)
                if match is None:
                    return None
                at = match.end()
                return match[0]
        return None

    while (this := word()) in ("module", "prelude", "public", "private", "meta", "import"):
        if this != "import":
            continue
        name = word()
        if name == "all":
            name = word()
        if name is None or not IDENT_RE.match(name):
            raise CacheError(f"cannot read the import of {name!r}")
        found.append(name)
    return found


def parse_local_imports(source_text: str, known: set[str]) -> list[str]:
    return sorted({m.replace(".", "/") for m in header_imports(source_text)} & known)


def toolchain_sha256(lean: Path, memo_dir: Path | None = None) -> str:
    """Identify a compiler by everything that it loads.

    `bin/lean` is a small launcher. The kernel is in the shared libraries beside it, and every proof
    imports the toolchain's own .olean files. With MEMO_DIR the digest is remembered for files whose
    size, times and inode are unchanged. Without it every byte is read.
    """
    root = lean.parent.parent
    library = root / "lib/lean"
    if not library.is_dir():
        raise CacheError(f"no toolchain around {lean}")
    files = [lean, *(p for p in (root / "lib").iterdir() if p.is_file() and re.search(r"\.(so|dylib)\b", p.name)),
             *(p for p in library.rglob("*") if p.is_file())]
    files = sorted({p for p in files if p.suffix not in TOOLCHAIN_SKIP})
    names = [str(p.relative_to(root)) for p in files]
    memo: Path | None = None
    if memo_dir is not None:
        stats = [(n, s.st_size, s.st_mtime_ns, s.st_ctime_ns, s.st_ino) for n, s in zip(names, (p.stat() for p in files))]
        seen = sha256(json.dumps([CACHE_SCHEMA, str(root), stats]).encode()).hexdigest()
        memo = memo_dir / "toolchains" / seen
        if memo.is_file() and not memo.is_symlink() and KEY_RE.fullmatch(known := memo.read_text().strip()):
            return known

    def digest(path: Path) -> str:
        with path.open("rb") as fh:
            h = sha256()
            for chunk in iter(lambda: fh.read(1 << 20), b""):
                h.update(chunk)
        return h.hexdigest()

    with ThreadPoolExecutor(8) as pool:
        found = sha256(json.dumps(list(zip(names, pool.map(digest, files)))).encode()).hexdigest()
    if memo is not None:
        memo.parent.mkdir(parents=True, exist_ok=True)
        staged = memo.with_suffix(f".tmp.{os.getpid()}")
        staged.write_text(found + "\n")
        os.replace(staged, memo)
    return found


def lean_environment(lean_path: str) -> dict[str, str]:
    """The environment for Lean, without the variables that could load other code or modules."""
    kept = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "DYLD_", "LD_"))}
    return {**kept, "LEAN_PATH": lean_path}


def module_flags(memory_mb: int, stack_kb: int, warning_as_error: bool) -> list[str]:
    flags = ["-j1", f"-M{memory_mb}", f"-s{stack_kb}"]
    if warning_as_error:
        flags.append("-DwarningAsError=true")
    return flags


def compute_module_key(
    lean_sha256: str,
    flags: list[str],
    mod: str,
    source_sha256: str,
    dep_keys: dict[str, str],
    inputs: dict[str, str] | None = None,
) -> str:
    """The key of a module: all that its .olean depends on. `inputs` are the digests of the files that it
    reads, and `lean_sha256` is that of the whole toolchain."""
    payload = {
        "schema": CACHE_SCHEMA,
        "lean_sha256": lean_sha256,
        "module": mod,
        "flags": list(flags),
        "source_sha256": source_sha256,
        "deps": {k: dep_keys[k] for k in sorted(dep_keys)},
        "inputs": dict(sorted((inputs or {}).items())),
    }
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    return sha256(encoded).hexdigest()


def verify_cache_entry(
    entry_dir: Path,
    *,
    expected_key: str,
    mod: str,
    lean_sha256: str,
    flags: list[str],
    source_sha256: str,
    dep_keys: dict[str, str],
    inputs: dict[str, str] | None = None,
) -> str:
    """Verify a cached .olean entry fail-closed and return its verified olean SHA-256.

    This shows that the entry is intact and has the right key. Who wrote it is for `Trust` to say.
    """
    ensure_no_symlinks(entry_dir)
    actual_files = {p.name for p in entry_dir.iterdir()}
    if actual_files != {"meta.json", "source.lean", "module.olean"}:
        raise CacheError(f"corrupt cache entry file set at {entry_dir}: {sorted(actual_files)}")
    try:
        meta = json.loads((entry_dir / "meta.json").read_text())
    except (OSError, ValueError) as exc:
        raise CacheError(f"unreadable cache metadata at {entry_dir}: {exc}") from exc
    expected_meta = {
        "schema": CACHE_SCHEMA,
        "key": expected_key,
        "module": mod,
        "lean_sha256": lean_sha256,
        "flags": list(flags),
        "source_sha256": source_sha256,
        "deps": {k: dep_keys[k] for k in sorted(dep_keys)},
        "inputs": dict(sorted((inputs or {}).items())),
    }
    for name, expected_val in expected_meta.items():
        if meta.get(name) != expected_val:
            raise CacheError(
                f"cache metadata mismatch for {mod} field {name!r} at {entry_dir}"
            )
    if sha256_file(entry_dir / "source.lean") != source_sha256:
        raise CacheError(f"cache source digest mismatch for {mod} at {entry_dir}")
    olean_sha = sha256_file(entry_dir / "module.olean")
    if olean_sha != meta.get("olean_sha256"):
        raise CacheError(f"cache olean digest mismatch for {mod} at {entry_dir}")
    return olean_sha


def store_cache_entry(
    cache_dir: Path,
    *,
    key: str,
    mod: str,
    lean_sha256: str,
    flags: list[str],
    source_path: Path,
    source_sha256: str,
    olean_path: Path,
    olean_sha256: str,
    dep_keys: dict[str, str],
    inputs: dict[str, str] | None = None,
    cost: dict[str, float] | None = None,
    same: bool = False,
) -> None:
    """Atomically store a verified .olean entry in cache_dir/<key>.

    With `same`, an entry that is already there must hold this very .olean: a fresh run vouches for
    what it built, not for what it found.
    """
    cache_dir.mkdir(parents=True, mode=0o700, exist_ok=True)
    if cache_dir.is_symlink():
        raise CacheError(f"refusing symlink path: {cache_dir}")
    target = cache_dir / key

    def check_existing() -> None:
        found = verify_cache_entry(
            target,
            expected_key=key,
            mod=mod,
            lean_sha256=lean_sha256,
            flags=flags,
            source_sha256=source_sha256,
            dep_keys=dep_keys,
            inputs=inputs,
        )
        if same and found != olean_sha256:
            raise CacheError(f"{mod}: the entry at {target} is not what this run built")

    if target.exists():
        check_existing()
        return
    meta = {
        "schema": CACHE_SCHEMA,
        "key": key,
        "module": mod,
        "lean_sha256": lean_sha256,
        "flags": list(flags),
        "source_sha256": source_sha256,
        "olean_sha256": olean_sha256,
        "deps": {k: dep_keys[k] for k in sorted(dep_keys)},
        "inputs": dict(sorted((inputs or {}).items())),
        "cost": cost or {},  # what it took to check, for reports only
    }
    with tempfile.TemporaryDirectory(dir=cache_dir, prefix=".stage-") as tmp:
        stage = Path(tmp) / "entry"
        stage.mkdir(mode=0o700)
        shutil.copyfile(source_path, stage / "source.lean")
        shutil.copyfile(olean_path, stage / "module.olean")
        (stage / "meta.json").write_text(json.dumps(meta, sort_keys=True, indent=2) + "\n")
        try:
            os.rename(stage, target)
        except OSError:
            # Concurrent builder published the same key; verify fail-closed.
            if not target.exists():
                raise
            check_existing()


def run_lean(
    *,
    lean: Path,
    lane: Path | None,
    lean_path: str,
    cwd: Path,
    flags: list[str],
    extra_args: list[str],
    log_file: Path,
    timeout: int = 600,
) -> None:
    """Invoke Lean directly or through lane_lean.py and fail closed on non-zero exit."""
    if lane is not None:
        cmd = [sys.executable, "-B", str(lane), "--lean-path", lean_path, str(lean), *flags, *extra_args]
    else:
        cmd = [str(lean), *flags, *extra_args]
    env = lean_environment(lean_path)
    with log_file.open("wb") as log:
        proc = subprocess.run(
            cmd, cwd=cwd, env=env, timeout=timeout, stdout=log, stderr=subprocess.STDOUT
        )
    if proc.returncode != 0:
        tail = log_file.read_text(errors="replace")[-4000:]
        raise CacheError(f"Lean exited {proc.returncode} for {extra_args[-1]}:\n{tail}")


@dataclass
class BuildSummary:
    out: Path
    layer: str
    hits: int
    misses: int
    total: int
    elapsed_s: float
    seal_path: Path
    sums_path: Path
    refused: int = 0


def import_closure(modules: dict[str, Path], goals: list[str]) -> dict[str, Path]:
    """The part of a layer that these modules need."""
    todo, needed = list(goals), {}
    while todo:
        mod = todo.pop()
        if mod in needed:
            continue
        if mod not in modules:
            raise CacheError(f"no source for {mod} in this layer")
        needed[mod] = modules[mod]
        todo += parse_local_imports(modules[mod].read_text(), set(modules))
    return needed


def module_keys(
    texts: dict[str, Path], lean_sha256: str, flags: list[str]
) -> tuple[dict[str, str], dict[str, str], dict[str, dict[str, str]]]:
    """Source digests, keys and dependency keys of a closed set of modules."""
    sources = {mod: sha256_file(path) for mod, path in texts.items()}
    deps = {mod: parse_local_imports(path.read_text(), set(texts)) for mod, path in texts.items()}
    keys: dict[str, str] = {}
    dep_keys: dict[str, dict[str, str]] = {}
    for mod in TopologicalSorter(deps).static_order():
        dep_keys[mod] = {d: keys[d] for d in deps[mod]}
        keys[mod] = compute_module_key(lean_sha256, flags, mod, sources[mod], dep_keys[mod])
    return sources, keys, dep_keys


def build_layer(
    *,
    out: Path,
    layer: str = "canonical",
    lean: Path | None = None,
    lane: Path | None = None,
    cache_dir: Path | None = DEFAULT_CACHE_DIR,
    use_cache: bool = True,
    workers: int = 4,
    memory_mb: int = 4096,
    stack_kb: int = 65536,
    warning_as_error: bool = True,
    extra: list[str] | None = None,
    extra_dirs: list[str] | None = None,
    f0_root: Path = F0_DIR,
    verbose: bool = True,
    goals: list[str] | None = None,
    trust: Trust = LANE,
) -> BuildSummary:
    """Stage sources, reuse/populate content-addressed .oleans, and seal out/ with SHA256SUMS.

    With `goals`, only the part of the layer that they need.
    """
    t0 = time.monotonic()
    if not use_cache or cache_dir is None:
        trust = Trust("off")
    lean_bin = resolve_lean(str(lean) if lean else None)
    lean_sha = toolchain_sha256(lean_bin, cache_dir if trust.mode == "lane" else None)
    flags = module_flags(memory_mb, stack_kb, warning_as_error)
    modules = resolve_layer(layer, extra=extra, extra_dirs=extra_dirs, f0_root=f0_root)
    if goals is not None:
        modules = import_closure(modules, goals)

    if out.exists():
        raise CacheError(f"output directory already exists (use a fresh directory): {out}")
    out.mkdir(parents=True, mode=0o755)
    src_dir = out / "src"
    lib_dir = out / "lib"
    logs_dir = out / "logs"
    src_dir.mkdir()
    lib_dir.mkdir()
    logs_dir.mkdir()

    staged: dict[str, Path] = {}
    for mod, src in sorted(modules.items()):
        staged[mod] = src_dir / f"{mod}.lean"
        staged[mod].parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, staged[mod])
    source_digests, keys, dep_key_maps = module_keys(staged, lean_sha, flags)
    deps = {mod: list(needs) for mod, needs in dep_key_maps.items()}

    if trust.reads or trust.writes:
        cache_dir.mkdir(parents=True, mode=0o700, exist_ok=True)
        ensure_no_symlinks(cache_dir)

    results: dict[str, dict[str, object]] = {}
    hits = 0
    misses = 0
    refused: list[str] = []

    def process_module(mod: str) -> tuple[str, bool, str]:
        key = keys[mod]
        olean_dest = lib_dir / f"{mod}.olean"
        olean_dest.parent.mkdir(parents=True, exist_ok=True)
        if trust.reads:
            entry = cache_dir / key
            if entry.exists() or entry.is_symlink():
                olean_sha = verify_cache_entry(
                    entry,
                    expected_key=key,
                    mod=mod,
                    lean_sha256=lean_sha,
                    flags=flags,
                    source_sha256=source_digests[mod],
                    dep_keys=dep_key_maps[mod],
                )
                if trust.admits(key, olean_sha):
                    shutil.copyfile(entry / "module.olean", olean_dest)
                    if sha256_file(olean_dest) != olean_sha:
                        raise CacheError(f"copied olean verification failed for {mod}")
                    return mod, True, olean_sha
                refused.append(mod)
        log_file = logs_dir / f"{mod.replace('/', '_')}.log"
        run_lean(
            lean=lean_bin,
            lane=lane,
            lean_path=str(lib_dir),
            cwd=src_dir,
            flags=flags,
            extra_args=["-o", str(olean_dest), f"{mod}.lean"],
            log_file=log_file,
        )
        olean_sha = sha256_file(olean_dest)
        if trust.writes:
            store_cache_entry(
                cache_dir,
                key=key,
                mod=mod,
                lean_sha256=lean_sha,
                flags=flags,
                source_path=src_dir / f"{mod}.lean",
                source_sha256=source_digests[mod],
                olean_path=olean_dest,
                olean_sha256=olean_sha,
                dep_keys=dep_key_maps[mod],
                same=trust.mode == "fresh",
            )
        return mod, False, olean_sha

    sorter = TopologicalSorter(deps)
    sorter.prepare()
    max_workers = max(1, min(workers, os.cpu_count() or 1))
    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        running = {}
        try:
            while sorter.is_active():
                for mod in sorter.get_ready():
                    running[pool.submit(process_module, mod)] = mod
                for fut in wait(running, return_when=FIRST_COMPLETED).done:
                    mod = running.pop(fut)
                    _, was_hit, olean_sha = fut.result()
                    if was_hit:
                        hits += 1
                    else:
                        misses += 1
                    results[mod] = {
                        "key": keys[mod],
                        "source_sha256": source_digests[mod],
                        "olean_sha256": olean_sha,
                        "cached": was_hit,
                        "deps": dep_key_maps[mod],
                    }
                    if verbose:
                        tag = "HIT " if was_hit else "MISS"
                        print(f"[{tag}] {mod}", flush=True)
                    sorter.done(mod)
        finally:
            for fut in running:
                fut.cancel()

    # Write deterministic SHA256SUMS (standard `shasum -a 256 -c` format) and seal.json.
    sum_lines: list[str] = []
    for mod in sorted(modules):
        sum_lines.append(f"{results[mod]['olean_sha256']}  lib/{mod}.olean")
    for mod in sorted(modules):
        sum_lines.append(f"{results[mod]['source_sha256']}  src/{mod}.lean")
    sums_path = out / "SHA256SUMS"
    sums_path.write_text("\n".join(sum_lines) + "\n")

    seal = {
        "schema": CACHE_SCHEMA,
        "layer": layer,
        "compiler": str(lean_bin),
        "lean_sha256": lean_sha,
        "lane": str(lane) if lane else None,
        "trust": trust.mode,
        "flags": flags,
        "hits": hits,
        "misses": misses,
        "modules": {mod: results[mod] for mod in sorted(results)},
    }
    seal_path = out / "seal.json"
    seal_path.write_text(json.dumps(seal, sort_keys=True, indent=2) + "\n")

    elapsed = time.monotonic() - t0
    if verbose:
        print(
            f"Built layer={layer} total={len(modules)} hits={hits} misses={misses} "
            f"refused={len(refused)} trust={trust.mode} elapsed={elapsed:.2f}s out={out}",
            flush=True,
        )
    return BuildSummary(
        out=out,
        layer=layer,
        hits=hits,
        misses=misses,
        total=len(modules),
        elapsed_s=elapsed,
        seal_path=seal_path,
        sums_path=sums_path,
        refused=len(refused),
    )


def verify_out(out: Path) -> dict:
    """Fail-closed verification of SHA256SUMS, seal.json, file sets, and no symlinks."""
    ensure_no_symlinks(out)
    sums_path = out / "SHA256SUMS"
    seal_path = out / "seal.json"
    if not sums_path.is_file() or not seal_path.is_file():
        raise CacheError(f"missing SHA256SUMS or seal.json in {out}")
    seal = json.loads(seal_path.read_text())
    if seal.get("schema") != CACHE_SCHEMA:
        raise CacheError(f"unsupported seal schema: {seal.get('schema')}")

    expected_files: dict[str, str] = {}
    for line in sums_path.read_text().splitlines():
        if not line.strip():
            continue
        if "  " not in line:
            raise CacheError(f"malformed SHA256SUMS line: {line!r}")
        digest, rel = line.split("  ", 1)
        if rel in expected_files:
            raise CacheError(f"duplicate entry in SHA256SUMS: {rel}")
        expected_files[rel] = digest

    actual_files: set[str] = set()
    for sub in ("lib", "src"):
        sub_dir = out / sub
        if not sub_dir.is_dir():
            raise CacheError(f"missing directory {sub_dir}")
        for p in sub_dir.rglob("*"):
            if p.is_symlink():
                raise CacheError(f"symlink inside {sub_dir}: {p}")
            if p.is_file():
                actual_files.add(str(p.relative_to(out)))

    if actual_files != set(expected_files):
        extra = sorted(actual_files - set(expected_files))
        missing = sorted(set(expected_files) - actual_files)
        raise CacheError(f"file set mismatch: missing={missing} extra={extra}")

    for rel, expected_digest in sorted(expected_files.items()):
        actual = sha256_file(out / rel)
        if actual != expected_digest:
            raise CacheError(f"digest mismatch for {rel}: expected {expected_digest}, got {actual}")

    # Cross-check seal.json against SHA256SUMS.
    modules = seal.get("modules", {})
    expected_from_seal: dict[str, str] = {}
    for mod, info in modules.items():
        expected_from_seal[f"lib/{mod}.olean"] = info["olean_sha256"]
        expected_from_seal[f"src/{mod}.lean"] = info["source_sha256"]
    if expected_from_seal != expected_files:
        raise CacheError("seal.json does not match SHA256SUMS")
    return seal


def sealed_keys(out: Path, lean_sha256: str, trust: Trust) -> dict[str, str]:
    """The key of every module of a built library, computed again from its sources.

    A library of another compiler is refused, and for `merge` and `fresh` so is one that was built with
    entries that such a run may not read.
    """
    seal = verify_out(out)
    if seal.get("lean_sha256") != lean_sha256:
        raise CacheError(f"{out} was built by another compiler")
    allowed = {"merge": ("merge", "fresh"), "fresh": ("fresh",)}.get(trust.mode)
    if allowed is not None and seal.get("trust") not in allowed:
        raise CacheError(f"{out} was built with trust {seal.get('trust')!r}, which does not do for {trust.mode}")
    texts = {mod: out / "src" / f"{mod}.lean" for mod in seal["modules"]}
    _, keys, _ = module_keys(texts, lean_sha256, seal["flags"])
    if keys != {mod: info["key"] for mod, info in seal["modules"].items()}:
        raise CacheError(f"the keys in the seal of {out} are not those of its sources")
    return keys


def write_manifest(cache_dir: Path, path: Path) -> int:
    """List every entry of a cache with the digest of its .olean, for a run on main to sign."""
    ensure_no_symlinks(cache_dir)
    entries = {}
    for entry in sorted(p for p in cache_dir.iterdir() if KEY_RE.fullmatch(p.name)):
        meta = json.loads((entry / "meta.json").read_text())
        facts = dict(mod=meta["module"], lean_sha256=meta["lean_sha256"], flags=meta["flags"],
                     source_sha256=meta["source_sha256"], dep_keys=meta["deps"], inputs=meta["inputs"])
        if compute_module_key(**facts) != entry.name:
            raise CacheError(f"{entry} is not the key of what it holds")
        entries[entry.name] = verify_cache_entry(entry, expected_key=entry.name, **facts)
    path.write_text(json.dumps({"schema": CACHE_SCHEMA, "entries": entries}, sort_keys=True, indent=1) + "\n")
    return len(entries)


def attested_by_main(path: Path) -> None:
    """Raise unless GitHub's signed provenance says that the receipts workflow made this file on main."""
    command = ["gh", "attestation", "verify", str(path), "--repo", MERGE_REPO, "--signer-workflow", MERGE_WORKFLOW,
               "--source-ref", MERGE_REF, "--deny-self-hosted-runners"]
    try:
        done = subprocess.run(command, capture_output=True, text=True, timeout=120)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise CacheError(f"cannot check who wrote {path.name}: {exc}") from exc
    if done.returncode != 0:
        raise CacheError(f"{path.name} has no provenance from {MERGE_WORKFLOW} on {MERGE_REF}: "
                         f"{done.stderr.strip()[-600:]}")


def merge_trust(manifest: Path, attested: Callable[[Path], None] = attested_by_main) -> Trust:
    """Trust the entries of a manifest that a run on main signed, and no others."""
    text = manifest.read_bytes()
    with tempfile.TemporaryDirectory(prefix="vrai-f0-manifest-") as tmp:
        checked = Path(tmp) / "manifest.json"  # what is checked is what is read
        checked.write_bytes(text)
        attested(checked)
    found = json.loads(text)
    if found.get("schema") != CACHE_SCHEMA:
        raise CacheError(f"unsupported manifest schema: {found.get('schema')}")
    entries = found["entries"]
    if not all(KEY_RE.fullmatch(k) and KEY_RE.fullmatch(v) for k, v in entries.items()):
        raise CacheError("malformed manifest")
    return Trust("merge", entries)


def named_trust(mode: str, manifest: str | Path | None) -> Trust:
    """The trust that a command line or the environment asks for."""
    if mode != "merge":
        return Trust(mode)
    if not manifest:
        raise CacheError("trust merge needs the manifest of a run on main")
    return merge_trust(Path(manifest))


def _check_ident(value: str, label: str) -> str:
    if not IDENT_RE.match(value):
        raise CacheError(f"invalid Lean identifier for {label}: {value!r}")
    return value


def compute_audit_key(
    *,
    lean_sha256: str,
    flags: list[str],
    imports: list[str],
    root: str,
    expected: list[str],
    banned: list[str],
    banned_imports: list[str],
    leaf_src: str,
    lib: Path,
) -> str:
    oleans = {
        str(p.relative_to(lib)): sha256_file(p)
        for p in sorted(lib.rglob("*.olean"))
    }
    payload = {
        "schema": CACHE_SCHEMA,
        "kind": "audit-v1",
        "lean_sha256": lean_sha256,
        "flags": list(flags),
        "imports": list(imports),
        "root": root,
        "expected": list(expected),
        "banned": list(banned),
        "banned_imports": list(banned_imports),
        "leaf_src_sha256": sha256(leaf_src.encode()).hexdigest(),
        "oleans": oleans,
    }
    return sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def select_affected(
    *,
    layer: str,
    changed_paths: list[str],
    extra: list[str] | None = None,
    extra_dirs: list[str] | None = None,
    f0_root: Path = F0_DIR,
    repo_root: Path | None = None,
) -> dict[str, object]:
    """Compute the transitive reverse-dependency closure of changed F0 Lean modules.

    Fails open (selects all modules in the layer) when changed_paths is empty or
    contains any build config, toolchain, Rust exporter, or unrecognized file.
    """
    modules = resolve_layer(layer, extra=extra, extra_dirs=extra_dirs, f0_root=f0_root)
    known = set(modules)
    deps: dict[str, list[str]] = {}
    rev_deps: dict[str, set[str]] = {m: set() for m in modules}
    for mod, src in modules.items():
        local_deps = parse_local_imports(src.read_text(), known)
        deps[mod] = local_deps
        for dep in local_deps:
            rev_deps[dep].add(mod)

    topo = list(TopologicalSorter(deps).static_order())
    root_dir = (repo_root or f0_root.parents[2]).resolve()

    def all_result(reason: str) -> dict[str, object]:
        controls = [m for m in topo if m.endswith(("Controls", "Audit", "Pilot"))]
        return {
            "layer": layer,
            "all": True,
            "reason": reason,
            "total": len(topo),
            "modules": topo,
            "controls": controls,
        }

    if not changed_paths:
        return all_result("empty-diff")

    path_to_mod: dict[Path, str] = {src.resolve(): mod for mod, src in modules.items()}
    f0_resolved = f0_root.resolve()
    seeds: set[str] = set()
    for raw in changed_paths:
        cleaned = raw.strip().lstrip("./")
        if not cleaned:
            continue
        candidate = (root_dir / cleaned).resolve()
        if candidate in path_to_mod:
            seeds.add(path_to_mod[candidate])
            continue
        if cleaned.startswith(("docs/", "paper/", "research/", "README.md")):
            continue
        # Another .lean file under f0/ that is not part of this layer cannot affect it.
        if candidate.suffix == ".lean" and (f0_resolved in candidate.parents):
            continue
        return all_result(f"fail-open:{cleaned}")

    # Compute transitive reverse-dependency closure.
    affected: set[str] = set(seeds)
    stack = list(seeds)
    while stack:
        cur = stack.pop()
        for nxt in rev_deps.get(cur, ()):
            if nxt not in affected:
                affected.add(nxt)
                stack.append(nxt)

    ordered = [m for m in topo if m in affected]
    controls = [m for m in ordered if m.endswith(("Controls", "Audit", "Pilot"))]
    return {
        "layer": layer,
        "all": False,
        "reason": f"seeds={','.join(sorted(seeds)) or 'none'}",
        "total": len(topo),
        "modules": ordered,
        "controls": controls,
    }


def audit_theorem(
    *,
    lib: Path,
    imports: list[str],
    root: str,
    expected: list[str] | None = None,
    banned: list[str] | None = None,
    banned_imports: list[str] | None = None,
    lean: Path | None = None,
    lane: Path | None = None,
    cache_dir: Path | None = DEFAULT_CACHE_DIR,
    use_cache: bool = True,
    memory_mb: int = 4096,
    stack_kb: int = 65536,
    trust: Trust = LANE,
) -> str:
    """Run a fail-closed B0V1Inventory + axiom + dependency audit against a compiled lib.

    Nobody vouches for a cached audit, so only `lane` reads or writes one.
    """
    ensure_no_symlinks(lib)
    if not (lib / "B0V1Inventory.olean").is_file():
        raise CacheError(f"B0V1Inventory.olean missing in {lib}")
    lean_bin = resolve_lean(str(lean) if lean else None)
    clean_imports = [_check_ident(m, "import") for m in imports]
    clean_root = _check_ident(root, "root")
    clean_expect = [_check_ident(n, "expect") for n in (expected or ())]
    clean_ban = [_check_ident(n, "ban") for n in (banned or ())]
    clean_ban_imp = [_check_ident(m, "ban-import") for m in (banned_imports or ())]
    flags = module_flags(memory_mb, stack_kb, warning_as_error=True)

    def name_list(items: list[str]) -> str:
        return "[" + ", ".join(f"`{n}" for n in items) + "]"

    import_lines = "\n".join(
        f"import {m}" for m in [*clean_imports, "B0V1Inventory", "Lean.Util.CollectAxioms"]
    )
    leaf_src = f"""{import_lines}

open Lean F0029.B0.V1.Inventory

def runAudit : Inspect Unit := do
  let root : Name := `{clean_root}
  let env ← getEnv
  let some (.thmInfo _) := env.find? root | throwError "expected theorem {{root}}"
  let axs ← collectAxioms root
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
  logInfo m!"{{root}}: axioms={{axs}}"
  requireClean root "audit"
  let used ← constants env root
  for n in {name_list(clean_ban)} do
    if used.contains n then throwError "banned constant {{n}}"
  for (m, _) in ← imports env root do
    if {name_list(clean_ban_imp)}.contains m then throwError "banned import {{m}}"
  for n in {name_list(clean_expect)} do
    unless used.contains n do throwError "missing proof dependency {{n}}"

run_cmd runAudit
"""

    audit_key: str | None = None
    audit_cache_file: Path | None = None
    if use_cache and cache_dir is not None and trust.mode == "lane":
        ensure_no_symlinks(cache_dir)
        audit_key = compute_audit_key(
            lean_sha256=toolchain_sha256(lean_bin, cache_dir),
            flags=flags,
            imports=clean_imports,
            root=clean_root,
            expected=clean_expect,
            banned=clean_ban,
            banned_imports=clean_ban_imp,
            leaf_src=leaf_src,
            lib=lib,
        )
        audit_cache_file = cache_dir / "audits" / f"{audit_key}.json"
        if audit_cache_file.is_symlink():
            raise CacheError(f"refusing symlinked audit cache entry: {audit_cache_file}")
        if audit_cache_file.is_file():
            try:
                cached = json.loads(audit_cache_file.read_text())
            except (OSError, ValueError) as exc:
                raise CacheError(f"corrupt audit cache entry: {audit_cache_file}: {exc}") from exc
            if (
                isinstance(cached, dict)
                and cached.get("schema") == CACHE_SCHEMA
                and cached.get("key") == audit_key
                and cached.get("root") == clean_root
                and isinstance(cached.get("output"), str)
                and sha256(cached["output"].encode()).hexdigest() == cached.get("output_sha256")
            ):
                return cached["output"]
            raise CacheError(f"corrupt audit cache entry: {audit_cache_file}")
    # Place temp dir under /private/tmp so lane_lean.py's seatbelt profile allows writes.
    tmp_root = Path("/private/tmp") if Path("/private/tmp").is_dir() else None
    with tempfile.TemporaryDirectory(dir=tmp_root, prefix="vrai-f0-audit-") as tmp:
        work = Path(tmp)
        (work / "AuditLeaf.lean").write_text(leaf_src)
        log_file = work / "AuditLeaf.log"
        run_lean(
            lean=lean_bin,
            lane=lane,
            lean_path=str(lib),
            cwd=work,
            flags=flags,
            extra_args=["AuditLeaf.lean"],
            log_file=log_file,
        )
        output = log_file.read_text()

    if audit_cache_file is not None and audit_key is not None:
        audit_cache_file.parent.mkdir(parents=True, exist_ok=True)
        record = {
            "schema": CACHE_SCHEMA,
            "key": audit_key,
            "root": clean_root,
            "output": output,
            "output_sha256": sha256(output.encode()).hexdigest(),
        }
        tmp_path = audit_cache_file.with_suffix(f".tmp.{os.getpid()}")
        tmp_path.write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
        os.replace(tmp_path, audit_cache_file)
    return output


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Shared content-addressed .olean cache, guarded Lean builder, and B0V1Inventory audit helper."
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_build = sub.add_parser("build", help="Build or reuse a shared F0 Lean layer and seal with SHA256SUMS.")
    p_build.add_argument("--out", required=True, type=Path, help="Fresh output directory (e.g. /private/tmp/...).")
    p_build.add_argument("--layer", default="canonical", choices=sorted(LAYERS), help="Named F0 layer.")
    p_build.add_argument("--lean", default=None, help="Path to stock Lean binary (defaults to elan which lean).")
    p_build.add_argument("--lane", default=None, help="Optional lane_lean.py guard script (or VRAI_LANE_LEAN).")
    p_build.add_argument("--no-lane", action="store_true", help="Ignore VRAI_LANE_LEAN and invoke stock Lean directly.")
    p_build.add_argument("--cache-dir", type=Path, default=DEFAULT_CACHE_DIR, help="Shared .olean cache directory.")
    p_build.add_argument("--no-cache", action="store_true", help="Disable reading/writing the shared cache.")
    p_build.add_argument("--trust", default="lane", choices=("lane", "merge", "fresh", "off"),
                         help="Which cache entries may be read. merge needs --manifest.")
    p_build.add_argument("--manifest", type=Path, default=None, help="Signed manifest of the receipts run on main.")
    p_build.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1))
    p_build.add_argument("--memory", type=int, default=4096, help="Lean -M limit in MiB.")
    p_build.add_argument("--stack", type=int, default=65536, help="Lean -s stack size in KiB.")
    p_build.add_argument("--extra", action="append", default=[], help="Extra MODULE=PATH to include in the DAG.")
    p_build.add_argument("--extra-dir", action="append", default=[], help="Directory of extra *.lean modules.")
    p_build.add_argument("--quiet", action="store_true")

    p_verify = sub.add_parser("verify", help="Verify SHA256SUMS and seal.json in a built output directory.")
    p_verify.add_argument("out", type=Path)

    p_manifest = sub.add_parser("manifest", help="Verify every cache entry and list its .olean digest, to be signed on main.")
    p_manifest.add_argument("--cache-dir", type=Path, required=True)
    p_manifest.add_argument("--out", type=Path, required=True)

    p_audit = sub.add_parser("audit", help="Run a fail-closed B0V1Inventory + axiom audit on a theorem.")
    p_audit.add_argument("--lib", required=True, type=Path, help="Directory containing compiled .olean files.")
    p_audit.add_argument("--import", dest="imports", action="append", required=True, help="Lean module(s) to import.")
    p_audit.add_argument("--root", required=True, help="Fully qualified theorem name to audit.")
    p_audit.add_argument("--expect", action="append", default=[], help="Constant(s) required in proof closure.")
    p_audit.add_argument("--ban", action="append", default=[], help="Constant(s) forbidden in proof closure.")
    p_audit.add_argument("--ban-import", action="append", default=[], help="Module(s) forbidden in import closure.")
    p_audit.add_argument("--lean", default=None)
    p_audit.add_argument("--lane", default=None)
    p_audit.add_argument("--no-lane", action="store_true")
    p_audit.add_argument("--cache-dir", type=Path, default=DEFAULT_CACHE_DIR)
    p_audit.add_argument("--no-cache", action="store_true")
    p_audit.add_argument("--trust", default="lane", choices=("lane", "merge", "fresh", "off"),
                         help="Which cache entries may be read. merge needs --manifest.")
    p_audit.add_argument("--manifest", type=Path, default=None, help="Signed manifest of the receipts run on main.")
    p_audit.add_argument("--memory", type=int, default=4096)
    p_audit.add_argument("--stack", type=int, default=65536)

    p_select = sub.add_parser(
        "select",
        help="Select affected F0 Lean modules and controls from a git diff or --changed paths (fail-open).",
    )
    p_select.add_argument("--layer", default="cli", choices=sorted(LAYERS))
    p_select.add_argument("--base", default="origin/main")
    p_select.add_argument("--head", default="HEAD")
    p_select.add_argument("--changed", action="append", default=None)
    p_select.add_argument("--extra", action="append", default=[])
    p_select.add_argument("--extra-dir", action="append", default=[])
    p_select.add_argument("--json", action="store_true")

    sub.add_parser("layers", help="List available shared F0 layers and their module counts.")

    p_bench = sub.add_parser(
        "bench",
        help="Measure cold-vs-warm build times for a layer in temporary directories and verify SHA256SUMS.",
    )
    p_bench.add_argument("--layer", default="cli", choices=sorted(LAYERS))
    p_bench.add_argument("--cache-dir", type=Path, default=DEFAULT_CACHE_DIR)
    p_bench.add_argument("--isolated-cache", action="store_true", help="Use a fresh temp cache for a true cold miss.")
    p_bench.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1))
    p_bench.add_argument("--lean", default=None)
    p_bench.add_argument("--lane", default=None)
    p_bench.add_argument("--no-lane", action="store_true")

    args = parser.parse_args(argv)
    try:
        if args.cmd == "layers":
            for name in LAYERS:
                mods = resolve_layer(name)
                print(f"{name:12s} {len(mods):2d} modules")
            return 0
        if args.cmd == "bench":
            lane = resolve_lane(args.lane, no_lane=args.no_lane)
            lean = resolve_lean(args.lean)
            tmp_root = Path("/private/tmp") if Path("/private/tmp").is_dir() else None
            with tempfile.TemporaryDirectory(dir=tmp_root, prefix="vrai-f0-bench-") as tmp:
                base = Path(tmp)
                cache_dir = base / "cache" if args.isolated_cache else args.cache_dir.resolve()
                cold = build_layer(
                    out=base / "cold",
                    layer=args.layer,
                    lean=lean,
                    lane=lane,
                    cache_dir=cache_dir,
                    workers=args.workers,
                    verbose=False,
                )
                verify_out(base / "cold")
                subprocess.run(
                    ["shasum", "-a", "256", "-c", "SHA256SUMS"],
                    cwd=base / "cold",
                    check=True,
                    stdout=subprocess.DEVNULL,
                )
                warm = build_layer(
                    out=base / "warm",
                    layer=args.layer,
                    lean=lean,
                    lane=lane,
                    cache_dir=cache_dir,
                    workers=args.workers,
                    verbose=False,
                )
                verify_out(base / "warm")
                if (base / "cold" / "SHA256SUMS").read_text() != (base / "warm" / "SHA256SUMS").read_text():
                    raise CacheError("cold and warm SHA256SUMS differ")
                speedup = cold.elapsed_s / max(warm.elapsed_s, 1e-6)
                print(
                    f"layer={args.layer} modules={cold.total} "
                    f"pass1={cold.elapsed_s:.2f}s (hits={cold.hits}, misses={cold.misses}) -> "
                    f"pass2={warm.elapsed_s:.2f}s (hits={warm.hits}, misses={warm.misses}) "
                    f"speedup={speedup:.1f}x SHA256SUMS=identical"
                )
            return 0
        if args.cmd == "build":
            lane = resolve_lane(args.lane, no_lane=args.no_lane)
            lean = resolve_lean(args.lean)
            build_layer(
                out=args.out.resolve(),
                layer=args.layer,
                lean=lean,
                lane=lane,
                cache_dir=args.cache_dir.resolve(),
                use_cache=not args.no_cache,
                trust=named_trust(args.trust, args.manifest),
                workers=args.workers,
                memory_mb=args.memory,
                stack_kb=args.stack,
                extra=args.extra,
                extra_dirs=args.extra_dir,
                verbose=not args.quiet,
            )
            return 0
        if args.cmd == "manifest":
            count = write_manifest(args.cache_dir.resolve(), args.out)
            print(f"{count} entries in {args.out}")
            return 0
        if args.cmd == "verify":
            seal = verify_out(args.out.resolve())
            print(f"OK {args.out}: layer={seal['layer']} modules={len(seal['modules'])}")
            return 0
        if args.cmd == "select":
            if args.changed is not None:
                changed = args.changed
            else:
                repo_root = F0_DIR.parents[2]
                try:
                    mb = subprocess.check_output(
                        ["git", "-C", str(repo_root), "merge-base", args.base, args.head], text=True
                    ).strip()
                    diff = subprocess.check_output(
                        ["git", "-C", str(repo_root), "diff", "--name-only", "--no-renames", mb, args.head],
                        text=True,
                    )
                    changed = [line for line in diff.splitlines() if line.strip()]
                    if args.head == "HEAD":
                        dirty = subprocess.check_output(
                            ["git", "-C", str(repo_root), "status", "--porcelain", "--untracked-files=all"],
                            text=True,
                        )
                        for entry in dirty.splitlines():
                            if len(entry) > 3:
                                path = entry[3:].split(" -> ")[-1].strip()
                                if path and path not in changed:
                                    changed.append(path)
                except subprocess.CalledProcessError:
                    changed = []
            sel = select_affected(
                layer=args.layer,
                changed_paths=changed,
                extra=args.extra,
                extra_dirs=args.extra_dir,
            )
            if args.json:
                print(json.dumps(sel, indent=2, sort_keys=True))
            else:
                print(f"layer={sel['layer']} all={sel['all']} selected={len(sel['modules'])}/{sel['total']} ({sel['reason']})")
                if sel["modules"]:
                    print("modules:", " ".join(sel["modules"]))
                if sel["controls"]:
                    print("controls:", " ".join(sel["controls"]))
            return 0
        if args.cmd == "audit":
            lane = resolve_lane(args.lane, no_lane=args.no_lane)
            lean = resolve_lean(args.lean)
            output = audit_theorem(
                lib=args.lib.resolve(),
                imports=args.imports,
                root=args.root,
                expected=args.expect,
                banned=args.ban,
                banned_imports=args.ban_import,
                lean=lean,
                lane=lane,
                cache_dir=args.cache_dir.resolve(),
                use_cache=not args.no_cache,
                trust=named_trust(args.trust, args.manifest),
                memory_mb=args.memory,
                stack_kb=args.stack,
            )
            print(output, end="")
            return 0
    except CacheError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
