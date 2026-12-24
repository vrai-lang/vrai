"""Receipts: a proved piece is not proved again while nothing that it depends on has changed.

A receipt is an entry of the shared cache of `cache_build.py`. Its key has the text of the module, the flags,
the whole toolchain, the files that the module reads, and the keys of everything that it imports, down to the
sources of the checker. Lean runs in a directory that holds only what is in the key, so an input that the key
leaves out is an error and not a stale proof.

Lean does not check an imported .olean again, so a receipt is worth what its writer is worth. RECEIPTS says which
ones count:

    lane   any that is intact, and write new ones. The default, for feedback only
    merge  only those in RECEIPTS_MANIFEST, which must have GitHub's provenance of the receipts run on main
    fresh  none, and write them all. The nightly run on main
    off    none, and write none. The default in CI
"""
import os
import re
import shutil
import sys
import threading
from dataclasses import dataclass
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[2]))
import cache_build  # noqa: E402
from cache_build import CacheError, Trust  # noqa: E402

READS = re.compile(r'"([^"\n]*\.json)"')


def asked_trust() -> Trust:
    """What the environment asks for. A run in CI must ask, so that lane trust never decides a merge by default."""
    mode = os.environ.get("RECEIPTS") or ("off" if os.environ.get("CI") else "lane")
    return cache_build.named_trust(mode, os.environ.get("RECEIPTS_MANIFEST"))


@dataclass(frozen=True)
class Plan:
    """A module that is about to be checked, and all that its .olean depends on."""
    name: str
    key: str
    source: Path
    source_sha256: str
    flags: list[str]
    deps: dict[str, str]
    inputs: dict[str, str]
    needs: frozenset[str]  # the generated modules that it imports, directly or not

    def facts(self, compiler: str) -> dict[str, object]:
        return dict(mod=self.name, lean_sha256=compiler, flags=self.flags, source_sha256=self.source_sha256,
                    dep_keys=self.deps, inputs=self.inputs)


@dataclass(frozen=True)
class Found:
    olean: Path
    sha256: str
    cpu_s: float
    peak_mb: float


class Receipts:
    """The receipts for proofs over one library with one compiler."""

    def __init__(self, build: Path, lean: Path, trust: Trust, cache: Path = cache_build.DEFAULT_CACHE_DIR) -> None:
        self.trust, self.cache = trust, cache
        self.compiler = cache_build.toolchain_sha256(lean, cache if trust.mode == "lane" else None)
        self.library = cache_build.sealed_keys(build, self.compiler, trust)
        self.toolchain = lean.parent.parent / "lib/lean"
        self.refused: list[str] = []
        self.lock = threading.Lock()

    def plan(self, directory: Path, name: str, flags: list[str], made: dict[str, Plan]) -> Plan:
        """Find everything that DIRECTORY/NAME.lean depends on. MADE are the generated modules so far."""
        source = directory / f"{name}.lean"
        text = source.read_text()
        if name in self.library:
            raise CacheError(f"{name} is also a module of the library")
        deps, needs = {}, set()
        for module in cache_build.header_imports(text):
            path = module.replace(".", "/")
            if module in made:
                deps[module] = made[module].key
                needs |= {module} | made[module].needs
            elif path in self.library:
                deps[path] = self.library[path]
            elif not (self.toolchain / f"{path}.olean").is_file():
                raise CacheError(f"{name} imports {module}, which has no key")
        inputs = {file: cache_build.sha256_file(directory / file) for file in sorted(set(READS.findall(text)))}
        digest = cache_build.sha256_file(source)
        key = cache_build.compute_module_key(self.compiler, flags, name, digest, deps, inputs)
        return Plan(name, key, source, digest, flags, deps, inputs, frozenset(needs))

    def find(self, plan: Plan) -> Found | None:
        """The receipt of this plan, if there is one that this run may trust."""
        entry = self.cache / plan.key
        if not self.trust.reads or not (entry.exists() or entry.is_symlink()):
            return None
        olean = cache_build.verify_cache_entry(entry, expected_key=plan.key, **plan.facts(self.compiler))
        if not self.trust.admits(plan.key, olean):
            with self.lock:
                self.refused.append(plan.name)
            print(f"refused the receipt of {plan.name}: no run on main vouches for it", flush=True)
            return None
        cost = cache_build.json.loads((entry / "meta.json").read_text())["cost"]
        return Found(entry / "module.olean", olean, cost["cpu_s"], cost["peak_mb"])

    def stage(self, plan: Plan, directory: Path) -> Path:
        """A directory with the module, its inputs and the generated modules that it imports, and nothing else."""
        stage = directory / "stage" / plan.name
        stage.mkdir(parents=True)
        for file in (plan.source.name, *plan.inputs, *(f"{module}.olean" for module in plan.needs)):
            os.link(directory / file, stage / file)
        return stage

    def save(self, plan: Plan, olean: Path, cpu_s: float, peak_mb: float) -> None:
        if self.trust.writes:
            cache_build.store_cache_entry(
                self.cache, key=plan.key, source_path=plan.source, olean_path=olean,
                olean_sha256=cache_build.sha256_file(olean), cost=dict(cpu_s=round(cpu_s, 2), peak_mb=round(peak_mb)),
                same=self.trust.mode == "fresh", **plan.facts(self.compiler))


def take(found: Found, target: Path) -> None:
    """Copy the .olean of a receipt. What was judged is what is used."""
    shutil.copyfile(found.olean, target)
    if cache_build.sha256_file(target) != found.sha256:
        raise CacheError(f"copied olean verification failed for {target.name}")
