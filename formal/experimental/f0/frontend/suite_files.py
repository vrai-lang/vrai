"""Additions to the test and build lists. A bad entry must stop the whole plan."""
from collections.abc import Iterable, Iterator
from pathlib import Path
import re
import tomllib

TARGETS = Path(__file__).resolve().parent / "build_targets"
BUILDERS = ("v11", "v11_cert", "v11_load", "v11_rank", "v11_sym")


def files(directory: Path, suffix: str) -> Iterator[Path]:
    # glob can suppress directory read errors. These directories are tracked, even when empty.
    if directory.is_symlink():
        raise ValueError(f"symlinked suite directory: {directory}")
    for path in sorted(directory.iterdir()):
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"expected a regular file: {path}")
        if path.name == "README.md":
            continue
        if path.suffix != suffix:
            raise ValueError(f"expected a {suffix} file: {path}")
        yield path


def require_unique(names: Iterable[str]) -> None:
    seen: set[str] = set()
    for name in names:
        if name in seen:
            raise ValueError(f"duplicate name: {name}")
        seen.add(name)


def targets(builder: str, existing: list[str]) -> list[str]:
    """Only the requested build takes its additions. A goal may belong to several builds."""
    by_lane: dict[str, list[str]] = {lane: [] for lane in BUILDERS}
    by_lane[builder].extend(existing)
    for path in files(TARGETS, ".toml"):
        try:
            with path.open("rb") as source:
                additions = tomllib.load(source)
        except ValueError as error:
            raise ValueError(f"{path}: {error}") from error
        if not additions or additions.keys() - by_lane.keys():
            raise ValueError(f"expected build names from {BUILDERS} in {path}")
        for lane, names in additions.items():
            if not isinstance(names, list) or not names or not all(
                    isinstance(name, str) and re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", name) for name in names):
                raise ValueError(f"expected module names for {lane} in {path}")
            by_lane[lane].extend(names)
    for goals in by_lane.values():
        require_unique(goals)
    return by_lane[builder]
