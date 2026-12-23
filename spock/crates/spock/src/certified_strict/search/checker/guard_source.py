"""Run the two checked Ops sources under Python -IBS, without loader selection."""
from hashlib import sha256
from pathlib import Path
import sys
from types import ModuleType


def checked(path: Path, expected: str) -> bytes:
    if path.resolve(strict=True) != path or not path.is_file():
        sys.exit(f"indirect guard source: {path}")
    source = path.read_bytes()
    if sha256(source).hexdigest() != expected:
        sys.exit(f"guard source changed: {path}")
    return source


def main() -> None:
    raw, lane_hash, guard_hash, *args = sys.argv[1:]
    lane = Path(raw)
    if str(lane) != raw or lane.name != "lane_lean.py" or not lane.is_absolute():
        sys.exit("invalid lane path")
    guard = lane.with_name("lean_guard.py")
    lane_source = checked(lane, lane_hash)
    guard_source = checked(guard, guard_hash)

    # Compile the exact buffers we hashed. The lane imports lean_guard and
    # derives the shared lock directory from lean_guard.__file__.
    sys.argv = [raw, *args]
    for name, path, source in (("lean_guard", guard, guard_source), ("__main__", lane, lane_source)):
        module = ModuleType(name)
        module.__file__ = str(path)
        sys.modules[name] = module
        exec(compile(source, str(path), "exec", dont_inherit=True), module.__dict__)


if __name__ == "__main__":
    main()
