"""Write SHA256SUMS over every file of a run, so that the raw evidence can be checked later."""
import hashlib
import sys
from pathlib import Path


def main() -> None:
    root = Path(sys.argv[1]).resolve()
    out = root / "SHA256SUMS"
    # Compiled objects are rebuilt from the sources beside them.
    paths = sorted(p for p in root.rglob("*") if p.is_file() and p != out and p.suffix != ".olean")
    out.write_text("".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(root)}\n"
                           for p in paths))
    print(f"{hashlib.sha256(out.read_bytes()).hexdigest()}  SHA256SUMS ({len(paths)} files)")


if __name__ == "__main__":
    main()
