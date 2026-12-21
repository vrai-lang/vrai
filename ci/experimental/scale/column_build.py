"""Specialize one executable lookup in the disposable B0 build tree."""
from hashlib import sha256
from pathlib import Path
import sys


COLUMN = Path(__file__).resolve().parents[3] / "formal/experimental/scale/b0/Column.lean"
READER = "2a8b6b4c76c2f9137b20031e9a123a0b77b5d8b34ea595c8c70e01d1f5020bee"
BUILDER = "8bab7582499bc938a159de6eb64380d7b502a47226fb8340c079fd9357927205"
BASE = "0838ca55d92f4dd9348326459bee9efc115919f9504d70ac793b43cbc2bc32a8"
PROFILE = "aa25795730d5de16accf0f105272f20862f444b8c1e7fa57a72ea654a612e38a"
SCALED_BASE = "df306c1613557d62d6fc95cc975a18c5f716c1c5c25361a4ca3b901b37c971c8"
SCALED_PROFILE = "058c9acd3ae58f67588b8449c9b245a7b27284d1b14cf2bc732d81d30a925506"


def pinned(file: Path, expected: str) -> str:
    data = file.read_bytes()
    if file.is_symlink() or sha256(data).hexdigest() != expected:
        raise ValueError(f"unexpected frozen {file.name}")
    return data.decode()


def once(text: str, old: str, new: str) -> str:
    if text.count(old) != 1:
        raise ValueError("non-unique substitution")
    return text.replace(old, new)


def specialize(out: Path) -> None:
    repo = out / "repo"
    if (repo / ".git").exists() or not out.is_absolute() or repo.is_symlink():
        raise ValueError("expected a disposable archive")
    folder = repo / "formal/experimental/f0029"
    reader = folder / "B0Source.lean"
    stage = folder / "rust_search_stage.py"
    text = pinned(reader, READER)
    build = pinned(stage, BUILDER)
    decl = "namespace F0029.B0\n"
    text = once(text, decl, COLUMN.read_text() + "\n" + decl)
    text = once(text, "return Fin.cases first rest", "return Scale.column first rest")
    # Keep both content checks, the full import audit and the ordinary seal.
    build = once(once(build, BASE, SCALED_BASE), PROFILE, SCALED_PROFILE)
    reader.write_text(text)
    stage.write_text(build)
    print("B0_COLUMN", sha256(text.encode()).hexdigest(), SCALED_BASE, SCALED_PROFILE)


if __name__ == "__main__":
    specialize(Path(sys.argv[1]))
