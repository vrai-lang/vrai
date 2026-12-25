"""Take requests from their sources alone, and record where each proof comes from.

    python3 -B record.py TOOLS OUT LEAN record:PATH.spock::model ...

This is one hosted job. It makes the tools once, from the checkout, and then takes the requests one after the other. Each gets a
new directory, a trace of its own and a record of its own. When all have run, each record is verified in a process of its own.
There is no option for a certificate, a hint, a directory or a library that somebody else made: TOOLS and OUT must not exist.

OUT/records.tsv has a line for each request, and OUT/<request>/verified.json is there only if the record holds. The exit code is 0
if every request has its line, whatever it says.
"""
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import opened  # noqa: E402
from make import PYTHON, ROOT, RUST, sealed  # noqa: E402
from verify import WORD, Withheld, clean, requested  # noqa: E402

SECONDS = 2700  # wall time of one request: 720 CPU s of the policy, and the audits


def told(place: Path) -> dict[str, str]:
    """The environment of what is traced. Temporary files go to a place that the rules of the trace have."""
    return {**os.environ, "RECEIPTS": "off", "TMPDIR": str(place / "tmp")}


def name_of(item: str) -> str:
    return item.removeprefix(WORD).replace("::", "+").replace("/", "+")


def make_tools(at: Path, lean: Path) -> None:
    """The one part that needs the network runs first. Cargo holds what it fetches to the digests in Cargo.lock."""
    if os.environ.get("RECEIPTS") != "off":
        raise SystemExit("receipts must be off: set RECEIPTS=off")
    clean()
    subprocess.run(["rustup", "toolchain", "install", RUST, "--profile", "minimal"], check=True)
    subprocess.run(["cargo", f"+{RUST}", "fetch", "-q", "--locked"], cwd=ROOT / "spock", check=True)
    at.mkdir(parents=True)  # which fails if it is there
    (at / "tmp").mkdir()
    said = at.with_name(f"{at.name}.log")
    code = opened.traced(at.with_name(f"{at.name}.trace"), [*PYTHON, HERE / "make.py", "tools", at, lean], ROOT,
                         told(at), said, 3600)
    if code:
        raise SystemExit(f"the tools cannot be made:\n{said.read_text(errors='replace')[-3000:]}")
    at.with_name(f"{at.name}.sha256").write_text(sealed(at, "target", "tmp") + "\n")


def take(at: Path, lean: Path, place: Path, item: str) -> None:
    """One request, from its source to its record. Whatever stops it leaves no record."""
    place.mkdir(parents=True)
    own = place / "own"
    command = [*PYTHON, HERE / "make.py", "request", at, lean, own, item.removeprefix(WORD)]
    try:
        code = opened.traced(place / "trace", command, ROOT, told(own), place / "said.log", SECONDS)
        if code:
            raise opened.Refused(f"exit {code}: {' '.join((place / 'said.log').read_text(errors='replace').split())[-300:]}")
    except opened.Refused as e:
        (place / "refused").write_text(f"{e}\n")
        (own / "origin.json").unlink(missing_ok=True)


def verified(at: Path, lean: Path, place: Path, item: str) -> tuple[str, str]:
    done = subprocess.run([*PYTHON, HERE / "verify.py", at, lean, place, item], capture_output=True, text=True,
                          stdin=subprocess.DEVNULL)
    word, _, why = done.stdout.strip().partition("\t")
    if done.returncode == 0 and word == "verified" and (place / "verified.json").is_file():
        return word, why
    (place / "verified.json").unlink(missing_ok=True)
    return "withheld", why if word == "withheld" else f"verify.py stopped: {' '.join(done.stderr.split())[-300:]}"


def main() -> None:
    at, out, lean = (Path(x).resolve() for x in sys.argv[1:4])
    try:
        items = requested(" ".join(sys.argv[4:]))
    except Withheld as e:
        raise SystemExit(str(e))
    if len({name_of(x) for x in items}) < len(items):
        raise SystemExit("two requests would have the same directory")
    out.mkdir(parents=True)
    make_tools(at, lean)
    for item in items:
        began = time.monotonic()
        take(at, lean, out / name_of(item), item)
        print(f"{item}: {time.monotonic() - began:.0f} s", flush=True)
    with (out / "records.tsv").open("w") as f:
        f.write("request\tverdict\twhy\n")
        for item in items:
            word, why = verified(at, lean, out / name_of(item), item)
            f.write(f"{item}\t{word}\t{' '.join(why.split())}\n")
            print(f"{word}\t{item}\t{why}", flush=True)


if __name__ == "__main__":
    main()
