"""Rerun disclosed G3 cases. The original scores and blind denominator never change."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from blind import capture, disclose, freeze, public, save, score, sources
from blind_evidence import materialize
from driver import decode, digest, encode, require


# Coordinator seals published on #556 before answer disclosure, in track
# order. Never learn the expected digest from the supplied archive.
ORIGINAL = "49696a8c2cdfe876adaa2a3f9a4f4d041af0e50c40d974b626c9477db35035dc"
ROUND_THREE = "ec6b26923a5c7c06e4a897ca83a1f2b66619926c504be9e4742ff8fb04fbde70"
ROUND_FOUR = "9568b9c3df7a3dc91fb8a5b9cad8cd60934bcb081e27c7c5a489d1419da2dc97"
ROUND_FIVE = "ec792451f64ca77abc27e00bc0c9e96489dc6eb2e8c54390a4f1a930696a1262"
ARCHIVES = {"1": ("capture2", ORIGINAL), "2": ("capture", ORIGINAL),
            "3": ("cap", ROUND_THREE), "4": ("cap", ROUND_FOUR),
            "5": ("cap", ROUND_FIVE)}
SEALED = {
    "1": {
        "finite": "d8d88096c8c878890138021e34aa0fd32d1009776b05369990eec83db505c218",
        "inductive": "e9be0bd8a53e601661396461f0e58ca497a5e0dd5c19381623e2d29e6a690521",
        "parametric": "6f34e9ec7da9b2076ae6ec14ecc768fbc1a6663a673a6005a0c7cb74f791a53a",
    },
    "2": {
        "finite": "b1b18f38b5b4efa7b994eb678f8efd60795274b964a9ba2688cd7933ce60cda4",
        "inductive": "13761507eac9bf4e8d49722c0b31c84d10d39ff8f0f885d9a51d8685f8e3db31",
        "parametric": "0568d2a84fcfdaaa6a3116fec63d9cb3538cd7296c7bd12b55691afdd829c278",
    },
    "3": {
        "finite": "abd7f37e5383a7cd33e425d508a73b18bc50ed3c3ff9d80714d7f1dfd4c0bb01",
        "inductive": "9c8b77729781659d85c0923d68610afbfae94ed3f2d1208e2d6ebf45c8b39fec",
        "parametric": "7adac04a81e93e02f5731c4bf114583f9c59a34c87774e5d4b6744e0a8f74aaa",
    },
    "4": {
        "finite": "9474103bfcafaaa96492a7f5edaa2ad9dd591c9cb493488dea028a4aa04e3680",
        "inductive": "856c91790996342ffd92fd8601db2f10a0bad44d9e9ffdc5b322b098a36995c6",
        "parametric": "bca4a211946f8a5f41d7a7a00c7998c92f6e436dec9c5dc37cc9c5eb42882d37",
    },
    "5": {
        "finite": "94cbe5b03e1e467a18530f2bd19e3b0d500d3915657e1eeca0a94d5d0103d908",
        "inductive": "015daadc73fc6b0a941b37bf4cf2294ffe0dfd21f3ab5471349ff1eeef7dc9d5",
        "parametric": "96ab8ad7c61fa9c0ff7bb10ab7c478b6489f7d535a50f2b7fe8dcf2a15a81ceb",
    },
}


@dataclass(frozen=True)
class Disclosed:
    seal: str
    manifest: bytes
    key: bytes
    files: list[dict[str, bytes]]


def restore(root: Path, answers: Path, track: str, seal: str, published: str) -> Disclosed:
    # Old stdout and packets never enter the new measurement.
    raw = (root / "capture.json").read_bytes()
    require(digest(raw) == seal, f"{track}: wrong historical capture")
    index = decode(raw)
    manifest = (root / "inputs.json").read_bytes()
    suite = public(manifest, index["inputs_sha256"])
    require(suite["track"] == track and suite["freeze_sha256"] == index["freeze_sha256"]
            == digest((root / "freeze.json").read_bytes()) == published, "wrong track or freeze")
    files = [sources(root / "cases" / c["id"] / "source", c) for c in suite["cases"]]
    key = answers.read_bytes()
    disclose(suite, key)
    return Disclosed(seal, manifest, key, files)


def historical(archive: Path, number: str) -> dict[str, Disclosed]:
    prefix, published = ARCHIVES[number]
    return {track: restore(archive / f"{prefix}-{track}", archive / f"score-{track}" / "answers.json",
                           track, seal, published) for track, seal in SEALED[number].items()}


def rerun(installation: Path, lock: bytes, original: Disclosed, out: Path) -> dict:
    suite = decode(original.manifest)
    # Keep the exact author manifest beside the derived runtime manifest.
    # The freeze reference is the only changed field. The ordinary capture
    # and scoring paths still enforce the full new installation lock.
    out.mkdir(mode=0o700)
    inputs = save(out / "original-inputs.json", original.manifest)
    with TemporaryDirectory(dir=out) as tmp:
        bundle = Path(tmp)
        published = save(bundle / "freeze.json", lock)
        derived = save(bundle / "inputs.json", encode(dict(suite, freeze_sha256=published)))
        for case, files in zip(suite["cases"], original.files, strict=True):
            materialize(bundle / case["id"], case, files)
        seal = capture(installation, bundle, derived, published, out / "capture")
        key = bundle / "answers.json"
        save(key, original.key)
        totals = score(installation, out / "capture", seal, key, out / "score")
    return dict(totals, original_capture_sha256=original.seal, original_inputs_sha256=inputs,
                derived_inputs_sha256=derived, answers_sha256=suite["answers_sha256"])


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("installation", type=Path)
    parser.add_argument("revision")
    parser.add_argument("number", choices=SEALED)
    parser.add_argument("archive", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    installation, archive, out = (p.resolve() for p in (args.installation, args.archive, args.out))
    require(not out.is_relative_to(archive) and not out.is_relative_to(installation),
            "use a separate output directory")
    tracks = historical(archive, args.number)
    out.mkdir(mode=0o700)
    published = freeze(installation, args.revision, out / "freeze.json")
    lock = (out / "freeze.json").read_bytes()
    require(digest(lock) == published, "changed regression freeze")
    results = {name: rerun(installation, lock, data, out / name) for name, data in tracks.items()}
    summary = dict(mode="disclosed_regression", blind_credit=0, round=args.number,
                   freeze_sha256=published, tracks=results)
    save(out / "regression.json", encode(summary))
    print(json.dumps(summary, indent=2))
    return int(any(t["matched"] != t["cases"] for t in results.values()))


if __name__ == "__main__":
    raise SystemExit(main())
