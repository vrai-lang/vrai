"""Read the 108 retained development probes without invoking the driver."""

from collections import Counter
import csv
from pathlib import Path
import re
import sys

from blind_evidence import request, verify_proof
from challenge.freeze import ACCEPTED, DRIVER, sha
from challenge.trial import source_entry
from driver import decode, digest, encode, require
from driver_report import report_for


def reading(root: Path, key: str, probe: dict, tools: dict) -> tuple[str, str, int]:
    work = root / key
    record = decode((work / "record.json").read_bytes())
    path = work / "source" / (key + ".spock")
    entry = source_entry(path)
    stdout = (work / "stdout").read_bytes()
    require(record["command"][1:] == ["check", str(path), "--model", "sample",
            "--experimental-certify", "--family", "Actor"] and sha(path) == probe["sha256"]
            and digest(stdout) == record["stdout"] and sha(work / "stderr") == record["stderr"],
            f"changed capture {key}")
    code = record["exit"]
    row = report_for(stdout, code, entry, "sample", "auto")
    if code == 150:
        phase = re.search(r"(\w+) exit \d+", row["error"])
        detail = phase.group() if phase else row["error"]
        return "evidence_failure", detail, code
    report = row["evidence"]
    # Every survey source has one file and no imports. Do not read the
    # expected entry or graph back from the report being checked.
    graph = digest(encode([entry, {entry: path.read_text()}, []]))
    require(report["identity"]["graph"] == graph and
            report["domain"] == {"positive_atoms": {"carrier": "Actor"}}, f"wrong graph or domain {key}")
    conclusion = report["conclusion"]
    if code == 15:
        detail = conclusion.get("reason") or conclusion["obligation"].split(" n : Nat")[0]
        return conclusion["status"], detail, code
    packet = work / "packet.json"
    require(code == 0 and sha(packet) == report["receipt"] and report["identity"]["tools"] == tools,
            f"wrong proof receipt {key}")
    pair = decode(packet.read_bytes())
    q = request(row, pair["request"]["surface"], dict(entry=entry, model="sample", carrier="Actor"))
    require(pair == dict(request=q, artifact=row["artifact"]), f"wrong packet {key}")
    verify_proof(row, q, production=True)
    return "certified-" + row["verification"][-1]["backing"], row["artifact"]["required_endpoint"], code


def main(root: Path) -> None:
    for name, pin in (
        ("manifest.json", "28dcc1d33ef82ef9d9e9f4b51c856c205d4ebb640ec6261d08f6046401e0672e"),
        ("results.tsv", "bd59f1d26f3c93d7f4758794822354ee41b27d8833e714f61009e38030643831"),
        ("tools.json", "0b5f00340fc4e27abd1d06e5d9923183787e241a0e2537a5ae50e2f8153e680d"),
    ):
        require(sha(root / name) == pin, f"changed {name}")
    installation = decode((root / "tools.json").read_bytes())["production"]
    require(installation["revision"] == DRIVER and installation["tools"] == ACCEPTED, "different driver")
    cases = decode((root / "manifest.json").read_bytes())
    with (root / "results.tsv").open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    require([r["case"] for r in rows] == list(cases) and len(cases) == 108, "incomplete survey")
    table = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    table.writerow(["probe", "boundary", "exit", "first_reading", "validated", "detail", "source_sha256"])
    counts = Counter()
    for row in rows:
        key = row["case"]
        probe = cases[key]
        status, detail, code = reading(root, key, probe, installation["tools"])
        require(code == int(row["exit"]) and (row["observed"] == status or
                (key, row["observed"], status) == ("spec", "unvalidated", "unsupported")),
                f"unexpected change {key}")
        table.writerow([key, probe["stage"], code, row["observed"], status, detail, probe["sha256"]])
        counts[status] += 1
    print(counts, file=sys.stderr)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
