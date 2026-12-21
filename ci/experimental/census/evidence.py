"""Bind each downloaded shard to its assignment and workflow attempt."""

from __future__ import annotations

from pathlib import Path
import re

from combine import MEASURES, combine, decode, encode, summarize
from partition import Population, require, sha256


def plan(group: Population, expected: dict, count: int) -> dict:
    return {"header_sha256": sha256(encode(expected)), "slots": group.slots(count)}


def prefix(run: str, attempt: str, assignment: dict) -> str:
    require(all(re.fullmatch("[1-9][0-9]*", value) for value in (run, attempt)), "invalid workflow attempt")
    return f"census-{run}-{attempt}-{sha256(encode(assignment))}-"


def collect(incoming: Path, group: Population, expected: dict, count: int,
            run: str, attempt: str) -> tuple[dict, dict]:
    assignment = plan(group, expected, count)
    start = prefix(run, attempt, assignment)
    parts, receipts = {}, {}
    for folder in incoming.iterdir():
        match = re.fullmatch(re.escape(start) + r"(0|[1-9][0-9]*)-([0-9a-f]{64})", folder.name)
        require(match and not folder.is_symlink() and folder.is_dir(), "foreign census artifact")
        slot = int(match[1])
        require(slot in range(count) and slot not in parts, "unexpected or repeated census slot")
        path = folder / "inventory.json"
        require(list(folder.iterdir()) == [path] and not path.is_symlink() and path.is_file(),
                "unexpected census artifact contents")
        data = path.read_bytes()
        require(sha256(data) == match[2], "census artifact digest mismatch")
        parts[slot] = decode(data)
        receipts[str(slot)] = folder.name
    return combine(group, expected, count, parts), receipts


def add_marginals(summary: dict) -> None:
    """The pinned producer emits inclusive estimates. Compare membership within one snapshot."""
    for totals in summary.values():
        base = totals["exact"]["b0"]
        require(not base["unknown"], "incomplete B0 classification")
        eligible = set(map(tuple, base["matches"]))
        for scenario in totals["opportunities"].values():
            matches = set(map(tuple, scenario["matches"]))
            require(not scenario["unknown"] and eligible <= matches, "expected inclusive B0 opportunity")
            scenario["additional_over_b0"] = sorted(matches - eligible)


def tables(summary: dict, catalog: dict, harmless: set[str], producer_revision: str) -> bytes:
    lines = ["# Experimental fragment census", "", "Static eligibility does not establish certification."]
    if producer_revision:
        lines += ["", f"Producer commit {producer_revision}",
                  "", "Estimates include B0. Additional matches are measured against exact B0.",
                  "Scenarios overlap. Their counts cannot be added.",
                  "", "The producer treats the following blockers as harmless.",
                  "", "    " + ", ".join(sorted(harmless))]
    for snapshot, totals in sorted(summary.items()):
        lines += ["", f"## {snapshot} ({totals['count']})"]
        for field, label in zip(MEASURES, ("Exact eligibility", "Estimated opportunities"), strict=True):
            lines += ["", f"### {label}", ""]
            if not totals[field]:
                lines += ["No measures supplied."]
                continue
            if field == "opportunities" and producer_revision:
                lines += ["| Extension set | Estimated total | Additional over B0 |", "| --- | ---: | ---: |"]
                for name, counts in sorted(totals[field].items()):
                    lines.append(f"| {name} | {counts['true']} | {len(counts['additional_over_b0'])} |")
                continue
            lines += ["| Measure | Match | No match | Unknown |", "| --- | ---: | ---: | ---: |"]
            for name, counts in sorted(totals[field].items()):
                lines.append(f"| {name} | {counts['true']} | {counts['false']} | {counts['unknown']} |")
        lines += ["", "### Overlapping blockers", "", "| Blocker | Count |", "| --- | ---: |"]
        for name, count in sorted(totals["blockers"].items(), key=lambda pair: (-pair[1], pair[0])):
            lines.append(f"| {name} | {count} |")
        lines += ["", "| Exact blocker set | Count |", "| --- | ---: |"]
        for item in sorted(totals["blocker_sets"], key=lambda item: (-item["count"], item["blockers"])):
            lines.append(f"| {', '.join(item['blockers'])} | {item['count']} |")
    # Literal blocks keep classifier descriptions out of Markdown markup.
    lines += ["", "## Measure and blocker definitions", ""]
    for field in (*MEASURES, "blockers"):
        lines += [f"    {field}.{key}  {text}" for key, text in sorted(catalog[field].items())]
    lines += ["", "## Limits of the analysis", ""]
    lines += ["    " + text for text in catalog["limitations"]]
    return ("\n".join(lines) + "\n").encode()


def publish(output: Path, document: dict, assignment: dict, manifest: dict, receipts: dict,
            *, harmless: set[str] | None = None, producer_revision: str = "") -> None:
    require(sha256(encode(manifest)) == document["classifier_sha256"], "wrong classifier manifest")
    summary = summarize(document)
    if producer_revision:
        require(re.fullmatch("[0-9a-f]{40}", producer_revision) and harmless
                and harmless <= document["catalog"]["blockers"].keys(), "invalid producer metadata")
        add_marginals(summary)
    files = {"inventory.json": encode(document), "summary.json": encode(summary),
             "plan.json": encode(assignment), "classifier.json": encode(manifest),
             "receipts.json": encode(receipts),
             "report.md": tables(summary, document["catalog"], harmless or set(), producer_revision)}
    output.mkdir()
    for name, data in files.items():
        (output / name).write_bytes(data)
    sums = "".join(f"{sha256(data)}  {name}\n" for name, data in sorted(files.items()))
    (output / "SHA256SUMS").write_text(sums, encoding="ascii")
