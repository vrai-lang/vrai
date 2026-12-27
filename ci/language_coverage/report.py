"""Offline rendering. Only reviewed inventory edits change the denominator."""
from collections import Counter
from pathlib import Path
import re
import sys

from cases import CASES, HERE
from inventory import inventory, require, symbols
from validate import TARGET, read_evidence, evaluate

REPORT = Path("docs/research/language-coverage.md")
STATEMENT = "../../formal/experimental/f0/frontend/statement_v11/"
WITNESSES = {
    "option.present": "0 → 1 → 0 yields Some(0), Some(1). Jumping to 2 yields None.",
    "step.change": "0 → 1 → 0 satisfies the step equation in both directions. 0 → 2 breaks it on a changing edge.",
    "constraint.edge": "Counting through 1 still checks excluded successor 2. Admitting 2 makes 3 the excluded successor and breaks wider.",
    "fair.property": "The toggle is always enabled. Weak fairness excludes stuttering at 0 forever. Removing the assumption admits that run.",
    "branch.recover": "Every site can reach Serving. Making StandbySync a sink strands the path from PrimaryDown even though direct service remains possible.",
    "chance.retry": "Each retry can deliver. Infinite misses have probability zero. A scheduler allowed to refuse can stay undelivered forever.",
    "fair.moves": "Fair toggling leaves both 0 and 1 infinitely often. Fair jumps between 0 and 2 never leave 1 because they never visit it.",
}


def render(data):
    rows = inventory()
    outcomes = evaluate(data)
    require(CASES.keys() <= rows.keys(), "missing exercise")
    lines = [
        "# Language coverage of the experimental source checker",
        "",
        f"**Provisional pilot on {data['date']} at [`{data['revision'][:9]}`](https://github.com/vrai-lang/vrai/tree/{data['revision']}).** "
        "Reviews of the measured revision and harness are pending. No current coverage or proof credit.",
        "",
        "Each checked cell requires both a complete proof and a checked counterexample to the same duty. "
        "Counts describe fixed examples only. Each link below opens the pair and its first blocker.",
        "",
        "| Set | Area | Checked / catalogued | Unsupported | Partial | Resource | Unknown | Untested | Examples |",
        "|---|---|---:|---:|---:|---:|---:|---:|---|",
    ]
    areas = sorted({a for a, _, _ in rows.values()} - {"Excluded", "Flagged", "Interactions"})
    for area in areas + ["Flagged", "Interactions"]:
        group = {"Interactions": "Combinations", "Flagged": "Extensions"}.get(area, "Core")
        keys = [key for key, (a, _, _) in rows.items() if area == a]
        counts = Counter(outcomes[k][0] if k in outcomes else "untested" for k in keys)
        examples = ", ".join(f"[{k}](#{k.replace('.', '')}) ({outcomes[k][0]})" for k in keys if k in outcomes)
        lines.append(f"| {group} | {area} | {counts['checked']} / {len(keys)} | {counts['unsupported']} | "
                     f"{counts['partial']} | {counts['resource']} | {counts['unknown']} | {counts['untested']} | {examples} |")
    exclusions = sum(a == "Excluded" for a, _, _ in rows.values())
    lines.extend([
        "",
        "## Inventory v1",
        "",
        f"All {len(list(symbols()))} extracted symbols mapped, 0 unclassified within the scan. "
        f"{exclusions} crosswalk entries are excluded (internal representations, test plumbing or grouping nodes). "
        "Every [catalog](../../ci/language_coverage/catalog.tsv) entry outside the seven pairs and exclusions is untested. "
        "Lowering-only forms and combinations remain a partial inventory. No language-wide percentage.",
        "",
        "See the [method and exclusions](../../ci/language_coverage/README.md) and "
        "[compact evidence](../../ci/language_coverage/evidence.json). "
        "The examples vary context, with source declarations only. No Pipeline, discovery, scale, every-size or "
        "fixed-corpus credit. The [fragment census](https://github.com/vrai-lang/vrai/issues/606) measures eligibility separately.",
        "",
        "## Paired requests",
        "",
        "The Rust columns show default and experimental lowering, then the ordinary checker. "
        "The last column names the experimental certificate engine and any exclusions. "
        "A projection leaves the row open. Witnesses below describe source dependence, not translation proofs.",
    ])
    for key, pair in data["cases"].items():
        status, cause = outcomes[key]
        name = TARGET[key][1]
        lines.extend(["", "### " + key, "", f"**{status}**. {rows[key][1]} (`State::{name}`). {cause}",
                      "", WITNESSES[key], "",
                      "| Source | Rust default / experimental | Ordinary | f0 |",
                      "|---|---|---|---|"])
        for case in pair:
            _, _, entry, _, model = case["command"]
            r = case["answer"][1]["result"]
            engine = r.get("engine", "no certificate")
            claim = r.get("receipt", {}).get("statement")
            if claim:
                engine += f" [`{claim}`]({STATEMENT}{claim.split('.')[0]}.lean)"
            scope = r.get("scope") or {}
            for kind, items in scope.items():
                if items:
                    label = "under" if kind == "constraints" else kind
                    engine += " · " + label + " " + ", ".join(f"`{n}@{p}`" for n, p in items)
            lower = " / ".join("yes" if x is None else "no" for x in case["lowered"])
            ordinary = case["stock"][1]["outcome"]["kind"]
            text = Path(entry).read_text()
            start = re.search(rf"^model {model} ", text, re.M).start()
            line = text[:start].count("\n") + 1
            lines.append(f"| [`{model}`](../../{entry}#L{line}) | {lower} | {ordinary} | {r['status']} · {engine} |")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    body = render(read_evidence())
    if sys.argv[1:] == ["write"]:
        REPORT.write_text(body)
    else:
        require(REPORT.read_text() == body, "regenerate language-coverage.md")
