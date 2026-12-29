"""Offline rendering. Only reviewed inventory edits change the denominator."""
from collections import Counter
from pathlib import Path
import sys

from cases import HERE
from expansion import CANDIDATES
from measured import EXERCISES
from history import history_lines, snapshot
from inventory import inventory, require, symbols
from validate import ALL, TARGET, evaluate, snapshot_cases, source_expression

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
    "PastFormula.WeakPreviously": "Weak previous holds initially because there is no predecessor. On the normal path every predecessor is safe. On the bypass path 0 → 3 → 3, the stutter gives the second 3 an unsafe predecessor.",
}


def source_line(entry: str, model: str) -> int:
    # Spock generates <model>_laws from the written model. Prefer an exact
    # declaration even when a written name itself ends in _laws.
    names = [model]
    if model.endswith("_laws"):
        names.append(model.removesuffix("_laws"))
    lines = Path(entry).read_text().splitlines()
    for name in names:
        for number, line in enumerate(lines, 1):
            if line.startswith(f"model {name} "):
                return number
    raise ValueError(f"missing model declaration for {model} in {entry}")


def render(data):
    rows = inventory()
    outcomes = evaluate(data, data["revision"], snapshot_cases(data))
    require(ALL.keys() <= rows.keys() and all(rows[key][0] != "Excluded" for key in ALL), "missing exercise")
    metrics = data["measurement"]
    run = "Boat" if metrics["runner"] == "local" else "Hosted"
    groups = {"Interactions": "Combinations", "Flagged": "Extensions"}
    sets = {}
    for key, (area, _, _) in rows.items():
        if area != "Excluded":
            sets.setdefault(groups.get(area, "Core"), []).append(key)
    totals = [f"{group} {sum(k in outcomes and outcomes[k][0] == 'checked' for k in keys)}/{len(keys)}"
              for group, keys in sorted(sets.items())]
    lines = [
        "# Language coverage of the experimental source checker",
        "",
        f"**Provisional {run} diagnostics on {data['date']} at [`{data['revision'][:9]}`](https://github.com/vrai-lang/vrai/tree/{data['revision']}).** "
        "Reviews of the measured revision and harness are pending. No current coverage or proof credit.",
        "",
        "Checked / catalogued by set · " + " · ".join(totals) + ".",
        "",
        "Each checked cell requires both a complete proof and a checked counterexample to the same duty. "
        "Counts describe fixed examples only. Each link below opens the pair and its first blocker.",
        "",
        "| Set | Area | Checked / catalogued | Unsupported | Partial | Resource | Unknown | Untested | Examples |",
        "|---|---|---:|---:|---:|---:|---:|---:|---|",
    ]
    areas = sorted({a for a, _, _ in rows.values()} - {"Excluded", "Flagged", "Interactions"})
    for area in areas + ["Flagged", "Interactions"]:
        group = groups.get(area, "Core")
        keys = [key for key, (a, _, _) in rows.items() if area == a]
        counts = Counter(outcomes[k][0] if k in outcomes else "untested" for k in keys)
        examples = ", ".join(f"[{k}](#{k.lower().replace('.', '')}) ({outcomes[k][0]})" for k in keys if k in outcomes)
        lines.append(f"| {group} | {area} | {counts['checked']} / {len(keys)} | {counts['unsupported']} | "
                     f"{counts['partial']} | {counts['resource']} | {counts['unknown']} | {counts['untested']} | {examples} |")
    exclusions = sum(a == "Excluded" for a, _, _ in rows.values())
    lines.extend([
        "",
        *history_lines(data, rows, outcomes),
        f"## Inventory v{(HERE / 'version.txt').read_text().split()[0]}",
        "",
        f"All {len(list(symbols()))} extracted symbols mapped, 0 unclassified within the scan. "
        f"{exclusions} crosswalk entries are excluded (internal representations, test plumbing or grouping nodes). "
        "Every [catalog](../../ci/language_coverage/catalog.tsv) entry outside the measured pairs and exclusions is untested. "
        "Lowering-only forms and combinations remain a partial inventory. No language-wide percentage.",
        "",
        "See the [method and exclusions](../../ci/language_coverage/README.md) and "
        "[compact evidence](../../ci/language_coverage/snapshot.json). "
        "The examples vary context with source declarations only. These checks give no credit for Pipeline, "
        "the fixed 294, blind or large instances, scale, every-size families or invariant discovery. The [fragment census](https://github.com/vrai-lang/vrai/issues/606) measures eligibility separately.",
        "",
        f"{run} collection took {metrics['wall_seconds']:.1f} seconds after the Rust builds. "
        f"Peak child RSS was {metrics['peak_child_kib'] / 1024:.1f} MiB. "
        "The hosted job reports its own runner minutes. No forecast from this observation.",
        "",
        "## Paired requests",
        "",
        "The Rust columns show default and experimental lowering, then the ordinary checker. "
        "The last column names the experimental certificate engine and any exclusions. "
        "A projection leaves the row open. Witnesses below describe source dependence, not translation proofs.",
    ])
    for key, pair in data["cases"].items():
        status, cause = outcomes[key]
        if key in CANDIDATES:
            duty, witness = CANDIDATES[key].duty, CANDIDATES[key].witness
        else:
            duty = source_expression(TARGET[key][1])
            witness = WITNESSES[key] if key in WITNESSES else EXERCISES[key][2]
        lines.extend(["", "### " + key, "", f"**{status}**. {rows[key][1]} (`{duty}`). {cause}",
                      "", witness, "",
                      "| Source | Rust default / experimental | Ordinary | f0 |",
                      "|---|---|---|---|"])
        for case in pair:
            _, _, entry, _, model = case["command"]
            r = case["answer"][1]["result"]
            engine = r.get("engine", "stateless" if "assumptions" in r else "no certificate")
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
            line = source_line(entry, model)
            lines.append(f"| [`{model}`](../../{entry}#L{line}) | {lower} | {ordinary} | {r['status']} · {engine} |")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    body = render(snapshot())
    if sys.argv[1:] == ["write"]:
        REPORT.write_text(body)
    else:
        require(REPORT.read_text() == body, "regenerate language-coverage.md")
