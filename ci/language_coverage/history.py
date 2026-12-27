"""Offline history. Promotion of a reviewed reference is a manual PR."""
from collections import Counter, defaultdict
from datetime import date
import json
import re

from cases import HERE
from inventory import require
from run import digest
from validate import ALL, REVISION, evaluate, outcome, read_evidence, unique


def snapshot():
    lock = json.loads((HERE / "snapshot.lock").read_text(), object_pairs_hook=unique)
    path = HERE / "snapshot.json"
    require(digest(path) == lock["sha256"], "stale or swapped snapshot")
    data = json.loads(path.read_text(), object_pairs_hook=unique)
    require(data["run"] == lock["run"] and data["revision"] == lock["revision"], "wrong snapshot")
    return data


def previous():
    ref = json.loads((HERE / "previous.json").read_text(), object_pairs_hook=unique)
    date.fromisoformat(ref["date"])
    require(re.fullmatch("[0-9a-f]{40}", ref["revision"]), "invalid reference")
    statuses = ref["statuses"]
    require(statuses and set(statuses.values()) <= {
        "untested", "checked", "partial", "unsupported", "resource", "unknown"}, "invalid statuses")
    if ref["review"] is None:
        pilot = read_evidence()
        require(ref["revision"] == REVISION and ref["date"] == pilot["date"], "wrong pilot")
        require({k: v for k, v in statuses.items() if v != "untested"} ==
                {k: v[0] for k, v in evaluate(pilot).items()}, "pilot mismatch")
    else:
        require(re.fullmatch(r"https://github.com/vrai-lang/vrai/pull/[0-9]+", ref["review"]),
                "link the review of the reference")
    return ref


def comparison(old, new):
    common = old.keys() & new.keys()
    changed = {k: f"{old[k]} → {new[k]}" for k in sorted(common) if old[k] != new[k]}
    return dict(added=sorted(new.keys() - old.keys()), retired=sorted(old.keys() - new.keys()),
                transitions=changed, unchanged=len(common) - len(changed),
                regressions=[k for k in changed if old[k] == "checked"])


def gaps(data):
    """Count requests, not occurrences or model names, and keep co-blockers."""
    requests = defaultdict(set)
    for key, pair in data["cases"].items():
        for index, (case, (entry, model)) in enumerate(zip(pair, ALL[key], strict=True)):
            status, cause = outcome(key, case, entry, model, index == 1)
            if status == "checked":
                continue
            request = (entry, model)
            requests[cause].add(request)
            scope = case["answer"][1]["result"].get("scope") or {}
            for name, _ in scope.get("omitted", []):
                if name != "expect":
                    requests[f"Omitted {name}"].add(request)
    return requests


def catalog_statuses(rows, outcomes):
    return {k: outcomes[k][0] if k in outcomes else "untested"
                for k, (area, _, _) in rows.items() if area != "Excluded"}


def history_lines(data, rows, outcomes):
    prior = previous()
    diff = comparison(prior["statuses"], catalog_statuses(rows, outcomes))
    reference = f"{prior['date']} at `{prior['revision'][:9]}`"
    label = (f"Last reviewed reference [{reference}]({prior['review']})." if prior["review"] else
             f"No cleared reference yet. Comparison uses the provisional pilot of {reference}.")
    yield "## Changes on common IDs"
    yield ""
    yield label + " Both observations are historical. Neither establishes coverage of a later head."
    yield ""
    yield f"{diff['unchanged']} unchanged. Added IDs " + (", ".join(diff["added"]) or "none") + "."
    yield "Retired IDs " + (", ".join(diff["retired"]) or "none") + "."
    yield "Lost checked pairs " + (", ".join(diff["regressions"]) or "none") + "."
    yield ""
    for change, n in sorted(Counter(diff["transitions"].values()).items()):
        keys = [k for k, value in diff["transitions"].items() if value == change]
        yield f"- {change} ({n}) · " + ", ".join(keys)
    yield ""
    yield "## Open requests by cause"
    yield ""
    yield ("Each request is one entry and model with one target. Counts overlap. "
           "Omissions describe additional open settings, so the rows cannot be summed.")
    yield ""
    yield "| Cause or exclusion | Requests | Models | Also blocked by (shared requests) |"
    yield "|---|---:|---|---|"
    blockers = gaps(data)
    for cause, requests in sorted(blockers.items(), key=lambda item: (-len(item[1]), item[0])):
        overlap = [f"{other} ({len(requests & others)})" for other, others in blockers.items()
                   if cause != other and requests & others]
        models = ", ".join(f"`{model}`" for _, model in sorted(requests))
        yield f"| {cause} | {len(requests)} | {models} | {', '.join(overlap) or 'None'} |"
    yield ""
