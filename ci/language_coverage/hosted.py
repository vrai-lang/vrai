"""One hosted job, one checkout and one CLI library for all selected pairs."""
import json
from math import ceil
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

from cases import BIN, DUMPS, HERE
from expansion import CANDIDATES, PAIRS, files
from inventory import inventory, require
from run import digest
from validate import ALL, evaluate, unique


def affected(changed):
    graph = {key: {p for entry, _ in pair for p in files(entry)} for key, pair in ALL.items()}
    # The candidate checks reuse the middle suite's receipt validator.
    if str(PAIRS / "middle/receipt_checks.py") in changed:
        return list(ALL)
    borrowed = {p for paths in graph.values() for p in paths if p.startswith(str(PAIRS) + "/")}
    touched = {p for p in changed if p.startswith(str(HERE) + "/") or p in borrowed}
    # A collector, validator or policy edit can affect every request.
    # Evidence, prose and the fast checks alone have no runtime consumers.
    offline = {"sources.sha256", "catalog.tsv", "version.txt", "README.md", "test_matrix.py",
               "report.py", "history.py", ".gitignore",
               "evidence.json", "evidence.sha256", "snapshot.json", "snapshot.lock", "previous.json"}
    shared = touched - set().union(*graph.values()) - {str(HERE / name) for name in offline}
    return [key for key, paths in graph.items() if shared or touched & paths]


def changed_inputs(base: str, *roots: Path, revision: str = "HEAD") -> list[str]:
    require(len(base) == 40 and set(base) <= set("0123456789abcdef"), "missing base commit")
    names = subprocess.check_output(["git", "--no-replace-objects", "diff", "--no-renames", "--name-only", "-z",
                                     base, revision, "--", *roots])
    return names.decode().split("\0")[:-1]


def selection():
    if os.environ["GITHUB_EVENT_NAME"] == "workflow_dispatch":
        return list(ALL)
    return affected(changed_inputs(os.environ["BASE"], HERE, PAIRS))


def supplemental(arguments: list[str]) -> None:
    """Experimental paired collectors, independent of the default raw comparison."""
    import argparse
    from supplemental import registration

    parser = argparse.ArgumentParser(description=supplemental.__doc__, allow_abbrev=False)
    commands = parser.add_subparsers(dest="action", required=True)
    choose = commands.add_parser("select", allow_abbrev=False)
    collect = commands.add_parser("run", allow_abbrev=False)
    collect.add_argument("revision")
    collect.add_argument("output", type=Path, help="fresh packet directory outside the checkout")
    verify = commands.add_parser("verify", allow_abbrev=False)
    verify.add_argument("revision")
    registration.packet_arguments(verify, required=False)
    for command in (choose, collect, verify):
        command.add_argument("--base", help="select changes from this full Git revision to HEAD")
        command.add_argument("changed", nargs="*", help="changed repository-relative paths (default all)")
    args = parser.parse_args(arguments)
    try:
        changed = args.changed or None
        if args.base is not None:
            require(not args.changed, "supply changed inputs or --base")
            require(Path(".git").exists(), "--base requires a Git checkout")
            revision = "HEAD"
            if args.action != "select":
                registration.checkout(args.revision)
                revision = args.revision
            # Use the same dependency rules as explicit paths, including
            # producers' runtime inputs outside the matrix directories.
            changed = changed_inputs(args.base, revision=revision)
        selected = registration.select(changed)
        catalog = inventory()
        require(all(key in catalog and catalog[key][0] != "Excluded" for key in selected),
                "missing supplemental exercise")
        if args.action == "select":
            result = {key: item.describe() for key, item in selected.items()}
        else:
            require(selected, "no supplemental exercises selected")
            if args.action == "run":
                paths = registration.collect(selected, args.revision, args.output)
            else:
                paths = registration.packet_paths(args)
            result = registration.validate_selected(selected, args.revision, paths)
            if args.action == "verify" and args.base is not None:
                registration.checkout(args.revision)
        output = json.dumps(result, indent=2, allow_nan=False, ensure_ascii=False)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        parser.error(f"invalid supplemental collection: {error}")
    except (KeyError, TypeError, IndexError, AttributeError, AssertionError, RecursionError):
        parser.error("malformed supplemental collection or invalid receipt")
    print(output)


def check_selected_candidates(selected, cases):
    from test_candidates import controls

    if CANDIDATES.keys() & set(selected):
        controls(cases)


def run():
    from history import catalog_statuses, comparison, previous

    selected = json.loads(os.environ["SELECTED"])
    require(selected and selected == selection(), "stale selection")
    head = subprocess.check_output(["git", "--no-replace-objects", "rev-parse", "HEAD"], text=True).strip()
    require(head == os.environ["GITHUB_SHA"], "wrong checkout")
    for source, dest in (("spock", BIN), ("surface_ast_dump", DUMPS[0])):
        Path(dest).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(Path(os.environ["F0"]) / source, dest)
    subprocess.run([sys.executable, "-B", HERE / "run.py", head, *selected], check=True)
    raw = HERE / "raw.json"
    data = json.loads(raw.read_text(), object_pairs_hook=unique)
    results = evaluate(data, head, selected)
    check_selected_candidates(selected, data["cases"])
    require(data["measurement"]["runner"] == os.environ["GITHUB_RUN_ID"], "wrong run")
    # The offline PR gate checks the old pilot against its fixtures. This
    # job must still collect new evidence when those fixtures have changed.
    prior = previous(check_pilot=False)
    full = set(selected) == ALL.keys()
    if full:
        diff = comparison(prior["statuses"], catalog_statuses(inventory(), results))
    else:
        old = {k: v for k, v in prior["statuses"].items() if k in selected}
        diff = comparison(old, {k: v[0] for k, v in results.items()})
    elapsed = time.time() - int(os.environ["STARTED"])
    cost = dict(data["measurement"], job_seconds=round(elapsed, 2), runner_minutes=ceil(elapsed / 60))
    summary = dict(revision=head, run=data["run"], sha256=digest(raw), selected=selected,
                   full=full, diagnostic=True, cost=cost, results=results,
                   comparison=diff, reviewed_reference=prior["review"])
    (HERE / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as stream:
        print(f"Diagnostic only at {head}. {len(selected)} pairs. "
              f"{elapsed:.1f} s through validation, {cost['runner_minutes']} rounded runner minutes, "
              f"{cost['peak_child_kib']} KiB peak child RSS.", file=stream)
        for key, (status, reason) in results.items():
            print(f"- {key} · {status} · {reason}", file=stream)
        if diff["regressions"]:
            print("Lost checked pairs", ", ".join(diff["regressions"]), file=stream)
    if prior["review"]:
        require(not diff["regressions"], "regression against reviewed snapshot")


if __name__ == "__main__":
    if sys.argv[1:] == ["select"]:
        rows = inventory()
        require(ALL.keys() <= rows.keys() and all(rows[k][0] != "Excluded" for k in ALL), "missing exercise")
        selected = selection()
        with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
            print("rows=" + json.dumps(selected), file=stream)
    elif sys.argv[1:] == ["run"]:
        run()
    elif sys.argv[1:2] == ["experimental-supplemental"]:
        supplemental(sys.argv[2:])
    else:
        raise SystemExit("expected select or run")
