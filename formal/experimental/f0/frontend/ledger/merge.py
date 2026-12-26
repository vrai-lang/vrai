"""Join the ledgers of the three proof lanes, the start-free loads and the CLI into one row for each of the 294 identities.

    python3 -B merge.py write    refresh the ledger: write coverage.tsv, general.tsv and general_history.tsv
    python3 -B merge.py check    what a pull request runs: coverage.tsv is up to date and general.tsv holds together
    python3 -B merge.py verify   fail unless a refresh would write the same, without writing
    python3 -B merge.py due      the counted requests that are to be run again

The headline, the automatic general Full proofs, is counted by general.py from the origin records of the runs of
general_runs.tsv, and by nothing else. With a run listed there, `write` and `verify` ask GitHub through `gh`. `check`
and `due` read general.tsv and ask nothing.

Nothing is proved here. The rows repeat what each lane's kernel runs established, and name the
lane. Any contradiction between the lanes stops the merge.

A conclusion of the CLI counts only with its result in claims.jsonl, which has to say what corpus.tsv says, pass the
checks of cli/corpus.py and agree with the ordinary check. It cannot be replayed or audited here.

A conclusion that rests on a row of cli/symbolic.tsv, a hint or options written by hand for one model, is marked
`assisted` and is in no automatic total.

How a conclusion was proved is `method`, apart from that. attempts.tsv has a row for each attempt of the CLI that a
run recorded, with what it cost.
"""
import csv
import io
import json
import re
import runpy
import subprocess
import sys
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
FRONTEND = HERE.parent
LEDGER = HERE / "coverage.tsv"
CLAIMS = HERE / "claims.jsonl"
ATTEMPTS = HERE / "attempts.tsv"
GENERAL, GENERAL_RUNS = HERE / "general.tsv", HERE / "general_runs.tsv"
GENERAL_HISTORY = HERE / "general_history.tsv"
ATTEMPT_FIELDS = ("entry model attempt engine route status statement reason omitted constraints pending ordinary "
                  "wall_ms cpu_s peak_mb host_mb proposal_cpu_s replay_cpu_s audit_cpu_s commit assisted").split()
# `general` is kernel-checked induction over arbitrary states whose derivation an audit has shown to list no states, and
# `mixed` is one with a finite subproof for a required duty. No claim of the CLI is judged by such an audit, so none is
# either, and its proof by induction is `unclassified`. General proofs are counted from records alone (general.py).
# `finite` covers a finite part of the model: a replay of states or of a trace.
METHODS = ("general", "mixed", "unclassified", "finite", "-")
OUTCOMES = {"verified-full": "full", "verified-full-constrained": "constrained", "verified-projected": "projected",
            "refuted": "refuted", "assumptions-checked": "assumptions", "assumptions-refuted": "assumptions"}
NO_CONCLUSION = ("unverified", "not-run")
# What a conclusion that is no refutation says, from the least to the most, as `stronger` of check.py orders them.
STRENGTH = {"verified-projected": 1, "verified-full-constrained": 2, "verified-full": 3}
# The table of hints of the CLI, by its place in the repository. A tree without it assists no model.
TABLE = "symbolic.tsv"
TABLE_PATH = f"formal/experimental/f0/frontend/cli/{TABLE}"
CAP = 2000  # states of a closure that may still be replayed
DONE = {"safe", "violation"}
CONCLUDED = {"safe": {"verified-full", "verified-full-constrained", "verified-projected"}, "violation": {"refuted"}}
LANES = ("v11", "v11_cert", "v11_sym")
# What a row of each lane can say. A start-free load is no proof, so `v11_load` is none of these lanes.
ANSWERS = dict(zip(LANES, (DONE | {"loaded", "refused", "resource"}, DONE | {"deferred"}, {"safe"})))
start_free = runpy.run_path(str(FRONTEND / "v11_load/rows.py"))
general = runpy.run_path(str(HERE / "general.py"))
FIELDS = ("entry model outcome scope exclusions constraints states failure proved_by lane_help over_cap v10_agreement "
          "cli method cli_steps cli_refines assisted detail").split()
Key = tuple[str, str]
Row = dict[str, str]


def table(path: str) -> dict[Key, Row]:
    with (FRONTEND / path).open(newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    found = {(r["entry"], r["model"]): r for r in rows}
    if len(found) != len(rows):
        raise SystemExit(f"duplicate identity in {path}")
    return found


# The statements that read more than the reader of `v11` does. `corpus.shaped` holds a claim to the parts of its
# statement. `ComposeStatementV11` reads the normal form of a source with local
# handlers, generic functions or imports, and `AssumeStatementV11` a model without states. The others read a source by
# `prepare`, as `SourceStatementV11` does, however much more they claim of it: `Temporal`, `Refine`, `FairRefine`,
# `Behavior`, `Orbit` and `Ranking`. `LanguageStatementV11` reads more too, but no claim of the CLI names it.
EXTENDS = {"ComposeStatementV11.Claim", "ComposeStatementV11.ImportClaim", "PlacedBehaviorStatementV11.Claim",
           "AssumeStatementV11.Claim"}


def extends_reader(result: dict) -> bool:
    """Whether the claim is by a statement that can conclude where `v11` refuses the source. Against any other, the
    two disagree about what one reader reads."""
    return result.get("receipt", {}).get("statement") in EXTENDS


def listed(text: str) -> set[Key]:
    """The models of the corpus that this text of the table of hints lists."""
    return {(r["entry"], r["model"]) for r in csv.DictReader(io.StringIO(text), delimiter="\t") if r["adds"] == "-"}


def hinted(commit: str) -> set[Key]:
    """The models of the corpus that the table of hints listed at this commit. It is read from git and not from the
    tree, so that a run keeps its mark once the table is gone."""
    git = ["git", "-C", str(HERE)]
    if not re.fullmatch(r"[0-9a-f]{40}", commit) or subprocess.run(
            [*git, "cat-file", "-e", f"{commit}^{{commit}}"], capture_output=True).returncode:
        raise SystemExit(f"the commit that ran is not in this repository: {commit}")
    if not subprocess.check_output([*git, "ls-tree", "--full-tree", "--name-only", commit, "--", TABLE_PATH]):
        return set()
    text = subprocess.check_output([*git, "show", f"{commit}:{TABLE_PATH}"], text=True)
    return listed(text)


def claim(key: Key, run: dict, commit: str, assisting: set[Key]) -> dict:
    """The evidence for a conclusion: the result, what the ordinary check said of it, the commit that ran, and
    whether the table of that commit assisted it."""
    return dict(entry=key[0], model=key[1], commit=commit, assisted=key in assisting, ordinary=run["ordinary"],
                result=run["result"])


def read_claims() -> dict[Key, dict]:
    found = {}
    for line in CLAIMS.read_text().splitlines() if CLAIMS.exists() else []:
        one = json.loads(line)
        key = (one["entry"], one["model"])
        if key in found:
            raise SystemExit(f"two claims for {key}")
        found[key] = one
    return found


def write_claims(claims: dict[Key, dict], order: list[Key]) -> None:
    CLAIMS.write_text("".join(json.dumps(claims[key], sort_keys=True) + "\n" for key in order if key in claims))


def harness() -> dict:
    """cli/corpus.py as a module, for its checks. It reads paths from the command line when it is loaded."""
    kept, sys.argv = sys.argv, ["corpus.py", "-", "-", "1"]
    sys.path.insert(0, str(FRONTEND / "cli"))
    table_in_tree = FRONTEND / "cli" / TABLE
    try:
        # HINTED is what the table of this tree lists, which is nothing once it is gone.
        return runpy.run_path(str(FRONTEND / "cli/corpus.py")) | dict(
            HINTED=listed(table_in_tree.read_text()) if table_in_tree.exists() else set(),
            # The models whose proof of `v11_sym` rests on something written by hand.
            HAND={key for key, target in table("v11_sym/targets.tsv").items()
                  if target["adds"] == "-" and hand_hinted(target)})
    finally:
        sys.argv = kept
        sys.path.remove(str(FRONTEND / "cli"))


def backed(key: Key, row: Row, cli: Row, claim: dict | None, corpus: dict) -> None:
    """Hold a conclusion of the CLI to its evidence, by the checks of cli/corpus.py and against this row."""
    if (cli["status"] not in NO_CONCLUSION) != (claim is not None):
        raise SystemExit(f"a conclusion without its claim, or a claim without a conclusion: {key}")
    if claim is None:
        return
    result, ordinary = claim["result"], claim["ordinary"]
    # The mark is of the run, by `hinted`. It takes history to read that, which a shallow checkout lacks, so here only
    # the table of the tree is held against it: a model that it lists is never automatic.
    assisted = claim.get("assisted")
    if type(assisted) is not bool or (key in corpus["HINTED"] and not assisted):
        raise SystemExit(f"the claim says assisted {assisted!r}, and {TABLE} may list its model: {key}")
    said = dict(zip(corpus["COLUMNS"], map(str, corpus["cells"](key, dict(result=result, ms="-"), "-"))))
    if differ := [c for c in corpus["COLUMNS"] if not c.endswith("_ms") and said[c] != cli[c]]:
        raise SystemExit(f"the claim and corpus.tsv differ in {differ}: {key}")
    # A model with more states than the ordinary check lists has only a symbolic proof to show.
    if not (ordinary.startswith("agrees")
            or ordinary == "symbolic, too large for the ordinary check" and result.get("engine") == "induction"):
        raise SystemExit(f"the ordinary check did not agree, {ordinary!r}: {key}")
    if row["outcome"] == "refused" and not extends_reader(result):
        raise SystemExit(f"v11 refuses what the CLI concludes by {result.get('receipt')}: {key}")
    try:
        corpus["shaped"](result)
        corpus["parity"](key, result, row)
    except (AssertionError, KeyError, TypeError, ValueError) as e:
        raise SystemExit(f"the claim lacks its evidence: {key}: {type(e).__name__} {e}"[:600])


def size(admit: Row, cert: Row, sym: Row, bound: Row) -> str:
    """The number of states, `>n` if only that many were counted, or `-` if nobody counted."""
    for row in (admit, cert, sym):
        if row.get("states", "-") != "-":
            return row["states"]
    past = re.fullmatch(r"large (\d+)", admit["detail"])
    return f">{int(past[1]) - 1}" if past else bound.get("states", "-")


def about_states(key: Key, row: Row, others: list[Row]) -> tuple[Row, dict | None]:
    """A symbolic row as a claim about the states, like those of the other lanes, and the step properties
    that its proof also covers. If there are any the setting is no exclusion there, and `detail` names it. The same
    goes for the requests of `refines`, whose names only the `others` have then."""
    detail = row.get("detail", "")
    covered = re.fullmatch(r"covers (step_properties@(\d+)): (.*)", detail)
    requests = re.fullmatch(r"covers (refines@\d+): (\d+) of (\d+) requests", detail)
    if not covered and not requests:
        if detail not in ("", "-"):
            raise SystemExit(f"v11_sym covers something that this ledger cannot say: {key}")
        return row, None
    if (row["scope"] == "full") != (row["exclusions"] == "-"):
        raise SystemExit(f"scope and exclusions disagree: {key}")
    left = [] if row["exclusions"] == "-" else row["exclusions"].split(",")
    if requests:
        named = next((found for other in others if (found := [x for x in other.get("exclusions", "-").split(",")
                                                              if x.startswith(requests[1] + ":")])), [])
        # A row with an open request keeps the setting as an exclusion of its own.
        if requests[2] != requests[3] or len(named) != int(requests[3]):
            raise SystemExit(f"v11_sym judges requests that no lane omits: {key}")
        left += named
    else:
        left.append(covered[1])
    left.sort(key=lambda x: int(re.search(r"@(\d+)", x)[1]))
    judged = dict(position=int(covered[2]), names=covered[3].split()) if covered else None
    return dict(row, scope="projected", exclusions=",".join(left)), judged


def method_of(result: dict) -> str:
    return {"finite": "finite", "induction": "unclassified"}.get(result.get("engine"), "-")


def hand_hinted(target: Row) -> bool:
    """Whether the proof of `v11_sym` for this model rests on a hint, a template or settings written by hand."""
    return (target["hint"], target["options"], target["each"]) != ("-", "-", "8")


def helped(cert: Row, key: Key, proofs: dict[str, Row], corpus: dict) -> str:
    """The proofs of a row that rest on a setting chosen for that model by name, as `lane:kind`. `v11_cert` takes
    every method from its models.tsv. `default` is one that a single rule would pick too, a trace for a violation and
    states otherwise, and `table` is one that only the table picks. A `kept` row was proved by `states` at
    1ef08dce4, over a cap that the table exempts it from by name."""
    found = []
    if "v11_cert" in proofs:
        method = "states" if cert["method"] == "kept" else cert["method"]
        default = "trace" if cert["outcome"] == "violation" else "states"
        found.append(f"v11_cert:{'default' if method == default else 'table'}")
    if "v11_sym" in proofs and key in corpus["HAND"]:
        found.append("v11_sym:hint")
    return ",".join(found) or "-"


def lane_counts(found: list[Row]) -> str:
    """These rows by what their proofs rest on. A row counts as helped only if every lane that proved it was."""
    by = Counter("neither" if len(r["proved_by"].split("+")) > (0 if r["lane_help"] == "-" else
                                                              len(r["lane_help"].split(",")))
                 else "both" if "," in r["lane_help"] else r["lane_help"] for r in found)
    return (f"with neither kind of help {by['neither']}, only v11_cert by the default method {by['v11_cert:default']}, "
            f"only v11_cert by a method that models.tsv alone picks {by['v11_cert:table']}, "
            f"only hand-hinted v11_sym {by['v11_sym:hint']}, only both {by['both']}")


def matches_result(log: dict, result: dict) -> bool:
    """The same statement can yield two projections. Older logs have no separate list of omissions."""
    if log.get("status") != result["status"] or log.get("statement") != result.get("receipt", {}).get("statement", "-"):
        return False
    if result["status"] == "verified-projected":
        return "omitted" not in log or log["omitted"] == result["scope"]["omitted"]
    return log.get("reason") == result.get("reason", "-")


def attempts_of(key: Key, run: dict, assisted: bool, corpus: dict) -> list[dict]:
    """The rows of attempts.tsv for one result of a run. The one that gave the result comes last, and else they are in
    the order in which they ran. The runner measures wall time, CPU and memory for the whole identity, so only the last
    attempt has them. A run that kept no line for each attempt has one row, of its result,
    and nothing about what else was tried or why."""
    result = run["result"]
    said = dict(zip(corpus["COLUMNS"], map(str, corpus["cells"](key, run, "-"))))
    logged = list(run.get("attempts") or [{}])
    gave = [i for i, log in enumerate(logged) if log and matches_result(log, result)]
    if gave:
        logged.append(logged.pop(gave[-1]))
    rows = []
    for at, log in enumerate(logged, 1):
        row = dict.fromkeys(ATTEMPT_FIELDS, "-") | dict(entry=key[0], model=key[1], attempt=str(at),
                                                        commit=run["commit"])
        if log:
            row |= {name: str(log[name]) for name in ("route", "status", "statement", "reason")}
            row |= {f"{name}_cpu_s": str(log[name]["cpu_s"]) for name in ("proposal", "replay", "audit")}
            row["engine"] = {"symbolic": "induction", "proposed": "induction", "progress": "induction",
                             "assumptions": "-", "-": "-"}.get(log["route"], "finite")
        if at == len(logged):
            row |= {name: said[name] for name in ("status", "reason", "omitted", "constraints", "pending")}
            row |= dict(engine=said["engine"] if said["engine"] != "-" else row["engine"],
                        statement=result.get("receipt", {}).get("statement", "-"), ordinary=run["ordinary"],
                        assisted=TABLE if assisted and result["status"] != "unverified" else "-",
                        wall_ms=said["warm_ms"], cpu_s=str(run.get("cpu_s", "-")),
                        peak_mb=str(run.get("peak_mb", "-")), host_mb=str(run.get("host_mb", "-")))
        rows.append(row)
    return rows


def write_attempts(rows: list[dict]) -> None:
    with ATTEMPTS.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, ATTEMPT_FIELDS, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def read_attempts() -> dict[Key, list[dict]]:
    found: dict[Key, list[dict]] = {}
    with ATTEMPTS.open(newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            found.setdefault((row["entry"], row["model"]), []).append(row)
    return found


def attempted(key: Key, cli: Row, claim: dict | None, rows: list[dict], corpus: dict) -> None:
    """Hold the attempts of one identity to its row of corpus.tsv and its claim. The last one is the result. Another may
    have concluded too, a proof by induction or the finite one, but not with more than the result says."""
    if [row["attempt"] for row in rows] != [str(at) for at in range(1, len(rows) + 1)] or not rows:
        raise SystemExit(f"the attempts are not numbered from one: {key}")
    *earlier, last = rows
    for row in earlier:
        only_last = ("assisted", "ordinary", "wall_ms", "cpu_s", "peak_mb", "host_mb")
        unsettled = row["status"] in NO_CONCLUSION
        if (any(row[c] != "-" for c in only_last) or row["commit"] != last["commit"]
                or (unsettled and row["statement"] != "-")):
            raise SystemExit(f"an earlier attempt has what only the result has, or another commit: {key}")
        # A refutation wins over everything. Else the result says at least as much as any attempt.
        if not unsettled and last["status"] != "refuted" and not (
                STRENGTH.get(row["status"], 4) <= STRENGTH.get(last["status"], 0)):
            raise SystemExit(f"an earlier attempt says more than the result: {key}")
    said = dict(status=cli["status"], reason=cli["reason"], omitted=cli["omitted"], constraints=cli["constraints"],
                pending=cli["pending"], wall_ms=cli["warm_ms"], statement="-", assisted="-")
    if cli["engine"] != "-":
        said["engine"] = cli["engine"]
    if claim:
        said |= dict(statement=claim["result"]["receipt"]["statement"], ordinary=claim["ordinary"],
                     commit=claim["commit"], assisted=TABLE if claim["assisted"] else "-")
    if differ := [column for column, value in said.items() if last[column] != value]:
        raise SystemExit(f"the attempt and the result differ in {differ}: {key}")


def totals(rows: list[Row]) -> Counter:
    """Every identity once, by the outcome of the CLI, how it was proved and whether a hint assisted it."""
    return Counter((OUTCOMES.get(r["cli"], "none"), r["method"], r["assisted"]) for r in rows)


def steps_of(cli: Row) -> str:
    """What the CLI's claim says about the step properties, which the row lists as an exclusion: `holds`, `empty`
    for a setting that lists none, `false:n` or `fault:n` for the slot that fails, and `unsettled` if a state
    fails first. A dash means that the model sets none, or that the claim lists them as omitted."""
    if cli["steps"] == "-":
        return "-"
    failure = json.loads(cli["failure"])
    for kind, name in (("false", "stepPropertyFalse"), ("fault", "stepPropertyFault")):
        if isinstance(failure, dict) and set(failure) == {name}:
            return f"{kind}:{failure[name]['slot']}"
    return "unsettled" if failure else "holds" if json.loads(cli["steps"])["names"] else "empty"


def refines_of(key: Key, cli: Row, exclusions: str) -> str:
    """What the CLI's claim says about the requests of `refines`, all of which the row lists as exclusions: `holds` if it
    judges every one, `start:p.i` or `step:p.i` for the occurrence that fails, and `open` if all are pending.
    A dash means that the model has none, or that the CLI has no conclusion."""
    asked = [int(at) for at in re.findall(r"(?:^|,)refines@(\d+):", exclusions)]
    if not asked or cli["status"] in ("unverified", "not-run"):
        return "-"
    left = [at for at, _, _ in json.loads(cli["pending"])]
    if (left != []) != any(name == "refines" for name, _ in json.loads(cli["omitted"])):
        raise SystemExit(f"the CLI omits refines and has none pending, or the reverse: {key}")
    failure = json.loads(cli["failure"]) or {}
    for kind, name in (("start", "refinementStart"), ("step", "refinementStep")):
        if isinstance(failure, dict) and set(failure) == {name}:
            at = failure[name]
            if at["position"] not in asked or len(left) != len(asked) - 1:
                raise SystemExit(f"the CLI refutes a request that the row does not list: {key}")
            return f"{kind}:{at['position']}.{at['index']}"
    if left and left != asked:
        raise SystemExit(f"the CLI judges some requests and not others, which this ledger cannot say: {key}")
    return "open" if left else "holds"


def merge(key: Key, admit: Row, cert: Row, sym: Row, cli: Row, bound: Row, free: Row, pin: Row,
          claim: dict | None, corpus: dict) -> Row:
    for lane, row in zip(LANES, (admit, cert, sym)):
        if row and row["outcome"] not in ANSWERS[lane]:
            raise SystemExit(f"{lane} cannot say {row['outcome']}: {key}")
    if free:
        start_free["accepted"](free, admit, pin)
    sym, judged = about_states(key, sym, [admit, cert])
    proofs = {lane: row for lane, row in zip(LANES, (admit, cert, sym)) if row.get("outcome") in DONE}
    # A model that `v11` could not read has no scope there. The other lanes have one for every row.
    read = [row for row in (admit, cert, sym) if row and not (row is admit and row["scope"] == "-")]
    for column in ("scope", "exclusions", "constraints"):
        if len({row[column] for row in read}) > 1:
            raise SystemExit(f"{column} differs: {key}")
    # A symbolic proof counts no states and has no failure.
    counted = [row for lane, row in proofs.items() if lane != "v11_sym"]
    for column, rows in (("outcome", list(proofs.values())), ("states", counted), ("failure", counted)):
        if len({row[column] for row in rows}) > 1:
            raise SystemExit(f"two proofs differ in {column}: {key}")
    if any(int(row["audit_roots"]) < 1 for row in proofs.values()):
        raise SystemExit(f"no audited root: {key}")
    first = next(iter(proofs.values()), admit)
    # A start-free load replaces only `resource`. It is not among the proofs, so it can give no verdict.
    outcome = start_free["OUTCOME"] if free and not proofs else first["outcome"]
    states = size(admit, cert, sym, bound)
    steps = steps_of(cli)
    # A source that no lane reads has no settings here, so there is nothing for a claim to be held against.
    if steps != "-" and outcome != "refused" and "step_properties@" not in first["exclusions"]:
        raise SystemExit(f"the CLI covers step properties that no lane omits: {key}")
    if judged and cli["status"] not in ("unverified", "not-run") and (
            steps not in ("holds", "empty") or json.loads(cli["steps"]) != judged):
        raise SystemExit(f"v11_sym proves {judged} and the CLI says {steps} of {cli['steps']}: {key}")
    refines = refines_of(key, cli, first["exclusions"])
    # The outcome is about states. A step, a refinement or a property can fail although every state is safe.
    wider = outcome == "safe" and cli["status"] == "refuted" and (
        steps.startswith(("false:", "fault:")) or refines.startswith(("start:", "step:"))
        or set(json.loads(cli["failure"]) or {}) == {"propertyFalse"})
    # A lane that refuses a source says nothing about it, and the CLI may still conclude, by a statement that reads
    # more (`backed`). No other row without a verdict of a lane takes a conclusion.
    if (cli["status"] not in NO_CONCLUSION and outcome != "refused" and not wider
            and cli["status"] not in CONCLUDED.get(outcome, ())):
        raise SystemExit(f"the CLI says {cli['status']}: {key}")
    # A trace is no closure, and a model that is refused has no states to replay.
    large = states != "-" and int(states.lstrip(">")) + states.startswith(">") > CAP
    over = ("-" if outcome in ("violation", "refused") else "symbolic" if proofs.keys() == {"v11_sym"} else
            "-" if not large else "kept" if proofs else "deferred")
    said = ("v11_load: scope and constraints only, no count of starts" if free else
            cert["detail"] if not proofs and cert else admit["detail"])
    row = dict(entry=key[0], model=key[1], outcome=outcome, scope=first["scope"], exclusions=first["exclusions"],
                constraints=first["constraints"], states=states, failure=first.get("failure", "-"),
                proved_by="+".join(proofs) or "-",
                lane_help=helped(cert, key, proofs, corpus), over_cap=over, v10_agreement=admit["agreement"],
                cli=cli["status"], method=method_of(claim["result"]) if claim else "-", cli_steps=steps, cli_refines=refines, assisted="-", detail="-" if proofs else said)
    backed(key, row, cli, claim, corpus)
    return row | dict(assisted=TABLE) if claim and claim["assisted"] else row


def merged() -> list[Row]:
    admit, cert = table("v11/v11_coverage.tsv"), table("v11_cert/v11_cert_coverage.tsv")
    sym, targets = table("v11_sym/results.tsv"), table("v11_sym/targets.tsv")
    cli, bounds = table("cli/corpus.tsv"), table("ledger/bounds.tsv")
    free, pins = table("v11_load/v11_load_coverage.tsv"), start_free["pins"]()
    if sym.keys() != targets.keys() or any(row["outcome"] != "safe" for row in sym.values()):
        raise SystemExit("v11_sym has a target without a proof")
    # A model that `v11_sym` adds to a source is no identity of the census.
    sym = {key: row for key, row in sym.items() if targets[key]["adds"] == "-"}
    if len(admit) != 294 or admit.keys() != cli.keys() or (
            not cert.keys() | sym.keys() | bounds.keys() | free.keys() <= admit.keys()):
        raise SystemExit("not the 294 identities of the census")
    claims, corpus = read_claims(), harness()
    if not claims.keys() <= admit.keys():
        raise SystemExit("a claim about no identity of the census")
    attempts = read_attempts()
    if attempts.keys() != admit.keys():
        raise SystemExit("attempts.tsv is not of the 294 identities")
    for k in admit:
        attempted(k, cli[k], claims.get(k), attempts[k], corpus)
    rows = [merge(k, row, cert.get(k, {}), sym.get(k, {}), cli[k], bounds.get(k, {}), free.get(k, {}), pins[k[0]],
                  claims.get(k), corpus)
            for k, row in admit.items()]
    return rows


def now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def general_inputs(rows: list[Row]) -> tuple[list, dict[Key, Row]]:
    return general["listed"](GENERAL_RUNS.read_text()), {(r["entry"], r["model"]): r for r in rows}


def general_rows(rows: list[Row]) -> list[Row]:
    """The rows of general.tsv: what the records of the listed runs prove, held to these rows of the ledger. This asks
    GitHub."""
    runs, census = general_inputs(rows)
    before = general["read"](GENERAL.read_text(), general["COLUMNS"], GENERAL.name)
    return general["counted"](runs, census, general["Tree"](FRONTEND.parents[3]), general["GhCli"](), before, now())


def committed_rows(rows: list[Row]) -> list[Row]:
    """The rows of general.tsv as they are committed."""
    runs, census = general_inputs(rows)
    return general["committed"](GENERAL.read_text(), GENERAL_HISTORY.read_text(), census, runs)


def report(rows: list[Row], records: list[Row]) -> None:
    for outcome, scope in sorted({(r["outcome"], r["scope"]) for r in rows}):
        print(outcome, scope, sum((r["outcome"], r["scope"]) == (outcome, scope) for r in rows))
    done = [r for r in rows if r["outcome"] in DONE]
    concluded = [r for r in rows if r["cli"] not in NO_CONCLUSION]
    automatic = [r for r in concluded if r["assisted"] == "-"]
    by_hand = len(concluded) - len(automatic)
    print(f"L10 {len(done)} of {len(rows)}: {lane_counts(done)}")
    full = [r for r in done if r["scope"] == "full"]
    print(f"F10 {len(full)}: {lane_counts(full)}")
    found = totals(rows)
    print(*general["summary"](records, now()), sep="\n")
    print("outcome, method, assisted: identities")
    for (outcome, method, assisted), count in sorted(found.items()):
        print(f"  {outcome}, {method}, {assisted}: {count}")
    print("  sum", sum(found.values()))
    print(f"C10 automatic {len(automatic)}, with {by_hand} hand-assisted {len(concluded)}")
    full = ("verified-full", "verified-full-constrained")
    print(f"CLI leaves out nothing, automatic {sum(r['cli'] in full for r in automatic)}, "
          f"with hand-assisted {sum(r['cli'] in full for r in concluded)}")
    print("automatic", dict(Counter(r["cli"] for r in automatic)))
    print("hand-assisted", dict(Counter(r["cli"] for r in concluded if r["assisted"] != "-")))
    reasons = table("cli/corpus.tsv")
    print("no automatic conclusion", len(rows) - len(automatic), dict(Counter(
        "hand-assisted" if r in concluded else reasons[(r["entry"], r["model"])]["reason"].partition(":")[0]
        for r in rows if r not in automatic)))
    own = [r for r in rows if r["assisted"] == "-"]
    for name, column, setting in (("step properties", "cli_steps", "step_properties@"),
                                  ("refines", "cli_refines", "refines@")):
        said = [Counter(r[column].partition(":")[0] for r in found if r[column] != "-") for found in (own, rows)]
        print(name, "automatic", dict(said[0]), "with hand-assisted", dict(said[1]), "of",
              sum(setting in r["exclusions"] for r in rows))
    print("R10", sum(r["outcome"] == "refused" for r in rows))
    print("over the cap", dict(Counter(r["over_cap"] for r in rows if r["over_cap"] != "-")),
          "and the CLI concluded", dict(Counter(r["over_cap"] for r in automatic if r["over_cap"] != "-")),
          "automatic,", dict(Counter(r["over_cap"] for r in concluded if r["over_cap"] != "-")), "with hand-assisted")
    print("v1.0.1 agreements", sum(r["v10_agreement"] == "proved" for r in rows), "of",
          sum(r["v10_agreement"] != "-" for r in rows))


def main(mode: str) -> None:
    rows, text = merged(), io.StringIO()
    writer = csv.DictWriter(text, FIELDS, delimiter="\t", lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    files = {LEDGER: text.getvalue()}
    if mode in ("check", "due"):
        records = committed_rows(rows)
        if mode == "due":
            print(*general["due"](records, now()), sep="\n")
            return
    else:
        records = general_rows(rows)
        files |= {GENERAL: general["written"](records),
                  GENERAL_HISTORY: general["history"](GENERAL_HISTORY.read_text(), records, now())}
    if mode == "write":
        for path, said in files.items():
            path.write_text(said)
    elif stale := [path.name for path, said in files.items() if not path.exists() or path.read_text() != said]:
        report(rows, records)  # it says why a record no longer counts
        raise SystemExit(f"{' and '.join(stale)} stale")
    report(rows, records)


if __name__ == "__main__":
    if sys.argv[1:] not in (["write"], ["check"], ["verify"], ["due"]):
        raise SystemExit(__doc__)
    main(sys.argv[1])
