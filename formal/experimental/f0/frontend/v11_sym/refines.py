"""Controls: a refinement that fails has no symbolic proof, and one that holds is the same as by its states.

    python3 -B refines.py BUILD OUT LEAN DUMP WRITER

- The models of v11/controls/refine/low.spock that ask for refinements, and the ring of controls/ring.spock, which has
  192 starts of any activity and color, as `ewd998::six` has more of. A model that the search of v11 finds safe must
  be proved and audited, and the kernel proves the same statement again from the state set. For every other model the
  writer must give no certificate, and where a step is illegal the kernel proves that **no** certificate passes.
- `voucher_transaction::issue` and `barriers::six` with one place of the map or of a guard changed.
- The ring with a hint that is not inductive: there is no certificate, not even for the map.
- Proof files about another table, map, start, step or listing of the requests must not compile, and the audit must
  refuse a proof by states.
"""
import json
import runpy
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from finite import agree, explore

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402
prove = runpy.run_path(str(HERE / "prove.py"))
LOW = "formal/experimental/f0/frontend/v11/controls/refine/low.spock"
RING = "formal/experimental/f0/frontend/v11_sym/controls/ring.spock"
# Model, place of its requests, what the search says, the constraints, the place of the step properties.
MODELS = [
    ("capped", 3, "safe", "-", None), ("stutters", 3, "safe", "-", None), ("twice", 3, "safe", "-", None),
    ("renamed", 3, "safe", "-", None), ("early_outside", 3, "safe", "constraints@4", None),
    ("illegal", 3, "step", "-", None), ("twice_illegal", 3, "step", "-", None), ("second", 3, "step", "-", None),
    ("first", 3, "step", "-", None), ("shared", 3, "step", "-", None),
    ("excluded_step", 3, "step", "constraints@4", None), ("excluded_step_by_step", 3, "step", "step_constraints@4", None),
    ("bad_start", 3, "start", "-", None), ("excluded_start", 3, "start", "constraints@4", None),
    ("undefined", 3, "gap", "-", None), ("undefined_outside", 3, "gap", "constraints@4", None),
    ("faulting_branch", 3, "gap", "-", None), ("faulting_outside", 3, "gap", "constraints@4", None),
    ("faulting_start", 3, "gap", "-", None), ("undefined_second", 3, "gap", "-", None), ("early", 3, "step", "-", None),
    ("one_fair", 3, "safe", "-", None),
]
OPEN = {"one_fair"}  # safe for the finite route, which leaves the fair request open
HINTS = {"early_outside": "controls/outside_hint.spock"}
SEVERAL = {"twice_illegal", "second", "first"}  # with two requests. `no_proof` is about the only one.
PHASES = {"step": "moved", "start": "opened"}  # where the writer has to give up
# Target, text of the source, replacement, the phase that has to fail, whether an illegal step must be shown.
MUTANTS = [
    ("voucher_transaction::issue", "a projection that forgets the life cycle", "vlc_state: self.vlc_state }",
     "vlc_state: { v -> Init for v: Voucher } }", "moved", True),
    ("voucher_transaction::issue", "a start with another image", "v_state: self.v_state, vlc_state",
     "v_state: { v -> Valid for v: Voucher }, vlc_state", "opened", False),
    ("barriers::six", "a gate that counts as closed one step early", "if self.gate_2 > 0 { B0 }",
     "if self.gate_2 > 1 { B0 }", "moved", True),
    ("barriers::six", "a start on the other side of the barrier", "A0 => B0,", "A0 => B1,", "opened", False),
]


# No certificate passes: one step of the model, from an admitted state of the invariant, is none of the spec.
ILLEGAL = """def target : V := sym% "cti.json" "successor"
def cells : List Sv := sym% "cti.json" "values"
theorem inside : context.lets none source = .ok true := kernel_rfl%
theorem all : hint.preds.all (fun a => match eval (tables context.base.prog hint a.1) budget [source]
    (.call a.2 [.var 0]) with | .ok (.bool true) => true | _ => false) = true := kernel_rfl%
theorem allowed : hint.Inv (tables context.base.prog hint) source := by
  have sat := (nothing_valid (T := tables context.base.prog hint) (ρ := fun _ => .int 0)).1
  refine ⟨⟨_, seats_sound (σ := cells) sat kernel_rfl%, fits_sound (σ := cells) (s := .val source) sat kernel_rfl%⟩, ?_⟩
  intro a m
  have h := List.all_eq_true.mp all a m
  split at h
  · assumption
  · cases h
theorem taken : mem target (context.base.edges source) = true := kernel_rfl%
theorem broken : refined0.moves ⟨source, target⟩ = .ok false := kernel_rfl%

theorem no_proof (t : MapCert) : ¬ MapCheck context hint place refined0 t := fun ok =>
  absurd (broken.symm.trans (ok.moves inside allowed (mem_iff.mp taken))) nofun
"""
# No certificate passes: the image of one raw start is no start of the spec.
NO_START = """theorem start_listed : (match initial context.base.prog place with
    | .done raw false => mem source raw | _ => false) = true := kernel_rfl%
theorem broken : refined0.opens source = .ok false := kernel_rfl%

theorem no_proof (t : MapCert) : ¬ MapCheck context hint place refined0 t := fun ok => by
  have r := start_listed
  split at r
  · rename_i raw e
    exact absurd (broken.symm.trans (ok.opens e (mem_iff.mp r))) nofun
  · cases r
"""


def need(ok: bool, what: str) -> None:
    if not ok:
        raise SystemExit(what)


def made(paths: dict[str, Path], label: str, **row: str) -> object:
    out = paths["out"] / label
    out.mkdir()
    return prove["Model"](dict(dict(adds="-", exclusions="-", constraints="-", states="-", each="8"), **row),
                          {**paths, "out": out})


def never(model: object, found: dict | None, start: list | None) -> None:
    """The kernel proves that no certificate passes for the one request of this source. The hint is that of the proof
    about the states alone, for which the writer still has a certificate."""
    options = [x for x in model.row["options"].split() if not x.startswith("maps=")]
    model.run("states", ["graph.json", model.row["model"], *model.asked, "states.json", *options], None)
    (model.dir / "states.json").rename(model.dir / "cert.json")
    (model.dir / "cti.json").write_text(json.dumps(found or {"state": start}))
    whole, model.row = model.row, {**model.row, "options": " ".join(options) or "-"}
    model.data()
    model.row = whole
    at = f'"graph.json" "{whole["model"]}"'
    model.module("Never", f"""import Data
{prove["HEADER"]}
def standings : List (Occurrence × Standing) := standings% {at}
def refined0 : Refined := refined% {at} 0
/-- This is the request of the source, with its own table. -/
theorem requests : AroundR graph model .finite standings [refined0] := aroundR kernel_rfl%
def source : V := sym% "cti.json" "state"
""" + (ILLEGAL if found else NO_START))


def refused(model: object, phase: str | None = None) -> dict:
    """The writer must give up, and say where."""
    source, asked = model.asked
    try:
        model.run("refused", ["graph.json", model.row["model"], source, asked, "none.json", *model.row["options"].split()], None)
    except RuntimeError:
        pass
    else:
        raise SystemExit(f"{model.row['model']}: the writer gave a certificate")
    need(not (model.dir / "none.json").exists(), f"{model.row['model']}: a certificate was written")
    found = model.diagnosis("none.json", [])
    need(phase is None or found is not None and found["phase"] == phase, f"{model.row['model']}: {found and prove['said'](found)}")
    return found


def small(paths: dict[str, Path], entry: str, hint: str, name: str, place: int, want: str, constraints: str,
          edges: int | None) -> tuple[object, str]:
    model = made(paths, name, entry=entry, model=name, hint=f"{hint}::template", constraints=constraints,
                 options=f"maps={place}" + (f" edges={edges}" if edges is not None else ""))
    model.graph("found.json")
    kind, lines = explore(model, "found.json")
    need(kind == want, f"{name}: expected {want}, the search says {kind} {lines[kind]}")
    if want == "safe" and name not in OPEN:
        record = model.attempt()
        need(record["outcome"] == "safe" and record["audit_roots"] == 1, f"{name}: {record['detail']}")
        if edges is None:  # the finite lemmas take a map or step properties, and the search has judged both
            agree(model, prove["HEADER"])
        how = "also by" if edges is None else "the search agrees on"
        return model, f"proved\t{name}: {how} its {lines['safe'][0]} states; {record['detail']}"
    model.graph("graph.json")
    model.graph("hint", hint, more=prove["instance"](hint, name))
    model.asked = ("hint.json", "template")
    found = refused(model, PHASES.get(want))
    said = prove["said"](found) if found else (model.dir / "refused.log").read_text().strip().splitlines()[-1]
    if want in PHASES and name not in SEVERAL:
        start = json.loads((model.dir / "finite.json").read_text())["states"][-1]
        never(model, found["cti"] if want == "step" else None, start)
        said += "; no certificate passes"
    return model, f"refused\t{name}: {want} in the search; {said}"


def mutant(paths: dict[str, Path], i: int) -> str:
    target, label, old, new, phase, step = MUTANTS[i]
    row = {prove["named"](r): r for r in prove["v11"]["table"](HERE / "targets.tsv")}[target]
    model = made(paths, f"mutant{i}", **row)
    text = (prove["ROOT"] / row["entry"]).read_text()
    need(text.count(old) == 1, f"{label}: the text to replace is not there once")
    path, asked = row["hint"].split("::")
    text = text.replace(old, new)
    model.source("graph", text)
    more = prove["instance"](path, row["model"]) if asked == "template" else ""
    model.source("hint", text + (HERE / path).read_text() + more)
    model.asked = ("hint.json", asked)
    found = refused(model, phase)
    need(not step or found["cti"] is not None and found["cti"]["why"] == "a step that is none of the spec",
         f"{label}: {prove['said'](found)}")
    if step:
        never(model, found["cti"], None)
    return f"refused\t{target}, {label}: {prove['said'](found)}" + ("; no certificate passes" if step else "")


def weak(paths: dict[str, Path]) -> str:
    """The map of the ring needs the invariant. Without it nothing is proved."""
    model = made(paths, "weak", entry=RING, model="three", hint="-", options="maps=5")
    model.graph("graph.json")
    model.asked = ("graph.json", "three")
    found = refused(model, "step")
    return f"refused\tthe ring without its hint: {prove['said'](found)}"


def rejected(model: object, name: str, label: str, text: str, message: str) -> str:
    try:
        model.module(name, text)
    except RuntimeError as e:
        need(message in (model.dir / f"{name}.log").read_text(), f"{label}: expected {message!r}, got {e}")
        return f"rejected\t{label}: {message}"
    raise SystemExit(f"{label}: it compiles")


def wrong(model: object) -> list[str]:
    """Proof files that must not compile, beside the proof of a model with two requests that name different maps."""
    head = f"import Proof\n{prove['HEADER']}\n"
    mismatch = "(kernel) application type mismatch"
    both, one = "[_root_.refined0, _root_.refined1]", "{ _root_.refined0 with %s }"
    around = "theorem bad : AroundR graph model .finite %s %s := aroundR kernel_rfl%%\n"
    changes = [("the requests in another order", "standings", "[_root_.refined1, _root_.refined0]"),
               ("a request left out", "standings", "[_root_.refined0]"),
               ("a request that is said to be open", "[(⟨3, 0⟩, .selected), (⟨3, 1⟩, .fair)]", both)]
    changes += [(label, "standings", f"[{one % term}, _root_.refined1]") for label, term in [
        ("the table of the model for the spec", "table := context.base.prog"), ("another map", "map := _root_.refined0.map + 1"),
        ("another start of the spec", "init := _root_.refined0.next"), ("another step of the spec", "next := _root_.refined0.init"),
        ("another occurrence", "at_ := ⟨3, 7⟩")]]
    found = [rejected(model, f"Bad{i}", label, head + around % (ss, rs), mismatch) for i, (label, ss, rs) in enumerate(changes)]
    run = "movedRun context hint %s map0 0 map0.movedSubs.length 0 (longest map0.movedSubs)"
    model.module("Table", head + "/-- With the table of the model the certificate is refused. -/\ntheorem bad : "
                 + run % f"({one % 'table := context.base.prog'})" + " = false := kernel_rfl%\n")
    found.append("false\tthe certificate of a map, on the table of the model")
    # The verdict is given, so only what the claim says of the source can be wrong.
    claim = model.statement("(RefineStatementV11.pendingOf graph model .finite .safe)")
    for name, label, text in [("BadClaim", "a claim that leaves a request out", claim.replace(", (⟨3, 1⟩, .selected)", "")),
                              ("BadScope", "a claim that says it leaves the requests out", claim.replace(
                                  "(.Full)", '(.Projected ("refines", 3) [])'))]:
        need(text != claim, label)
        found.append(rejected(model, name, label, head + "theorem bad (v : RefineStatementV11.Verdict graph model .finite scope "
                              f".safe) : {text} :=\n  RefineStatementV11.claim (coverage := scope) kernel_rfl% v\n", mismatch))
    model.module("ByStates", head + f"theorem bad : {model.statement()} := (fun _ => _root_.result) @F0.V11.closedR\n")
    model.module("ByNothing", head + f"theorem bad (h : {model.statement()}) : {model.statement()} := h\n")
    for name, label, message in [("ByStates", "a proof about a map that uses a state set", "uses the closure theorem"),
                                 ("ByNothing", "a proof about a map that goes through nothing", "does not use")]:
        found.append(rejected(model, f"Audit{name}", label, f"import {name}\nimport SymAudit\n{prove['HEADER']}\n"
                              f'#eval auditSym `bad refineNeeds "bad"\n', message))
    return found


def main() -> None:
    names = ("build", "out", "lean", "dump", "writer")
    paths = {k: Path(x).resolve() for k, x in zip(names, sys.argv[1:], strict=True)}
    paths["out"].mkdir(parents=True)
    with ThreadPoolExecutor(limited(4)) as pool:
        jobs = {m[0]: pool.submit(small, paths, LOW, HINTS.get(m[0], "controls/stepped_hint.spock"), *m) for m in MODELS}
        for name, edges in [("three", None), ("three_steps", 7)]:
            jobs[name] = pool.submit(small, paths, RING, "controls/ring_hint.spock", name, 5, "safe", "-", edges)
        rest = [pool.submit(mutant, paths, i) for i in range(len(MUTANTS))] + [pool.submit(weak, paths)]
    failed = [f"{k}: {e}" for k, job in jobs.items() if (e := job.exception())]
    failed += [str(e) for job in rest if (e := job.exception())]
    if failed:
        raise SystemExit("\n\n".join(failed))
    lines = [job.result()[1] for job in jobs.values()] + [job.result() for job in rest]
    lines += wrong(jobs["renamed"].result()[0])
    (paths["out"] / "refines.tsv").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))
    print(len(lines), "refinement controls passed")


if __name__ == "__main__":
    main()
