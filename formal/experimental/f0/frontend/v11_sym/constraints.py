"""Controls: step constraints in a symbolic proof mean what they mean in a finite one.

    python3 -B constraints.py BUILD OUT LEAN DUMP WRITER

- Small models where the search of v11 lists every state. A model that it finds safe must be proved and audited
  here, and the kernel proves the same statement again from the state set. For every other model the writer must
  give no certificate. Together they have one destination from several sources, a constraint that is false before
  another one is asked, one that faults, one that has a gap, an excluded state that breaks an invariant, and a
  deadlock whose only step is excluded.
- `State::single_active_open` of `tcp::two_peers`, on a model that only opens, sends and closes. Without it an
  invariant fails.
- The certificate of a model that holds, given to the same model with other constraints: the kernel refuses it.
- Guards that hold in every state of the invariant, before one that needs a certificate. The checker gives a certificate to
  the first guard that it meets, so the writer has to have one for each.
"""
import runpy
import shutil
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from finite import agree, explore

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402
prove = runpy.run_path(str(HERE / "prove.py"))
CONTROLS = "formal/experimental/f0/frontend/v11_sym/controls"
STEPPED = ("formal/experimental/f0/frontend/v11/controls/stepped.spock", "-", "controls/stepped_hint.spock", "-")
GATES = (f"{CONTROLS}/gates.spock", "-", "controls/gates_hint.spock", "-")
LONE = (f"{CONTROLS}/gates.spock", "-", "controls/gates_two_hint.spock", "-")
GUARDS = (f"{CONTROLS}/guards.spock", "-", "controls/guards_hint.spock", "guards=0")
TCP = ("spock/specs/tcp.spock", "controls/tcp_opens.spock", "controls/tcp_opens_hint.spock", "seq=2")
# Where the model is, its name, and what the search says of it. `hidden` is a failure at an excluded state.
MODELS = [
    (STEPPED, "rising", "safe"), (STEPPED, "falling", "safe"), (STEPPED, "one_way", "safe"), (STEPPED, "both", "safe"),
    (STEPPED, "both_turned", "safe"), (STEPPED, "hides", "hidden"), (STEPPED, "reaches", "violation"),
    (STEPPED, "faulting", "gap"), (STEPPED, "stutters", "gap"), (STEPPED, "stuck", "violation"),
    (LONE, "lone", "safe"), (GATES, "pair", "violation"), (GATES, "hidden_by_state", "safe"),
    (GATES, "hidden_by_step", "safe"), (GATES, "wide_first", "gap"),
    (TCP, "opens", "safe"), (TCP, "opens_free", "violation"), (GUARDS, "stops", "safe"), (GUARDS, "passes", "violation"),
    (GUARDS, "opposite_guards", "violation"),
]
# The certificate of the first model does not prove the second.
SWAPS = [(LONE, "lone", "pair"), (GATES, "hidden_by_step", "wide_first"), (STEPPED, "falling", "stutters"),
         (TCP, "opens", "opens_free")]


def need(ok: bool, what: str) -> None:
    if not ok:
        raise SystemExit(what)


def made(paths: dict[str, Path], place: tuple[str, str, str, str], name: str, label: str = "") -> object:
    entry, adds, hint, options = place
    out = paths["out"] / f"{label}{name}"
    out.mkdir()
    return prove["Model"](dict(entry=entry, adds=adds, model=name, exclusions="-", constraints="-", states="-",
                               hint=f"{hint}::template", options=options, each="8"), {**paths, "out": out})


def one(paths: dict[str, Path], place: tuple[str, str, str, str], name: str, want: str) -> tuple[object, str]:
    model = made(paths, place, name)
    # The search needs the graph, which `attempt` writes again.
    adds = [] if place[1] == "-" else [place[1]]
    model.graph("found", *adds) if adds else model.graph("found.json")
    kind, lines = explore(model, "found.json")
    need(kind in ("safe", "violation", "gap", "hidden"), f"{name}: the search says {lines}")
    need(kind == want, f"{name}: expected {want}, the search says {kind} {lines[kind]}")
    text, _ = lines["scope"]
    model.row.update(exclusions=text, constraints=lines.get("constraints", ["-"])[0])
    record = model.attempt()
    if want != "safe":
        need(record["outcome"] == "open" and not (model.dir / "cert.json").exists(), f"{name}: the writer gave a certificate")
        if place == GUARDS:
            found = model.diagnosis()
            need(found is not None and found["cti"] is not None and found["cti"]["successor"] is not None,
                 f"{name}: no enabled step past the limit in the diagnosis")
        return model, f"refused\t{name}: {want} in the search; {record['detail']}"
    need(record["outcome"] == "safe" and record["audit_roots"] == 1, f"{name}: {record['detail']}")
    agree(model, prove["HEADER"])
    return model, f"proved\t{name}: also by its {lines['safe'][0]} states ({model.row['constraints']})"


def swapped(paths: dict[str, Path], place: tuple[str, str, str, str], good: object, name: str) -> str:
    model = made(paths, place, name, "swap_")
    adds = [] if place[1] == "-" else [place[1]]
    model.graph("graph" if adds else "graph.json", *adds)
    shutil.copy(good.dir / "cert.json", model.dir)
    model.data()
    model.module("Refused", f"""import Data
{prove["HEADER"]}
theorem refused : (startCheck context hint place startFrames start pick startSubs && stepCheck context hint step) = false :=
  kernel_rfl%
""")
    return f"no proof\t{name}: the certificate of {good.row['model']}"


def main() -> None:
    names = ("build", "out", "lean", "dump", "writer")
    paths = {k: Path(x).resolve() for k, x in zip(names, sys.argv[1:], strict=True)}
    paths["out"].mkdir(parents=True)
    with ThreadPoolExecutor(limited(4)) as pool:
        jobs = {m[1]: pool.submit(one, paths, *m) for m in MODELS}
    failed = [f"{k}: {e}" for k, job in jobs.items() if (e := job.exception())]
    if failed:
        raise SystemExit("\n\n".join(failed))
    lines = [job.result()[1] for job in jobs.values()]
    lines += [swapped(paths, place, jobs[good].result()[0], bad) for place, good, bad in SWAPS]
    (paths["out"] / "constraints.tsv").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))
    print(len(lines), "step constraint controls passed")


if __name__ == "__main__":
    main()
