"""Break each promise of a built packet in turn. Every control must be refused by the check it names.

    python3 -B controls.py OUT DUMP

OUT is a finished run of `packet.py` and DUMP is `surface_ast_dump`. The controls work on copies and
never touch the packet, its pins or a source.
"""
from collections.abc import Callable
import copy
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

import packet

CLAIM = "SourceStatementV11.Claim"
refused = 0


def refuse(name: str, check: str, step: Callable[[], object], detail: str = "") -> None:
    """The step must fail, by this check and about this thing. Any other failure is a failure here."""
    global refused
    try:
        step()
    except packet.Finding as finding:
        if finding.check != check or detail not in str(finding):
            raise AssertionError(f"{name}: expected {check} {detail}, got {finding}") from finding
        refused += 1
        print(f"refused, {name}: {str(finding).splitlines()[0][:150]}", flush=True)
    else:
        raise AssertionError(f"accepted: {name}")


def closures(policy: packet.Profile, listed: dict[str, str]) -> None:
    """The import closure of the statement, apart from anything a root uses."""
    def changed(module: str, *imports: str, groups: dict | None = None, policy: packet.Profile = policy):
        """Check the closure as if `module` imported more. A module that is not written yet is empty."""
        def read(name: str) -> str:
            text = "" if name in imports and packet.library.locate(name) is None else packet.source(name)
            return "".join(f"import {m}\n" for m in imports) + text if name == module else text
        return lambda: packet.check_closure(packet.closure(policy.statement, read), groups or listed, policy)

    changed(policy.statement)()
    new = [m for m, group in listed.items() if group == "new"]
    proof = ["V11ConstrainCert", "V11Search", "V11Hint", "SymSound", "SymHint", "V11Fast", "V11FastC", "V11Cert", "Select"]
    for i, module in enumerate(proof):
        host = new[i % len(new)]
        refuse(f"{host} imports {module}", "proof-side module", changed(host, module), module)
        # Listing the module does not help, under any group but the one that a release cannot have.
        refuse(f"{module} listed as new", "proof-side module",
               changed(host, module, groups=listed | {module: "new"}), module)
    release = packet.profile((packet.HERE / "profile.conf").read_text().replace("-rc0", "-rc1"))
    for module in [m for m, group in listed.items() if group == "blocked"]:
        refuse(f"{module} in a release candidate", "proof-side module", changed(policy.statement, policy=release), module)
    refuse("an unlisted module", "unlisted module", changed(new[0], "CanonicalEngines"), "CanonicalEngines")
    for module, group in listed.items():
        rest = {m: g for m, g in listed.items() if m != module}
        check = "proof-side module" if group == "blocked" else "unlisted module"
        refuse(f"{module} not listed", check, changed(policy.statement, groups=rest), module)
    refuse("a listed module outside the closure", "absent module",
           changed(policy.statement, groups=listed | {"SourceFamily": "reused-P0"}), "SourceFamily")
    for module, group in [("V11Core", "reused-P0"), ("SemFrame", "new"), ("V11Core", "blocked")]:
        refuse(f"{module} listed as {group}", "wrong group", changed(policy.statement, groups=listed | {module: group}), module)


def files(out: Path, policy: packet.Profile) -> None:
    """The recorded bytes, status and review queue."""
    pins = json.loads((packet.HERE / "pins.json").read_text())
    packet.check_status(pins, policy)
    packet.check_inputs(pins)
    real = lambda path: (packet.ROOT / path).read_bytes()  # noqa: E731
    for path in [*pins["inputs"], *pins["frozen"]]:
        flip = lambda p, path=path: real(p)[:-1] + bytes([real(p)[-1] ^ 1]) if p == path else real(p)  # noqa: E731
        refuse(f"one changed byte in {Path(path).name}", "changed input", lambda: packet.check_inputs(pins, flip), path)
    protected = next(path for path, row in pins["inputs"].items() if row["group"] == "reused-P0")

    def edited(**edit: object) -> dict:
        return copy.deepcopy(pins) | edit
    moved = edited()
    moved["inputs"][protected]["sha256"] = "0" * 64
    refuse("a P0 pin moved along with its file", "P0 drift", lambda: packet.check_inputs(moved))
    fewer = edited()
    del fewer["inputs"][protected]
    refuse("a P0 input dropped", "P0 drift", lambda: packet.check_inputs(fewer))
    refuse("an inventory dropped", "P0 drift", lambda: packet.check_inputs(edited(frozen={})))
    for status in ("signed", "active", "unsigned, active", ""):
        refuse(f"status {status!r}", "status", lambda: packet.check_status(edited(status=status), policy))
    text = (packet.HERE / "profile.conf").read_text()
    signed = packet.profile(text.replace("status unsigned, inactive", "status signed, active"))
    refuse("a signed profile", "status", lambda: packet.check_status(pins, signed))
    empty = packet.profile("".join(line + "\n" for line in text.splitlines() if not line.startswith("headline ")))
    refuse("no review queue in the profile", "empty review queue", lambda: packet.check_status(pins, empty))
    refuse("no review queue in the pins", "empty review queue", lambda: packet.check_status(edited(queue=[]), policy))
    refuse("another version", "version", lambda: packet.check_status(edited(version="v1.0.1"), policy))
    release = packet.profile(text.replace("-rc0", "-rc1"))
    if pins["blocked"]:
        refuse("a release candidate with a blocked module", "blocked",
               lambda: packet.check_status(edited(version="v1.1.0-rc1"), release))

    rows = packet.statements((out / "statements.tsv").read_text())
    packet.check_types(rows, rows)
    for name in rows:
        refuse(f"a premise added to {name}", "changed type",
               lambda: packet.check_types(rows | {name: "True → " + rows[name]}, rows), name)
    refuse("a public declaration dropped", "changed roots",
           lambda: packet.check_types({n: t for n, t in rows.items() if n != CLAIM}, rows), CLAIM)
    roots = json.loads((out / "imports.json").read_text())["roots"]
    packet.check_roots(roots, policy)
    for name in roots:
        more = roots | {name: roots[name] | dict(axioms=[*roots[name]["axioms"], "Lean.trustCompiler"])}
        refuse(f"a fourth axiom under {name}", "axiom", lambda: packet.check_roots(more, policy), "trustCompiler")


PREMISE = """theorem SourceStatementV11.probe {{g : Surface.Graph}} {{m : String}} {{scope : SourceDraft.Scope}}
    {{ks : List SourceDraft.Setting}} {{pending : List F0.Loading.Pending}} {{out : SourceStatementV11.Outcome}}
    {premise} (h : SourceStatementV11.Claim g m scope ks pending out) :
    SourceStatementV11.Claim g m scope ks pending out := {proof}
"""
CLOSED = "(c : F0.V11.Context) (t : F0.V11.Tree) "


def declarations(out: Path, scratch: Path) -> None:
    """What only the compiled declarations show. Each probe adds one bad root beside the real ones."""
    text = (packet.HERE / "profile.conf").read_text()
    queue = "headline SourceStatementV11.verified\n"
    assert text.count(queue) == 1
    root = text + "root SourceStatementV11.probe\n"

    def inspect(name: str, profile: str, probe: str = "", imports: str = "", modules: str = "") -> None:
        job = scratch / name.replace(" ", "-")
        job.mkdir()
        (job / "Probe.lean").write_text(f"import SourceStatementV11\n{imports}\n{probe}")
        packet.lean(out / "lib", job, "Probe")
        (job / "Inspect.lean").write_text("import Probe\n" + (out / "Inspect.lean").read_text())
        (job / "profile.conf").write_text(profile)
        (job / "statement.modules").write_text(modules or (out / "statement.modules").read_text() + "Probe\tnew\n")
        packet.lean(out / "lib", job, "Inspect")

    sound = PREMISE.format(premise="", proof="h")
    inspect("sound probe", root, sound)
    print("accepted, a sound probe", flush=True)
    refuse("an empty review queue", "lean", lambda: inspect("empty queue", text.replace(queue, "")),
           "empty review queue")
    refuse("a headline before the signature", "lean", lambda: inspect(
        "premature headline", text, "theorem SourceStatementV11.verified : True := trivial\n"),
           "premature headline SourceStatementV11.verified")
    refuse("a fourth axiom", "lean", lambda: inspect(
        "fourth axiom", root, "axiom extra (p : Prop) : p → p\n" + PREMISE.format(premise="", proof="extra _ h")),
           "unexpected axiom extra")
    for name, premise, imports, term in [
            ("a tree premise", "(_ : F0.V11.Tree)", "", "F0.V11.Tree"),
            ("a certificate premise", "(_ : F0.V11.Certificate)", "import V11Cert", "F0.V11.Certificate"),
            ("a closure premise", CLOSED + "(_ : F0.V11.CleanC c t t)", "", "F0.V11.Tree"),
            ("a closure check on a list", "(c : F0.V11.Context) (vs : List F0.V11.V) (f : SourceSem.Failure) "
                                          "(_ : F0.V11.brokenC c vs f = true)", "", "F0.V11.brokenC")]:
        refuse(name, "lean", lambda: inspect(name, root, PREMISE.format(premise=premise, proof="h"), imports),
               f"proof-side premise {term}")
    refuse("a root that is not there", "lean", lambda: inspect("missing root", root), "missing root")
    refuse("a root about something else", "lean", lambda: inspect(
        "other subject", root, "theorem SourceStatementV11.probe : True := trivial\n"), "does not use F0.V11.prepare")
    kept = (out / "statement.modules").read_text().replace("V11System\tnew\n", "")
    refuse("the claim reaching a module that is not approved", "lean", lambda: inspect(
        "unapproved", text, modules=kept), "proof-side meaning F0.V11.Program")


OMITTING = "formal/experimental/f0/frontend/cli/projected.spock"
FRAMES = "spock/examples/protocol_frames.spock"
MACHINE = """struct State {{ x: Int }}
impl State {{
    action init() -> State {{ State {{ x: 0 }} }}
    action next(self) -> State {{ State {{ x: (self.x + 1) % 3 }} }}
    fn small(self) -> Bool {{ self.x < 3 }}
    fn near(self, next: State) -> Bool {{ next.x < 3 }}
}}
model main {{
    init = State::init;
    next = State::next;
    invariants = [State::small];
    {}
    {}
}}
"""
STATES, STEPS = "constraints = [State::small];", "step_constraints = [State::near];"
# Commit C of W10-1 admits `step_constraints`. Until then those sources have no description at all,
# the right one included. Then this becomes True, and the wrong orders must still be refused.
STEPS_ADMITTED = False
# Every assumption-only model of the corpus.
ASSUMING = [("car_talk_puzzle", "model_1"), ("car_talk_puzzle", "model_2"), ("reachability_test", "all_graphs"),
            ("simple_math", "seven_values"), ("stones", "forty_pounds"), ("sums_even", "mc"),
            ("transitive_closure", "up_to_three")]
Setting = tuple[str, int]


def term(settings: list[Setting]) -> str:
    return "[" + ", ".join(f'("{name}", {at})' for name, at in settings) + "]"


def scope(omitted: list[Setting]) -> str:
    return f'(.Projected ("{omitted[0][0]}", {omitted[0][1]}) {term(omitted[1:])})' if omitted else ".Full"


def sources(out: Path, dump: Path, scratch: Path) -> None:
    """What a claim says about its source. The kernel proves each misstatement to be no claim."""
    global refused
    job = scratch / "sources"
    job.mkdir()
    for name in ("Refusals.lean", "Refusals.olean"):
        shutil.copyfile(out / name, job / name)
    # The settings of `main` start with init, next and invariants.
    first, second = ("constraints", 3), ("step_constraints", 4)
    for name, body in [("states_first", (STATES, STEPS)), ("steps_first", (STEPS, STATES))]:
        (job / f"{name}.spock").write_text(MACHINE.format(*body))

    def graph(name: str, file: str, cwd: Path = packet.ROOT) -> None:
        (job / f"{name}.json").write_bytes(subprocess.check_output([dump, file], cwd=cwd))

    def module(name: str, model: str, *body: str) -> str:
        return "\n".join(["import Refusals", "import V11Cert", "import CanonicalQuote", "",
                          "open SourceStatementV11 SourceStatementV11.Refusals", "set_option maxRecDepth 65536",
                          "set_option maxHeartbeats 0", f'def g : Surface.Graph := inputGraph% "{name}.json"',
                          f'def m : String := "{model}"', *body, ""])

    def misstated(name: str, model: str, truth: tuple | None, wrong: list[tuple]) -> None:
        """`truth` describes the model, and the kernel says so first. Then it refuses the others."""
        global refused
        body = []
        if truth:
            body.append(f"theorem right : described g m {scope(truth[0])} {term(truth[1])} {truth[2]} = true := by "
                        "decide +kernel")
        for i, (_, omitted, constraints, requests) in enumerate(wrong):
            body.append(f"theorem wrong{i} (pending out) (same : pending.map (·.position) = {requests}) :\n"
                        f"    ¬ Claim g m {scope(omitted)} {term(constraints)} pending out :=\n"
                        "  undescribed (by rw [same]; decide +kernel)")
        title = "Said" + name.title().replace("_", "")
        (job / f"{title}.lean").write_text(module(name, model, *body))
        packet.lean(out / "lib", job, title)
        for label, *_ in wrong:
            refused += 1
            print(f"refused, {name}: no claim {label}", flush=True)

    graph("omitting", OMITTING)
    refines = ("refines", 3)
    misstated("omitting", "demo", ([refines], [], [3]), [
        ("that drops an omitted setting and calls itself Full", [], [], [3]),
        ("that is Full and closes the open refinement", [], [], []),
        ("with an empty pending list", [refines], [], []),
        ("that omits another setting", [("properties", 3)], [], [3])])
    graph("constrained", FRAMES)
    expect, held = ("expect", 4), ("constraints", 2)
    misstated("constrained", "unchecked_drift", ([expect], [held], []), [
        ("that drops its constraint", [expect], [], []),
        ("that reports a state constraint as a step constraint", [expect], [("step_constraints", 2)], []),
        ("with its constraint at another position", [expect], [("constraints", 3)], []),
        ("that names its constraint twice", [expect], [held, held], []),
        ("that is Full although it omits a setting", [], [held], [])])
    for name, order in [("states_first", [first, second]),
                        ("steps_first", [("step_constraints", 3), ("constraints", 4)])]:
        graph(name, f"{name}.spock", job)
        wrong = [("with the two kinds of constraint in the wrong order", [], order[::-1], []),
                 ("that reports the step constraint as a state constraint", [],
                  [("constraints", at) for _, at in order], []),
                 ("that drops the step constraint", [], [k for k in order if k[0] == "constraints"], []),
                 ("that drops the state constraint", [], [k for k in order if k[0] != "constraints"], [])]
        if not STEPS_ADMITTED:
            wrong.append(("in source order either, while step constraints are not admitted", [], order, []))
        misstated(name, "main", ([], order, []) if STEPS_ADMITTED else None, wrong)
    for file, model in ASSUMING:
        name = f"{file}_{model}"
        graph(name, f"spock/specs/{file}.spock")
        title = "Assuming" + name.title().replace("_", "")
        (job / f"{title}.lean").write_text(module(
            name, model, "theorem none (scope ks pending out) : ¬ Claim g m scope ks pending out :=",
            "  unread (by decide +kernel)"))
        packet.lean(out / "lib", job, title)
        refused += 1
        print(f"refused, {file}::{model}: no claim for a model that only has assumptions", flush=True)
    # Not vacuous: the theorem behind the last group does not apply to a model that has a program.
    graph("omitting", OMITTING)
    (job / "Read.lean").write_text(module("omitting", "demo", "theorem none (scope ks pending out) : "
                                          "¬ Claim g m scope ks pending out :=", "  unread (by decide +kernel)"))
    refuse("the same proof about a model that loads", "lean", lambda: packet.lean(out / "lib", job, "Read"), "decide")


def main(out: Path, dump: Path) -> None:
    policy = packet.profile((packet.HERE / "profile.conf").read_text())
    listed = packet.groups((packet.HERE / "statement.modules").read_text())
    with TemporaryDirectory() as tmp:
        closures(policy, listed)
        files(out, policy)
        declarations(out, Path(tmp))
        sources(out, dump, Path(tmp))
    print(f"{refused} controls refused, each by the check it names")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit(__doc__)
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
