"""One supervised, graph-bound family proof. No benchmark tables or model-specific inputs."""
from __future__ import annotations

import contextlib
import copy
import errno
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import check
from v11_family import run as family
from v11_number import number


def library(lean: Path, lib: Path) -> Path:
    """Build only the extra modules, with the same checkout, toolchain and sealed base as check."""
    modules = set(family.MODULES + number.MODULES) - check.SOURCES.keys()
    sources = {}
    for name in sorted(modules):
        file = name + ".lean"
        home = number.HERE if (number.HERE / file).is_file() else family.HERE
        if name in family.HOMES:
            home = HERE.parent / family.HOMES[name]
        sources[name] = (home / file).read_bytes()
    key = hashlib.sha256((lib.parent / "seal.json").read_bytes())
    for name, data in sources.items():
        key.update(name.encode() + hashlib.sha256(data).digest())
    cache = lib.parent.parent / ("family-" + key.hexdigest())

    def inventory(folder: Path) -> dict:
        files = {name + ext for name in modules for ext in (".lean", ".olean")}
        if (folder.is_symlink() or any(f.is_symlink() for f in folder.iterdir())
                or {f.name for f in folder.iterdir()} != files
                or any((folder / (n + ".lean")).read_bytes() != data for n, data in sources.items())):
            raise ValueError("stale family library")
        return {file: check.digest(folder / file) for file in files}

    if not cache.exists():
        with check.setup(), tempfile.TemporaryDirectory(dir=cache.parent) as tmp:
            stage = Path(tmp) / "build"
            job = stage / "lib"
            job.mkdir(parents=True)
            deps = {}
            for name, data in sources.items():
                (job / (name + ".lean")).write_bytes(data)
                deps[name] = set(check.header_imports(data.decode())) & modules

            def one(name: str) -> None:
                check.compile_module(lean, lib, job, name)
                (job / (name + ".log")).unlink()

            check.schedule(deps, one, check.WORKERS)
            (job / "costs.jsonl").unlink(missing_ok=True)
            (stage / "seal.json").write_text(json.dumps(inventory(job)))
            try:
                stage.rename(cache)
            except OSError as error:
                if error.errno not in (errno.EEXIST, errno.ENOTEMPTY):
                    raise
    if cache.is_symlink() or json.loads((cache / "seal.json").read_text()) != inventory(cache / "lib"):
        raise ValueError("stale family library")
    return cache / "lib"


def anchor(graph: dict, model: str, name: str, low: int, atoms: bool) -> tuple[dict, str]:
    """Give an unset declaration a slot for the universal replacement theorem.

    The extra Lean equality checks the whole extension against a fresh quotation
    of the untouched input. Neither the slot nor its value is a proof.
    """
    result = copy.deepcopy(graph)
    entry, = [f for f in result["files"] if f["path"] == result["entry"]]
    target, = [i["Model"] for i in entry["ast"]["items"] if i.get("Model", {}).get("name", {}).get("text") == model]
    span = target["name"]["span"]
    ident = dict(text=name, span=span)
    if atoms:
        taken = json.dumps(graph)
        fresh = "proofAtom"
        while f'"{fresh}"' in taken:
            fresh += "X"
        slot = dict(Atoms=dict(ty=ident, atoms=[dict(text=fresh, span=span)], span=span))
        term = f'.atoms ⟨"{name}", s⟩ [⟨"{fresh}", s⟩] s'
    else:
        slot = dict(Const=dict(name=ident, value=dict(kind=dict(Int=low), span=span), span=span))
        term = f'.const ⟨"{name}", s⟩ (.mk (.int {low}) s) s'
    target["entries"].append(slot)
    return result, f"""
def original : Surface.Graph := inputGraph% "original.json"
def anchored : Surface.Graph :=
  {{ original with files := original.files.map fun f =>
    if f.path != original.entry then f else
    {{ f with ast := {{ items := f.ast.items.map fun
      | .model m => .model (if m.name.text == "{model}" then
          let s := m.name.span
          {{ m with entries := m.entries ++ [{term}] }} else m)
      | i => i }} }} }}
"""


def expand_inductive(lab: family.Family, graph: dict, model: str) -> tuple[dict, tuple[int, list[str]] | None]:
    """Expand declared `inductive` predicates into `invariants` using the kernel statement's function."""
    raw = json.dumps(graph)
    if '"inductive"' not in raw:
        return graph, None
    (lab.out / "base.json").write_text(raw)
    script = lab.out / "expand_inductive.lean"
    script.write_text(f"""import InductiveStatementV11
import Surface.Json
open Lean Surface
def main : IO Unit := do
  let raw ← IO.FS.readFile "base.json"
  let .ok g := Json.parse raw >>= decodeGraph | throw (.userError "graph")
  match InductiveStatementV11.expand g "{model}" with
  | none => IO.println "null"
  | some (expanded, asked) =>
    IO.FS.writeFile "expanded.json" (encGraph expanded).compress
    IO.println (Json.mkObj [("position", toJson asked.position),
                            ("names", toJson asked.names)]).compress
""")
    env = dict(os.environ, LEAN_PATH=f"{lab.build / 'lib'}:{lab.lib}")
    run = subprocess.run([lab.lean, "-s65536", "--run", script], cwd=lab.out, env=env,
                         capture_output=True, text=True)
    if run.returncode != 0:
        raise check.Refusal((run.stderr or run.stdout)[:1000])
    info = json.loads(run.stdout.strip().splitlines()[-1])
    if info is None:
        return graph, None
    return json.loads((lab.out / "expanded.json").read_text()), (info["position"], info["names"])


def listing_term(position: int, names: list[str]) -> str:
    return f"⟨{position}, [{', '.join(json.dumps(n) for n in names)}]⟩"


def step_listing(steps: str) -> str:
    if steps == "-":
        return "none"
    place, *names = steps.split()
    return f"(some ⟨{place}, [{', '.join(json.dumps(n) for n in names)}]⟩)"


def compile_proof(lab: family.Family, name: str, text: str) -> family.Ran:
    ran = lab.compile(name, text)
    if ran.code:
        why = re.search(r"error[^:]*: (.*)", ran.log)
        raise check.Refusal(why[1] if why else ran.log[:1000])
    return ran


def omissions(text: str) -> list[str]:
    return [f"{key}@{index}" for key, index in re.findall(r'\("?([\w]+)"?, (\d+)\)', text)]


def symbolic(lab: family.Family, req: family.Request, graph: bytes, anchor_defs: str,
             inductive_info: tuple[int, list[str]] | None) -> dict:
    """Re-state the exact source, model, axis, bounds and coverage in Lean before accepting."""
    (lab.out / "r.json").write_bytes(graph)
    model, name = req.model, req.kind
    counted = req.high is not None
    extra_import = "import InductiveStatementV11\n" if inductive_info else ""
    header = "import CanonicalQuote\n" + extra_import + (family.COUNT if counted else family.HEADER)
    read = lab.count("r", req, "count_read") if counted else lab.read("r", model, name)
    parsed = compile_proof(lab, "Read", header + read + "#check @r.claimed\n")
    equality = 'example : r.graph = (inputGraph% "r.json") := rfl\n'
    if counted:
        said = family.Said.read("r", parsed.log)
        scope = said.scope
        roots = family.COUNTED + (["today", "source"] if said.source else [])
        attempts = {"symbolic-preservation": lab.count("r", req, "count_read", "count_symbolic")
                    + family.counts("r", req, said)}
    else:
        deadlock = re.search(r"(true|false)\s*$", parsed.log)
        if not deadlock:
            raise ValueError("missing deadlock scope")
        scope = family.scope_of(parsed.log)
        roots = family.READ + family.SAFE
        statement = family.stated("r", model, name, deadlock[1], scope)
        attempts = {method: lab.safe("r", model, name, method) + statement for method in family.METHODS}
    inner_left = scope.split() if scope != "-" else []
    reported_omissions = inner_left
    inductive_names: list[str] = []
    if inductive_info is not None:
        pos, inductive_names = inductive_info
        key = f"inductive@{pos}"
        if key not in inner_left:
            raise ValueError("expanded inductive missing from inner omissions")
        reported_omissions = [o for o in inner_left if o != key]
        base_term = "anchored" if anchor_defs else '(inputGraph% "base.json")'
        outer_scope = family.covers(" ".join(reported_omissions) or "-")
        inner_scope = family.covers(scope)
        if counted:
            inner_stmt = (f'fun g s => CountStatementV11.CountClaim g "{model}" r.owner "{name}" '
                          f'{req.low} {req.high} s [] {step_listing(said.steps)} '
                          f'(SourceStatementV11.pendingOf g "{model}") {said.deadlock}')
        else:
            inner_stmt = (f'fun g s => FamilyStatementV11.FamilyClaim g "{model}" "{name}" '
                          f's [] (SourceStatementV11.pendingOf g "{model}") {deadlock[1]}')
        equality += anchor_defs + f"""
theorem r.inductive_every :
    InductiveStatementV11.Claim {base_term} "{model}" {listing_term(pos, inductive_names)} {outer_scope}
      ({inner_stmt}) :=
  InductiveStatementV11.claim (read := r.graph) (inner := {inner_scope}) kernel_rfl% kernel_rfl% r.every
"""
        roots = [*roots, "inductive_every"]
    elif anchor_defs:
        equality += anchor_defs + "\nexample : r.graph = anchored := rfl\n"
    names = ["r." + root for root in roots]
    reasons = []
    for method, proof in attempts.items():
        try:
            ran = compile_proof(lab, "Proof", lab.whole(proof + equality, names, header))
        except check.Refusal as error:
            reasons.append(f"{method}: {error}")
            continue
        lab.audited("Proof", ran, names)
        detail = method if counted else family.method(ran)
        if not detail.startswith(method):
            raise ValueError("method drift")
        if ran.cpu > family.LIMIT[0] or ran.peak > family.LIMIT[1]:
            raise check.Refusal("proof exceeded its budget")
        return dict(outcome="safe", method=method, detail=detail, cpu=ran.cpu, peak=ran.peak,
                    inductive=inductive_names,
                    steps=said.steps.split()[1:] if counted else [],
                    omissions=reported_omissions)
    raise check.Refusal(", ".join(reasons))


def audit_inductive_number(numeric: number.Lab, req: number.Request, result: number.Result,
                           proof_log: str, left: list[str], anchor_defs: str,
                           inductive_info: tuple[int, list[str]]) -> tuple[list[str], list[str], float, float]:
    pos, names = inductive_info
    key = f"inductive@{pos}"
    if key not in left:
        raise ValueError("expanded inductive missing from inner omissions")
    outer_left = [o for o in left if o != key]
    outer_scope = family.covers(" ".join(outer_left) or "-")
    base_defs = anchor_defs.replace('"original.json"', '"../original.json"') if anchor_defs else ""
    base_term = "anchored" if anchor_defs else '(inputGraph% "../base.json")'
    owner = json.dumps(result.cert["owner"])
    if "CountClaim" in proof_log:
        claimed = family.Said.read("r", proof_log)
        inner_scope = family.covers(claimed.scope)
        inner_stmt = (f'fun g s => CountStatementV11.CountClaim g "{req.model}" {owner} "{req.constant}" '
                      f'{req.lo} {req.hi} s [] {step_listing(claimed.steps)} '
                      f'(SourceStatementV11.pendingOf g "{req.model}") {claimed.deadlock}')
        inner_arg = f"(inner := {inner_scope})"
    else:
        says = "fun _ => .safe" if result.outcome == "safe" else "fun n => .violation (statesAt trace n) failure"
        inner_stmt = (f'fun g s => NumberClaim g "{req.model}" {owner} "{req.constant}" '
                      f'{req.lo} {req.hi} s [] (pendingOf g "{req.model}") {says}')
        inner_arg = "(inner := r.scope)"
    text = f"""import Proof
import CanonicalQuote
import InductiveStatementV11
set_option maxRecDepth 65536
open F0.V11 F0.V11.Sym F0.V11.Number SourceStatementV11 NumberStatementV11
{base_defs}
theorem inductive_result :
    InductiveStatementV11.Claim {base_term} "{req.model}" {listing_term(pos, names)} {outer_scope}
      ({inner_stmt}) :=
  InductiveStatementV11.claim (read := r.graph) {inner_arg} kernel_rfl% kernel_rfl% result
#print axioms inductive_result
"""
    ran = numeric.compile("InductiveAudit", text, numeric.out / "job")
    found = re.search(r"'inductive_result' depends on axioms: \[(.*?)\]", ran.log, re.S)
    if ran.code != 0 or found is None or not (set(re.split(r",\s*", found[1])) <= family.AXIOMS):
        raise ValueError("number inductive audit drift: " + ran.log[:1000])
    return outer_left, names, ran.cpu, ran.peak


def prove(request: dict) -> dict:
    graph, model, axis = request["graph"], request["model"], request["axis"]
    name, lo, hi = axis["name"], axis["low"], axis["high"]
    if not all(re.fullmatch(r"\w+", item) for item in (model, name)):
        raise check.Refusal("unsupported identifier")
    lean = check.compiler()
    lib = check.library(lean)
    with tempfile.TemporaryDirectory() as directory:
        folder = Path(directory)
        lab = family.Family(lib.parent, folder / "family", lean, Path())
        lab.lib = library(lean, lib)
        anchor_defs = ""
        if axis["unset"]:
            (lab.out / "original.json").write_text(json.dumps(graph))
            graph, anchor_defs = anchor(graph, model, name, lo, hi is None)
        graph, inductive_info = expand_inductive(lab, graph, model)
        data = json.dumps(graph).encode()
        source = Path(graph["entry"])
        if hi is not None:
            numeric = number.Lab(lib.parent, folder / "number", lean, Path())
            numeric.lib = lab.lib
            (numeric.out / "write.lean").write_text("import NumberHint\ndef main := F0.V11.Number.Make.main\n")
            if anchor_defs:
                (numeric.out / "original.json").write_bytes((lab.out / "original.json").read_bytes())
            if inductive_info is not None:
                (numeric.out / "base.json").write_bytes((lab.out / "base.json").read_bytes())
            numeric_binding = ""
            if anchor_defs and inductive_info is None:
                numeric_binding = (anchor_defs.replace('"original.json"', '"../original.json"')
                                   + "\nexample : r.graph = anchored := rfl\n")
            req = number.Request(source, model, name, lo, hi)
            result = numeric.attempt("job", req, graph=data, binding=numeric_binding)
            if result.outcome != "open":
                audit = (numeric.out / "job/Audit.log").read_text()
                proof_log = (numeric.out / "job/Proof.log").read_text()
                witness = None
                if result.outcome == "violation":
                    witness = dict(trace=result.cert["trace"], failure=result.cert["failure"])
                left = omissions(audit)
                steps = []
                if "CountClaim" in proof_log:
                    claimed = family.Said.read("r", proof_log)
                    left = claimed.scope.split() if claimed.scope != "-" else []
                    steps = claimed.steps.split()[1:]
                else:
                    # A printer change must never hide a projected claim.
                    text = "import Proof\nexample : r.scope = " + family.covers(" ".join(left) or "-") + " := rfl\n"
                    matched = numeric.compile("Coverage", text, numeric.out / "job")
                    if matched.code:
                        raise ValueError("number coverage drift: " + matched.log[:500])
                inductive_names: list[str] = []
                cpu, peak = result.cpu, result.peak
                if inductive_info is not None:
                    left, inductive_names, extra_cpu, extra_peak = audit_inductive_number(
                        numeric, req, result, proof_log, left, anchor_defs, inductive_info)
                    cpu += extra_cpu
                    peak = max(peak, extra_peak)
                # Earlier proposal diagnostics do not describe the audited proof.
                return dict(outcome=result.outcome, method="induction", detail=result.said.splitlines()[-1],
                            cpu=cpu, peak=peak, omissions=left,
                            **({"witness": witness} if witness else {"inductive": inductive_names, "steps": steps}))
            # readS starts with readC. A confirmed in-domain binder gap blocks both.
            if lo == 0 or result.binder_gap:
                raise check.Refusal(result.said)
        try:
            return symbolic(lab, family.Request(source, model, name, lo, hi), data, anchor_defs, inductive_info)
        except check.Refusal as error:
            if hi is not None:
                raise check.Refusal(f"{result.said}, {error}") from error
            raise


def main() -> None:
    check.supervised()
    raw = sys.stdin.buffer.read()
    request = json.loads(raw)
    try:
        with contextlib.redirect_stdout(sys.stderr):
            answer = prove(request)
    except check.Refusal as error:
        answer = dict(outcome="open", reason=str(error))
    print(json.dumps(dict(request=hashlib.sha256(raw).hexdigest(), axis=request["axis"], result=answer)))


if __name__ == "__main__":
    main()
