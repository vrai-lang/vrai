"""One supervised, graph-bound family proof. No benchmark tables or model-specific inputs."""
from __future__ import annotations

import contextlib
import copy
import errno
import hashlib
import json
import re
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
example : r.graph = anchored := rfl
"""


def compile_proof(lab: family.Family, name: str, text: str) -> family.Ran:
    ran = lab.compile(name, text)
    if ran.code:
        why = re.search(r"error[^:]*: (.*)", ran.log)
        raise check.Refusal(why[1] if why else ran.log[:1000])
    return ran


def omissions(text: str) -> list[str]:
    return [f"{key}@{index}" for key, index in re.findall(r'\("?([\w]+)"?, (\d+)\)', text)]


def symbolic(lab: family.Family, req: family.Request, graph: bytes, binding: str) -> dict:
    """Re-state the exact source, model, axis, bounds and coverage in Lean before accepting."""
    (lab.out / "r.json").write_bytes(graph)
    model, name = req.model, req.kind
    counted = req.high is not None
    header = "import CanonicalQuote\n" + (family.COUNT if counted else family.HEADER)
    read = lab.count("r", req, "count_read") if counted else lab.read("r", model, name)
    parsed = compile_proof(lab, "Read", header + read + "#check @r.claimed\n")
    equality = 'example : r.graph = (inputGraph% "r.json") := rfl\n' + binding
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
                    steps=said.steps.split()[1:] if counted else [],
                    omissions=scope.split() if scope != "-" else [])
    raise check.Refusal(", ".join(reasons))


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
        binding = ""
        if axis["unset"]:
            (lab.out / "original.json").write_text(json.dumps(graph))
            graph, binding = anchor(graph, model, name, lo, hi is None)
        data = json.dumps(graph).encode()
        source = Path(graph["entry"])
        if hi is not None:
            numeric = number.Lab(lib.parent, folder / "number", lean, Path())
            numeric.lib = lab.lib
            (numeric.out / "write.lean").write_text("import NumberHint\ndef main := F0.V11.Number.Make.main\n")
            if binding:
                (numeric.out / "original.json").write_bytes((lab.out / "original.json").read_bytes())
            req = number.Request(source, model, name, lo, hi)
            result = numeric.attempt("job", req, graph=data, binding=binding.replace('"original.json"', '"../original.json"'))
            if result.outcome != "open":
                audit = (numeric.out / "job/Audit.log").read_text()
                witness = None
                if result.outcome == "violation":
                    witness = dict(trace=result.cert["trace"], failure=result.cert["failure"])
                left = omissions(audit)
                steps = []
                if "CountClaim" in (numeric.out / "job/Proof.log").read_text():
                    claimed = family.Said.read("r", (numeric.out / "job/Proof.log").read_text())
                    left = claimed.scope.split() if claimed.scope != "-" else []
                    steps = claimed.steps.split()[1:]
                else:
                    # A printer change must never hide a projected claim.
                    text = "import Proof\nexample : r.scope = " + family.covers(" ".join(left) or "-") + " := rfl\n"
                    matched = numeric.compile("Coverage", text, numeric.out / "job")
                    if matched.code:
                        raise ValueError("number coverage drift: " + matched.log[:500])
                # Earlier proposal diagnostics do not describe the audited proof.
                return dict(outcome=result.outcome, method="induction", detail=result.said.splitlines()[-1],
                            cpu=result.cpu, peak=result.peak, omissions=left,
                            **({"witness": witness} if witness else {"steps": steps}))
            # readS starts with readC. A confirmed in-domain binder gap blocks both.
            if lo == 0 or result.binder_gap:
                raise check.Refusal(result.said)
        try:
            return symbolic(lab, family.Request(source, model, name, lo, hi), data, binding)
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
