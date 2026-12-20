"""Stage only the IR reader, evaluator and experiment alongside the pilot."""
from __future__ import annotations

import hashlib
from pathlib import Path
import runpy
import sys


HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
PACKETS = {
    "two_counters": "12984f3f723781d8dd44deb47aef8fa1ad07d7d770a202f5faca8257d852a54d",
    "init_order": "8371c40783033001b62da82fff920efda934c45f1f70642b7ba78454bd98d7bf",
}


def stage(observed: Path, out: Path) -> None:
    for name, expected in PACKETS.items():
        packet = (observed / f"{name}.json").read_bytes()
        if hashlib.sha256(packet).hexdigest() != expected:
            raise ValueError(f"not the frozen CP4 program and ordered rows for {name}")
        with (out / f"{name}.json").open("xb") as dest:
            dest.write(packet)
    for package, leaves in [("Composed", ["Act"]),
                            ("SpockIR", ["Syntax", "Value", "Json", "ValueJson", "Eval", "Constraint"])]:
        (out / package).mkdir()
        for leaf in leaves:
            path = f"{package}/{leaf}.lean"
            (out / path).write_bytes((FORMAL / package / path).read_bytes())
    # Reuse just the existing IR ToExpr declarations from the reviewed input
    # boundary. The installed checker imports a different source semantics.
    quote = (HERE.parent / "f0029/RustSearchQuote.lean").read_bytes()
    if hashlib.sha256(quote).hexdigest() != "1e41f3ce4e8f656e2985f5babbe7d8962f10fcb1b7a62a8b9c2fcb3f0c045770":
        raise ValueError("review changed IR quotation before reusing it")
    body = quote.decode()
    block = body[body.index("open Lean (Json "):body.index("deriving instance Lean.ToExpr for CertifiedRun.")]
    (out / "CaptureIRQuote.lean").write_text(
        "import SpockIR.ValueJson\nimport Lean.Elab.Deriving.ToExpr\nnamespace EffectsQuote\n" +
        block + "end EffectsQuote\n")
    # Structural equality, including the nominal ids ignored by Val.cmp.
    # Compile the definitions and proofs without the refinement checker.
    equality = (FORMAL / "Cert/Cert/Spock.lean").read_bytes()
    if hashlib.sha256(equality).hexdigest() != "bbdd2e6aaf3dac44b1e9e34e4ca73ec07b865bf7bef324cc658a469edd43fd3a":
        raise ValueError("review changed IR equality before reusing it")
    body = equality.decode()
    block = body[body.index("namespace SpockIR\n"):body.index("\nnamespace SpockCert\n")]
    (out / "CaptureIREq.lean").write_text("import SpockIR.Value\n" + block)
    for path in (HERE / "rust").glob("*.lean"):
        if path.name != "RustRowProbe.lean":
            with (out / path.name).open("xb") as dest:
                dest.write(path.read_bytes())
    imports = runpy.run_path(str(out / "firewall.py"))["imports"]
    for leaf, allowed in {
        "EffectLayout": ["SemSystem", "SpockIR.Eval"],
        "EffectRows": ["EffectLayout"],
        "EffectCapture": ["CaptureIRQuote", "EffectLayout", "EffectGraphs", "ChunkPlan"],
        "EffectFrontiers": ["EffectCapture", "EffectRows", "EffectPlan", "CaptureIREq"],
        "CapturedClosure": ["EffectRows", "IndexedRows"],
        "TwoRustClosure": ["CapturedClosure", "EffectFrontiers"],
        "OrderRustClosure": ["CapturedClosure", "EffectFrontiers"],
        "TransitionCheck": ["EffectRows", "CaptureIREq", "ChunkPlan"],
        "TransitionRows": ["TransitionCheck"],
        "TransitionAgreement": ["TransitionRows", "CapturedClosure", "SpockIR.Constraint"],
        "TwoStepChecks": ["TransitionCheck", "EffectFrontiers"],
        "TwoTransitions": ["TransitionAgreement", "TwoStepChecks", "TwoRustClosure"],
        "OrderStepChecks": ["TransitionCheck", "EffectFrontiers"],
        "OrderTransitions": ["TransitionAgreement", "OrderStepChecks", "OrderRustClosure"],
        "ChangedEdge": ["TransitionAgreement", "OrderRustClosure"],
        "StepControls": ["TransitionRows", "EffectFrontiers"],
    }.items():
        if imports((out / f"{leaf}.lean").read_text()) != allowed:
            raise ValueError(f"unexpected {leaf} imports")


if __name__ == "__main__":
    exporter, observed, out = map(Path, sys.argv[1:])
    runpy.run_path(str(HERE / "stage_effects.py"))["stage"](exporter, out)
    stage(observed, out)
