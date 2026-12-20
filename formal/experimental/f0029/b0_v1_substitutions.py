"""Private #605 controls. Never run a provider or write a claim."""
from __future__ import annotations

from collections.abc import Iterator
from copy import deepcopy
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
receipts = runpy.run_path(str(HERE / "rust_search_receipts.py"))
require = receipts["require"]
gate = runpy.run_path(str(HERE.parents[2] / "ci/experimental/f0029/gate.py"))
VERIFY = "RustSearchVerify.lean"
ORDER = "unsupported: nested action continuation (#608)"


def cases(proofs: Path) -> Iterator[tuple[dict, str, str | None]]:
    for packet, label, reason in receipts["b0_mutations"](proofs):
        # The source path checks the independent written inventory in sourceOK.
        if label in {"B0 collapsed occurrence", "B0 changed declaration site"}:
            reason = "B0 source receipt"
        yield packet, label, reason
    for model, other in (("b0_safe", "b0_bad"), ("b0_bad", "b0_safe")):
        original = json.loads((proofs / model / "rust-run.json").read_bytes())
        nested = deepcopy(original)
        ir = nested["program"]
        action = ir["actions"][ir["model"]["next"]]
        bind = {"Bind": {"local": 0, "action": ir["model"]["init"], "args": [], "then": "Stop"}}
        action["body"] = {"Any": [action["body"], bind]}
        yield nested, model + " nested continuation", ORDER

        # A fully consistent new nonce passes observation checks. Only the
        # equality with the previously proved packet can reject this input.
        nonce = json.loads((proofs / other / "rust-run.json").read_bytes())["requested"]["run"]
        require(nonce != original["requested"]["run"], "expected distinct invocations")
        for key in ("requested", "observed", "origin"):
            if original[key] is not None:
                original[key]["run"] = nonce
        yield original, model + " crossed invocation", None


def trials(mode: str, proofs: Path, out: Path) -> None:
    require(mode in {"stage", "check"}, "expected stage or check")
    if mode == "stage":
        out.mkdir(mode=0o700)
    first, body = (HERE / VERIFY).read_bytes().split(b"\n", 1)
    require(first == b"import InstanceRustInventory", "unexpected gate")
    template = b"import B0V1Kernel\n" + body
    mutations = list(cases(proofs))
    require(len(mutations) == 10, "missing substitution case")
    for i, (packet, label, reason) in enumerate(mutations):
        model = packet["requested"]["model"]
        require(model in {"b0_safe", "b0_bad"}, "unexpected model")
        parent = proofs / model
        require((parent / VERIFY).read_bytes() == template, "changed gate body")
        require((parent / "B0V1Kernel.olean").is_file() and
                (parent / "RustSearchVerify.olean").is_file(), "missing original proof")
        trial = out / f"{model}-{i}"
        data = json.dumps(packet).encode()
        if mode == "stage":
            trial.mkdir(mode=0o700)
            (trial / VERIFY).write_bytes(template)
            (trial / "rust-run.json").write_bytes(data)
            continue
        require((trial / VERIFY).read_bytes() == template and
                (trial / "rust-run.json").read_bytes() == data, "changed trial input")
        require(not (trial / "claim.json").exists() and
                not (trial / "RustSearchVerify.olean").exists(), "substitution produced output")
        log = (trial / "RustSearchVerify.log").read_text().strip()
        code = json.loads(log.splitlines()[-1])["exit"]
        # An earlier quotation error can also cause the kernel equality to
        # fail during error recovery. Require the intended first diagnostic.
        first_error = next((line.split("error: ", 1)[1] for line in log.splitlines()
                            if "error: " in line), None)
        if reason is None:
            require(first_error == "(kernel) let-declaration type mismatch 'same'",
                    f"{label}: failed before the kernel comparison")
            gate["check_result"]("RustSearchVerify", code, log, True)
        else:
            require(code == 1 and first_error == reason, f"{label}: unexpected refusal")
        print(f"rejected {label}")


if __name__ == "__main__":
    trials(sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]))
