"""Run the automatic proposer of `v11_sym/auto` on the graph of one request.

    python3 -I -B induction.py BUILD NATIVE LEAN MODEL

check.py starts this in a process of its own, in a directory that has `graph.json`. It leaves `receipt.json` and, if
there is a proposal, `proposal/proposal.json`. Nothing here is trusted: a proposal goes to the same writer, kernel and
audit as any certificate. No option or file says anything about a model.
"""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "v11_sym/auto"))
import propose  # noqa: E402


def main() -> None:
    build, native, lean, model = sys.argv[1:]
    job = Path.cwd()
    paths = propose.setting([build, str(job), lean, "-", native])
    request = propose.Request((job / "graph.json").read_bytes(), model)
    receipt = propose.attempt(request, paths, "proposal", prove_it=False)
    (job / "receipt.json").write_text(json.dumps(receipt, default=str))


if __name__ == "__main__":
    main()
