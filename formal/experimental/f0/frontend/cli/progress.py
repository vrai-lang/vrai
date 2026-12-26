"""Run the experimental fair progress selector on the request's graph, in an isolated job."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "v11_progress/auto"))
import propose  # noqa: E402


def main() -> None:
    build, lean = map(Path, sys.argv[1:])
    job = Path.cwd()
    native = job / "native"
    paths = dict(build=build, out=job, lean=lean, writer=native / "symhint",
                 progress_writer=native / "progresshint", dump=Path("-"))
    if propose.prove["SAMPLE"]:
        raise ValueError("sampled proof")
    request = propose.Request((job / "graph.json").read_bytes(), (job / "model").read_text())
    proof = propose.Auto(request, "request0", paths, proposer=propose.Proposer(native, paths))
    row = proof.run_it()
    if row["outcome"] != "won":
        print(f"{row['blame']}: {row['detail']}"[:400])
        return
    if (proof.dir / "graph.json").read_bytes() != request.graph:
        raise ValueError("progress source drift")
    digest = (job / "request").read_text()
    result = dict(status="verified-full", progress=dict(request=digest, properties=len(proof.found["properties"]),
                                                        strong=[strong for strong, _ in proof.found["clauses"]]))
    if proof.edges:
        result["step_properties"] = dict(position=proof.setting["position"], names=proof.setting["names"])
    origin = {"guessed": "proposed", "declared": "declared"}[proof.record["invariant"]]
    receipt = dict(statement="ProgressStatementV11.Claim", request=digest, invariants=origin)
    (job / "audited.json").write_text(json.dumps(dict(result, receipt=receipt, semantics="v1.1", engine="induction")))


if __name__ == "__main__":
    main()
