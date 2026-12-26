"""Run the experimental fair progress selector on the request's graph, in an isolated job."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "v11_progress/auto"))
import fair  # noqa: E402


def main() -> None:
    build, lean = map(Path, sys.argv[1:])
    job = Path.cwd()
    native = job / "native"
    paths = dict(build=build, out=job, lean=lean, writer=native / "symhint",
                 progress_writer=native / "progresshint", dump=Path("-"))
    if fair.filtered.prove["SAMPLE"]:
        raise ValueError("sampled proof")
    request = fair.auto["Request"]((job / "graph.json").read_bytes(), (job / "model").read_text())
    constrained = json.loads((job / "constrained").read_bytes())
    try:
        proof = fair.prove(paths, fair.Proposer(native, paths), 0, request, constrained)
    except (fair.filtered.Open, fair.auto["Exhausted"]) as error:
        print(str(error)[:400])
        return
    if (proof.dir / "graph.json").read_bytes() != request.graph:
        raise ValueError("progress source drift")
    said = proof.asks
    digest = (job / "request").read_text()
    # The safety scope and step table are arguments of the audited source theorems.
    # A filtered response is additional evidence beside that scope, never a full verdict.
    if constrained:
        scope = dict(omitted=said["omitted"], constraints=said["constraints"], pending=[])
        result = dict(status="verified-projected", scope=scope,
                      response=dict(request=digest, properties=proof.found["count"], strong=[proof.found["strong"]]))
        statement, origin = "FilterStatementV11.Claim", "declared"
    else:
        result = dict(status="verified-full", progress=dict(request=digest, properties=len(proof.found["properties"]),
                                                            strong=[strong for strong, _ in proof.found["clauses"]]))
        if proof.edges:
            result["step_properties"] = dict(position=proof.setting["position"], names=proof.setting["names"])
        statement = "ProgressStatementV11.Claim"
        origin = {"guessed": "proposed", "declared": "declared"}[proof.record["invariant"]]
    receipt = dict(statement=statement, request=digest, invariants=origin)
    (job / "audited.json").write_text(json.dumps(dict(result, receipt=receipt, semantics="v1.1", engine="induction")))


if __name__ == "__main__":
    main()
