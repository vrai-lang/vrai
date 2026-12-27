from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check
from exercise import CONSENT_REQUIRED, PARTIES, PAST, RINGS

if TYPE_CHECKING:
    from exercise import Exercise


def symbolic_continuation(exercise: Exercise) -> None:
    """Check the command, then force induction on the small controls without the invariant proposer."""
    from test_corpus import corpus

    parties = exercise.run(PARTIES, "three_participants", "verified-full", keep_receipt=True)
    assert parties["engine"] == "induction" and "scope" not in parties, parties
    assert [(c["position"], c["index"]) for c in parties["continuation"]] == [(3, 0)] * 3 + [(3, 1)]
    corpus["parity"]((PARTIES, "three_participants"), parties)

    # Constrained steps and the graph with expanded induction declarations
    # need their own continuation argument. Keep both settings in scope.
    ring, _ = exercise.job("constrained-fairness", RINGS, "small", propose=False, engine=PAST)
    check.compile_module(exercise.lean, exercise.lib, ring, "Propose")
    assert not json.loads((ring / "plan.json").read_bytes())["continuation"]
    assert check.scope_at(ring) == dict(omitted=[["fairness", 5]], constraints=[["constraints", 9]], pending=[])

    source = "formal/experimental/f0/frontend/cli/continuation.spock"
    graph = exercise.graph(source)

    def checked(model: str, consent: bool = True) -> dict:
        return exercise.finite(dict(graph=graph, model=model, engine=PAST, consent=consent, limit=1))

    both = checked("both", False)
    assert both["status"] == "verified-full" and both["engine"] == "induction", both
    assert [c["strong"] for c in both["continuation"]] == [False, True], both
    more = checked("more")
    assert more["status"] == "verified-projected" and more["scope"]["omitted"] == [["expect", 4]], more
    for model in ("trapped", "faulty", "incompatible"):
        left = checked(model)
        assert left["status"] == "verified-projected" and left["scope"]["omitted"] == [["fairness", 2]], left
        assert "continuation" not in left and left["engine"] == "induction", left
    refused = checked("trapped", False)
    assert refused["status"] == "unverified" and refused["reason"] == CONSENT_REQUIRED, refused

    # Keep the genuine safety induction for blocked next. Supply the service
    # certificate for next with an exit from 2. Lean must reject that exit.
    good, _ = exercise.job("serve", source, "both", engine=PAST)
    bad, _ = exercise.job("blocked", source, "trapped", propose=False)
    inputs = check.stage(bad, dict(graph=graph, model="trapped", engine=PAST, consent=True, limit=1), plain=True)
    check.propose(exercise.lean, exercise.lib, bad, inputs)
    certificate = json.loads((bad / "sym.json").read_bytes())
    offer = json.loads((good / "sym.json").read_bytes())
    certificate.update({k: v for k, v in offer.items() if k == "clauses" or k.startswith("serve")})
    (bad / "sym.json").write_text(json.dumps(certificate))
    (bad / "continuation.symbolic").write_text("true")
    plan = bad / "plan.json"
    plan.write_text(json.dumps(dict(json.loads(plan.read_bytes()), continuation=True)))
    try:
        check.prove(exercise.lean, exercise.lib, bad, inputs)
    except check.Refusal as error:
        assert str(error).startswith("Part"), error
        assert any("Progress.serveTask" in p.read_text() for p in bad.glob("Part*.log")), error
    else:
        raise AssertionError("a change outside next was accepted")
