from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


def inductive(exercise: Exercise) -> None:
    """Engine invariant order, including predicates listed only in inductive."""
    source = "formal/experimental/f0/frontend/cli/inductive.spock"
    # Range checking takes slot zero on this bounded state.
    for model, states, slot, kind in [
            ("bad_start", 1, 1, "predicateFalse"), ("bad_step", 3, 1, "predicateFalse"),
            ("mixed", 3, 2, "predicateFalse"), ("original", 1, 1, "predicateFalse"),
            ("fault", 3, 1, "predicateFault")]:
        found = exercise.run(source, model, "refuted")
        assert found["states"] == states and found["failure"] == {kind: {"slot": slot}}, found
        assert found["scope"]["omitted"] == [], found
    for model in ("only", "override"):
        found = exercise.run(source, model, "verified-full")
        assert found["inductive"] == dict(position=2, names=["valid"]), found
    # A constraint cannot hide the bad destination and justify a safety proof.
    blocked = exercise.run(source, "boundary", "unverified")
    assert blocked["reason"].startswith("hidden: "), blocked

    red = exercise.run("spock/redteam/repros/smt/p3_inductive_unchecked_by_check.spock", "lemma_only", "refuted")
    assert red["states"] == 5 and red["failure"] == {"predicateFalse": {"slot": 1}}, red

    job, inputs = exercise.job("inductive-source", source, "only")
    check.prove(exercise.lean, exercise.lib, job, inputs)
    assert check.inspect_job(exercise.lean, exercise.lib, job, inputs)["status"] == "verified-full"
    packet = (job / "packet.json").read_bytes()
    for label, listing in [("missing", None), ("moved", dict(position=3, names=["valid"])),
                           ("renamed", dict(position=2, names=["low"]))]:
        (job / "packet.json").write_text(json.dumps(dict(json.loads(packet), inductive_=listing)))
        exercise.rejected(label, "Audit failed", check.compile_module, exercise.lean, exercise.lib, job, "Audit")
        assert "evidence drift" in (job / "Audit.log").read_text()
    (job / "packet.json").write_bytes(packet)
    # Same name, position and inventory, different predicate body. The very same inner
    # proof still passes. Binding it to this source must fail in the kernel.
    broken = exercise.mutate("other-source.spock", source, ("self.n <= 3", "self.n <= 0"))
    changed = exercise.graph(broken, exercise.home)
    (job / "original.json").write_text(json.dumps(changed))
    (job / "audited.json").unlink(missing_ok=True)
    exercise.rejected("swapped source", "Audit failed", check.compile_module, exercise.lean, exercise.lib, job, "Audit")
    log = (job / "Audit.log").read_text()
    assert "(kernel)" in log and not (job / "audited.json").exists(), log
