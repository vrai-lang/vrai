"""Exercise atom lists and composed requests outside the flat language matrix."""
from __future__ import annotations

import json
import subprocess
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def type_bindings(exercise: Exercise) -> None:
    from exercise import SLOT

    atoms = "formal/experimental/f0/frontend/cli/type_atoms.spock"
    labels = "formal/experimental/f0/frontend/cli/type_labels.spock"
    instance = "formal/experimental/f0/frontend/cli/type_instance.spock"
    callback = "formal/experimental/f0/frontend/cli/type_callback.spock"
    for source, good, bad, predicate in (
        (labels, "separate_ok", "same_role", "separate"),
        (atoms, "pair", "single", "enough"),
        (callback, "applied_ok", "applied_bad", "applied"),
        (instance, "unit_tick", "double_tick", "small"),
    ):
        assert exercise.report(source, good)["outcome"] == {"kind": "ok"}
        verified = exercise.run(source, good, "verified-full", room=())
        report = exercise.report(source, bad)
        assert report["outcome"] == {"kind": "invariant", "name": f"State::{predicate}"}, report
        result = exercise.run(source, bad, "refuted", room=())
        for answer in (verified, result):
            if source == instance:
                assert answer["handlers"] == [dict(effect="Counter", handler="Cell", position=0)], answer
            if source == callback:
                assert [c["function"] for c in answer["generics"]["copies"]] == ["apply"], answer
        assert result["failure"] == SLOT and result["states"] == len(report["trace"]) == 2, result

    # The same labels occur in opposite orders in the two domains.
    assert exercise.report(labels, "same_node")["outcome"] == {"kind": "invariant", "name": "State::separate"}
    same_node = exercise.run(labels, "same_node", "refuted", room=())
    assert same_node["failure"] == SLOT and same_node["states"] == 2, same_node

    ambiguous = exercise.mutate("ambiguous.spock", labels,
                                ("const Source: Node;", "const Source: Node; const Equal: Bool;"),
                                ("const Source = left;", "const Source = left; const Equal = left == right;"))
    refused = exercise.run(ambiguous, "separate_ok", "unverified", room=(), cwd=exercise.home)
    assert "left" in refused["reason"], refused
    outside = exercise.mutate("outside.spock", labels,
                              ("const Source: Node;", "const Source: Node = left;"),
                              ("const Source = left;", ""))
    denied = exercise.run(outside, "separate_ok", "unverified", room=(), cwd=exercise.home)
    assert "left" in denied["reason"], denied

    # Only the model names atoms, also where a label belongs to a single domain.
    unique = exercise.mutate("unique.spock", labels,
                             ("const Source: Node;", "const Source: Node = only_node;"),
                             ("type Node = {left, right};", "type Node = {only_node, left, right};"),
                             ("const Source = left;", ""))
    denied = exercise.run(unique, "separate_ok", "unverified", room=(), cwd=exercise.home)
    assert "only_node" in denied["reason"], denied

    # Leaving the type abstract is a lowering refusal, never a counterexample.
    unbound = exercise.mutate("unbound_node.spock", atoms, ("type Node = {left, right};", ""))
    graph = json.loads(subprocess.check_output([exercise.dump, unbound], cwd=exercise.home))
    assert "needs atoms for Node" in graph["lowered"]["pair"], graph["lowered"]
    refused = exercise.run(unbound, "pair", "unverified", room=(), cwd=exercise.home)
    assert "needs atoms for Node" in refused["reason"], refused
    raw = exercise.finite(dict(graph=exercise.graph(unbound, exercise.home), model="pair", consent=True, limit=10_000))
    assert raw["status"] == "unverified" and "atom domain" in raw["reason"], raw
