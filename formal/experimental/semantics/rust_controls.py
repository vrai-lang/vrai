"""Check the Rust engine's outcome on every semantics fixture against a checked-in record,
and tie the source semantics' admission of effect models to Rust's.

Usage: python3 -B rust_controls.py SPOCK            check
       python3 -B rust_controls.py SPOCK --record   rewrite fixtures/rust_outcomes.json and
                                                    SemAdmission.lean

`SPOCK` is the `spock` binary. Each model's outcome is reduced to its kind and the part the
Lean controls rely on: the distinct state count for `ok`, the failing predicate for an
invariant, the length of a counterexample trace, and the message for an error. The record is
reviewed by hand when it changes; the effects pilot's entries are the Rust half of its
controls (`SemEffectControls`, `SemEffectLink`). The record also holds spock's exit code.

Admission: for every fixture and corpus effect model, Rust admits a model unless it rejects it
statically (an error with no runtime cause). `SemAdmission.lean` states, for each, that `load`
does not refuse (it is ready, or stops at a failure found while loading) exactly when Rust
admits it, except for the models in `EXCEPTIONS`, which load refuses on purpose (each with its
reason). For a model that binds an effect it is exact: `load` is ready when Rust admits, and
otherwise refuses by the handle discipline or the record-literal check. The check fails if `SemAdmission.lean` is not what this script generates from Rust's
outcomes, and the Lean gate proves it.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
FIXTURES = HERE / "fixtures"
RECORD = FIXTURES / "rust_outcomes.json"
ADMISSION = HERE / "SemAdmission.lean"

sys.path.insert(0, str(HERE))
from fixtures import SOURCES, SPECS  # noqa: E402

# Models load refuses although Rust admits them: the handle discipline's boundary.
EXCEPTIONS = {
    ("counters_branch.spock", "branch"): "handle discipline: an operation inside an `if` branch",
    ("var_key_param_rebound.spock", "good"): "handle discipline: a key parameter rebound by a `let`",
    ("var_fn_state_unused.spock", "good"): "handle discipline: a state parameter, even in an unused function",
    ("var3_v05_computed_key.spock", "good"): "handle discipline: a key bound by a `let`",
    ("var3_v11_shadow_param_tuple.spock", "good"): "handle discipline: a key parameter rebound by a `let`",
    ("var4_one_of_literal_after.spock", "good"):
        "handle discipline: `one_of` after an operation, even over a nonempty literal set",
    ("bits.spock", "xor"): "fixed-width integers are not read",
    ("bits.spock", "shl"): "fixed-width integers are not read",
    ("bits.spock", "shr"): "fixed-width integers are not read",
    ("computed.spock", "computed"): "range bounds that are not literals are not read",
    ("rec_other.spock", "m"): "records other than the state and handler structs are not read",
    # The single-file frame checks names before any generic instantiation.
    ("var7_names_generic.spock", "m"): "a generic struct and a later ordinary struct share a name",
    ("var7_names_generic_field.spock", "m"): "duplicate stored fields in an unused generic struct",
    ("var7_names_generic_method.spock", "m"): "duplicate parameters in an unused generic impl",
    ("var7_recv_generic_unused.spock", "m"): "unbound self in an unused generic impl",
    ("var7_recv_next_state.spock", "m"): "the step evaluator requires an explicit receiver",
    # Rust keeps the last local interface. Frame admission requires a unique declaration.
    ("var7_registry_bound_duplicate_bad.spock", "m"): "last declaration hides an invalid operation",
    ("var7_registry_duplicate_effect.spock", "m"): "last declaration hides a missing implementation",
    ("var7_registry_shadow_first.spock", "m"): "last declaration hides a different operation set",
    ("var7_registry_identical.spock", "m"): "two identical interfaces with one name",
    ("var7_registry_unused.spock", "m"): "duplicate unused interface",
    # The frame never consults Rust's generic instance resolver, even for unused storage.
    ("var7_stored_one.spock", "m"): "stored generic instance with one implementation",
    ("var7_stored_after.spock", "m"): "stored generic instance with a later implementation",
    ("var7_stored_generic.spock", "m"): "generic storage in an uninstantiated struct",
    # Discovery must refuse an incomplete reference list even for valid source.
    ("var7_shared_template_depth64_ok.spock", "m"): "template reference depth exhausted",
    ("var7_shared_containment_exhausted_independent.spock", "m"): "template reference depth exhausted",
    # A parameter in an endpoint requires substitution even if this
    # particular model supplies only finite arguments.
    ("var7_shared_containment_valid_single.spock", "m"): "parameter in a template bound",
    ("var7_shared_containment_valid_multiple.spock", "m"): "parameter in a template bound",
    ("var7_shared_containment_valid_indirect.spock", "m"): "parameter in a template bound",
}


# The restricted reader has no evidence for specialization or delayed
# dispatch. List each intentional loss explicitly so new valid inputs
# still have to agree without a blanket exemption for their syntax.
MONOMORPHIC_REFUSALS = {
    "var7_feat_generic_impl.spock",
    "var7_head_generic.spock",
    "var7_head_generic_alias.spock",
    "var7_head_impl_bool.spock",
    "var7_head_impl_int.spock",
    "var7_head_impl_map.spock",
    "var7_head_impl_nat.spock",
    "var7_head_impl_option.spock",
    "var7_head_impl_seq.spock",
    "var7_head_impl_set.spock",
    "var7_head_inherent.spock",
    "var7_head_struct_result.spock",
    "var7_impl_alias_owner.spock",
    "var7_impl_dual_first.spock",
    "var7_impl_dual_last.spock",
    "var7_impl_owner_before.spock",
    "var7_impl_state_before.spock",
    "var7_impl_unused_generic.spock",
    "var7_law_generic_ok.spock",
    "var7_registry_arity_ok.spock",
    "var7_registry_ctor.spock",
    "var7_registry_distinct_generic.spock",
    "var7_registry_label.spock",
    "var7_registry_split_bound.spock",
    "var7_registry_split_reverse.spock",
    "var7_shared_containment_alias_independent.spock",
    "var7_shared_containment_domain_independent.spock",
    "var7_shared_containment_first_independent.spock",
    "var7_shared_containment_last_independent.spock",
    "var7_shared_containment_lower_independent.spock",
    "var7_shared_containment_named_independent.spock",
    "var7_shared_containment_nested_independent.spock",
    "var7_shared_containment_positional_independent.spock",
    "var7_shared_containment_record_independent.spock",
    "var7_shared_containment_transitive_independent.spock",
    "var7_shared_containment_unrelated.spock",
    "var7_shared_containment_unused.spock",
    "var7_shared_fragment_alias_unused.spock",
    "var7_shared_fragment_builtin_unused.spock",
    "var7_shared_fragment_dormant.spock",
    "var7_shared_fragment_finite.spock",
    "var7_shared_sweep_box_ok.spock",
    "var7_shared_sweep_deferred_impl.spock",
    "var7_shared_sweep_deferred_record.spock",
    "var7_shared_sweep_deferred_variant.spock",
    "var7_shared_sweep_generic_ok.spock",
    "var7_shared_sweep_generic_result_ok.spock",
    "var7_shared_sweep_path_ok.spock",
    "var7_shared_sweep_sum_ok.spock",
    "var7_shared_template_alias_ok.spock",
    "var7_shared_template_arity_ok.spock",
    "var7_shared_template_bare_ok.spock",
    "var7_shared_template_dependent_ok.spock",
    "var7_shared_template_depth4_ok.spock",
    "var7_shared_template_indirect_ok.spock",
    "var7_shared_template_map_ok.spock",
    "var7_shared_template_option_ok.spock",
    "var7_shared_template_result_ok.spock",
    "var7_shared_template_seq_ok.spock",
    "var7_shared_template_set_ok.spock",
    "var7_shared_template_variant_ok.spock",
    "var7_site_alias_template.spock",
    "var7_site_builtin.spock",
    "var7_site_builtin_template.spock",
    "var7_site_generic_impl.spock",
    "var7_stored_dual_ok.spock",
    "var7_stored_ordinary.spock",
    "var7_stored_unselected.spock",
    "var7_stored_unused.spock",
}
EXCEPTIONS.update({(name, "m"): "outside monomorphic fragment" for name in MONOMORPHIC_REFUSALS})


def outcome(line: dict) -> dict:
    o = line["outcome"]
    got = {"kind": o["kind"]}
    if o["kind"] == "ok":
        got["distinct"] = line.get("distinct")
    elif "name" in o:
        got["name"] = o["name"]
    if o["kind"] != "ok" and line.get("trace"):
        got["trace"] = len(line["trace"])
    if "message" in o:
        # Rust names the first state field it finds holding an instance, in
        # an order that varies between runs, so the field's name is not recorded.
        got["message"] = re.sub(r"(\w+ holds a \w+ in )\w+([:,])", r"\1a field\2", o["message"])
    if "cause" in o:
        got["cause"] = o["cause"]
    return got


def run(spock: str, cwd: Path, name: str) -> dict:
    proc = subprocess.run([spock, "check", name, "--json"], cwd=cwd,
                          capture_output=True, text=True, timeout=600)
    models = {"exit": proc.returncode}
    for raw in proc.stdout.splitlines():
        try:
            line = json.loads(raw)
        except json.JSONDecodeError:
            continue
        if isinstance(line, dict) and "outcome" in line:
            models[line["model"]] = outcome(line)
    return models


def sources() -> list[tuple[str, Path, str]]:
    """Every fixture, and the corpus effect models, as (graph, directory, file)."""
    names = {(d, f): g for g, d, f in SOURCES}
    out = [(names.get((FIXTURES, p.name), ""), FIXTURES, p.name) for p in sorted(FIXTURES.glob("*.spock"))]
    out += [(g, d, f) for g, d, f in SOURCES if d == SPECS and f.startswith("examples/effects/")]
    return out


def admitted(o: dict) -> bool:
    """Rust rejects a model statically with an error that has no runtime cause."""
    return not (o["kind"] == "error" and "cause" not in o)


def admission(seen: dict) -> str:
    rows = []
    for graph, cwd, name in sources():
        if not graph:
            raise SystemExit(f"rust_controls: {name} has no graph in fixtures.py")
        for model, o in sorted(seen[name].items()):
            if model == "exit":
                continue
            why = EXCEPTIONS.get((Path(name).name, model))
            ready = admitted(o) and why is None
            effect = "\neffect " in "\n" + (cwd / name).read_text()
            note = f"  -- exception: {why}\n" if why else ""
            rows.append(f"{note}    ({graph}, {json.dumps(model)}, {'true' if ready else 'false'}, "
                        f"{'true' if effect else 'false'})")
    # Separate kernel reductions bound peak memory as the fixture set grows.
    batches = []
    names = []
    for start in range(0, len(rows), 32):
        name = f"batch{len(names)}"
        names.append(name)
        batches += [
            f"private def {name} : List (Surface.Graph × String × Bool × Bool) := [",
            ",\n".join(rows[start:start + 32]),
            "  ]",
            "",
            f"private theorem {name}_ok : {name}.all agreesRow = true := by decide +kernel",
            "",
        ]
    return "\n".join([
        "import SemVerdictControls",
        "",
        "/-! Generated by `rust_controls.py` from Rust's outcomes. Do not edit.",
        "",
        "For every fixture and corpus effect model: `load` does not refuse exactly when the Rust",
        "checker admits the model, except for the models `rust_controls.py` lists as intentional",
        "refusals. -/",
        "",
        "namespace SourceSem.Admission",
        "open SourceSem SourceSem.Fixtures",
        "",
        "/-- `load` refuses (a gap) exactly when the model is not `admitted`. For a model that binds",
        "an effect the outcome is exact: ready when admitted, and when not, a handle-discipline frame",
        "gap or a record literal naming the wrong struct. -/",
        "def agrees (g : Surface.Graph) (m : String) (admitted effect : Bool) : Bool :=",
        "  match load g m, admitted, effect with",
        "  | .ready _ _, true, _ => true",
        "  | .stop _, true, false => true",
        "  | .gap (.frame w), false, true => w.startsWith \"handle discipline: \"",
        "  | .gap (.construct \"record type\" _), false, true => true",
        "  | .gap _, false, false => true",
        "  | _, _, _ => false",
        "",
        "private def agreesRow : Surface.Graph × String × Bool × Bool → Bool",
        "  | (g, m, r, e) => agrees g m r e",
        "",
        *batches,
        "def table := " + " ++ ".join(names),
        "",
        "theorem admission_agrees : table.all (fun (g, m, r, e) => agrees g m r e) = true := by",
        "  change table.all agreesRow = true",
        "  simp [table, " + ", ".join(f"{n}_ok" for n in names) + "]",
        "",
        "/-- Exact boundary on listed effect selections. The flag is the recorded Rust",
        "admission bit after the explicit conservative exclusions. No claim for other inputs. -/",
        "theorem listed_effect_ready_iff {g : Surface.Graph} {m : String} {a : Bool}",
        "    (row : (g, m, a, true) ∈ table) :",
        "    (∃ ctx starts, load g m = .ready ctx starts) ↔ a = true := by",
        "  have h : agrees g m a true = true := List.all_eq_true.mp admission_agrees _ row",
        "  cases hv : load g m <;> cases a <;> simp [agrees, hv] at h ⊢",
        "",
        "end SourceSem.Admission",
        "",
        "#print axioms SourceSem.Admission.admission_agrees",
        "#print axioms SourceSem.Admission.listed_effect_ready_iff",
        "",
    ])


def main() -> int:
    if len(sys.argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    spock, record = sys.argv[1], sys.argv[2:] == ["--record"]
    seen = {name: run(spock, cwd, name) for _, cwd, name in sources()}
    if record:
        RECORD.write_text(json.dumps(seen, indent=1, sort_keys=True) + "\n")
        ADMISSION.write_text(admission(seen))
        return 0
    want = json.loads(RECORD.read_text())
    bad = False
    for name in sorted(set(want) | set(seen)):
        if want.get(name) != seen.get(name):
            print(f"rust_controls: {name}: recorded {want.get(name)}, now {seen.get(name)}", file=sys.stderr)
            bad = True
    if not bad and ADMISSION.read_text() != admission(seen):
        print("rust_controls: SemAdmission.lean is not what Rust's outcomes give", file=sys.stderr)
        bad = True
    if not bad:
        print(f"rust_controls: {len(seen)} fixtures as recorded, admission table current")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
