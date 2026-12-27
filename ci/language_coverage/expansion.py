"""New fixed-instance pairs. The collector receives only entry and model."""
from cases import HERE

# Stable ID, file stem, source predicate, source dependence.
EXERCISES = {
    "Builtin.Max": ("sets", "largest", "The maximum is n, which exceeds one at 2."),
    "Builtin.Min": ("sets", "smallest", "The filter leaves n as the minimum. Only 2 exceeds one."),
    "Builtin.Subsets": ("sets", "power_set", "The singleton and full set are subsets. The pair containing 2 is absent."),
    "Builtin.UnionAll": ("sets", "flattened", "Flattening removes overlap at 0 and 1 but adds 2."),
    "set.is_empty": ("sets", "empty_set", "Only 2 survives the difference."),
    "set.len": ("sets", "set_size", "Repeating either member preserves the size. Adding 2 raises it to three."),
    "method.set.all": ("sets", "every_member", "All members are below two until 2 joins the set."),
    "method.set.any": ("sets", "some_member", "A different member matches each toggle state. Neither matches 2."),
    "method.set.count": ("sets", "member_count", "The predicate counts one, two and then three members."),
    "method.set.filter": ("sets", "kept_members", "The filter keeps 1 on both toggle states and also 2 after the jump."),
    "method.set.flat_map": ("sets", "expanded", "The overlapping images stay within the bound until 2 contributes 3."),
    "method.set.map": ("sets", "images", "Shifting by 0 or 1 stays in bounds. Shifting by 2 produces 3."),
    "Builtin.HasKey": ("maps", "has_key", "Both toggle values are keys. The jump lands on a missing key."),
    "Builtin.Keys": ("maps", "key_set", "The keys include 3 and n. Only 2 falls outside the allowed set."),
    "Builtin.Remove": ("maps", "removed", "Removing either existing key leaves one entry. Removing 2 leaves both."),
    "map.is_empty": ("maps", "empty_map", "Removing both allowed keys leaves an entry only at 2."),
    "map.len": ("maps", "map_size", "Replacing a value preserves two entries. Inserting key 2 adds a third."),
    "map.update": ("maps", "replaced", "The overwritten value stays below two on the toggle and reaches 2 on the jump."),
    "method.map.all": ("maps", "every_entry", "Both values are bounded by their keys until key 1 holds 2."),
    "method.map.any": ("maps", "some_entry", "A matching entry exists for each toggle state but no entry has key 2."),
    "method.map.filter": ("maps", "kept_entries", "Only key 0 survives until the value at key 1 rises to 2."),
    "method.map.map_values": ("maps", "shifted", "The shifted value at key 4 is 2 or 3 on the toggle and 4 after the jump."),
    "method.set.closure": ("relations", "transitive", "A two-edge path connects 3 to 4 through either 0 or 1. Node 2 has no exit."),
    "method.set.domain": ("relations", "sources", "Only the jump adds source 2."),
    "method.set.join": ("relations", "composed", "Either toggle value links the two relations. At 2 the join is empty."),
    "method.set.range": ("relations", "destinations", "The destinations stay in bounds until 2 appears."),
    "method.set.rclosure": ("relations", "reflexive", "The declared nodes gain diagonal edges. Node 2 has none."),
    "method.set.reachable": ("relations", "connected", "Both 0 and 1 reach 4 via 3. Starting at 2 cannot reach 4."),
    "method.set.transpose": ("relations", "reversed", "The reversed edges connect 4 to both toggle values but never to 2."),
    "setting.init": ("settings", "initial_bound", "Reflection fixes the initial 1. Starting at 0 instead reaches 2 on the first step."),
    "setting.next": ("settings", "unit_interval", "From 0 the toggle stays in the unit interval. The jump reaches 2."),
    "setting.invariants": ("settings", "avoids_two", "Stuttering at 0 satisfies the invariant. Jumping to 2 breaks it."),
    "model.extension": ("settings", "near_start", "The child replaces the failing step with a toggle. The grandchild restores it and breaks the inherited bound."),
    "ModelEntry.Spec": ("settings", "stays_small", "Both specs start at 0. Only the second spec supplies a step to 2."),
    "ModelEntry.Const": ("bindings", "narrow", "The first step subtracts 0 from WIDTH. A binding of 1 satisfies the bound and 2 breaks it."),
    "Domain.In": ("quantified_domains", "member", "The set contains witnesses for 0 and 1 but none for 2."),
    "Domain.Seq": ("quantified_domains", "repeated", "Counting both occurrences gives 0 or 2 on the toggle and 4 on the jump."),
    "Domain.Type": ("quantified_domains", "typed", "Both Boolean values are needed to cover the toggle. Neither gives 2."),
    "Quant.All": ("quantified_domains", "universal", "Both pairs sum to 1. At 2 the universal bound fails."),
    "Quant.Exists": ("quantified_domains", "witness", "A different tuple witnesses each toggle state. No tuple starts with 2."),
    "Quant.Choose": ("quantified_domains", "chosen", "Each state has one choice. Only the choice at 2 breaks the bound."),
    "Quant.Sum": ("quantified_domains", "total", "The sum is 0 or 3 on the toggle and 6 after the jump."),
    "ExprKind.Index": ("collections", "indexed", "Only index 2 selects false. All three indices are in bounds."),
    "ExprKind.Seq": ("collections", "ordered", "Only the jump produces the forbidden ordered pair."),
    "ExprKind.Set": ("collections", "dedup", "Inserting 0 or 1 leaves the set unchanged. Inserting 2 adds an element."),
    "ExprKind.Map": ("collections", "table", "The map swaps 0 and 1 but fixes 2."),
    "ExprKind.SeqOf": ("collections", "sequence", "The last repeated element maps to 1 or 2 on the toggle and 3 after the jump."),
    "ExprKind.SetOf": ("collections", "image", "The tuple sums include 0 and 1 but exclude 2."),
    "filtered-comprehension": ("collections", "filtered", "Filtering leaves two elements at 0, one at 1 and none at 2."),
    "PathStep.Index": ("collections", "updated", "The indexed update clears slot 2 only on the jump."),
    "ExprKind.SelfValue": ("records", "receiver", "The whole receiver equals the forbidden state only at 2."),
    "ExprKind.Field": ("records", "selected", "The right field exceeds the left only at 2."),
    "ExprKind.Struct": ("records", "built", "Only the record built at 2 equals the forbidden record."),
    "ExprKind.Tuple": ("records", "tupled", "The first tuple component reaches 2 only on the jump."),
    "ExprKind.Component": ("records", "component", "Reading component 1 gives 0 or 1 on the toggle and 2 on the jump."),
    "shorthand": ("records", "shortened", "The shorthand field reads the local value, which is negative only at 2."),
    "spread": ("records", "preserved", "The spread preserves the left field. Only 2 exceeds the new right field."),
    "PathStep.Field": ("records", "replaced", "Updating the left field breaks the ordering only at 2."),
    "Item.Const": ("values", "permitted", "The declared ceiling accepts both 0 and 1 but rejects 2."),
    "ExprKind.If": ("values", "branch", "The toggle uses both arms. At 2 the nonzero arm fails."),
    "BinaryOp.Mul": ("values", "square", "Squaring 0 and 1 preserves them. Squaring 2 gives 4."),
    "BinaryOp.Div": ("values", "half", "Integer halves of 0 and 1 are zero. The half of 2 is one."),
    "BinaryOp.Rem": ("values", "residue", "0 and 1 equal their residues modulo two. 2 has residue zero."),
    "PatternKind.Int": ("values", "matched", "0 and 1 match distinct integer arms. 2 falls through."),
    "Stmt.Let": ("alias_action", "single", "An action binds Pending<Int> to Some(1) or None to alternate 0 and 1. Binding Some(2) breaks the bound."),
    "TypeDef.Alias": ("aliases", "reversed", "Reversed<Int, Bool> puts the counter second. The bound accepts 0 and 1 and fails at 2."),
    "TypeExprKind.Path": ("aliases", "tagged", "Tagged resolves through Reversed at Int and Bool. The Boolean tag records equality to 1 and fails at 2."),
    "Type.Tuple": ("values", "paired", "Destructuring (n, 1) orders the fields at 0 and 1 but reverses them at 2."),
    "ExprKind.Rational": ("decimal", "discounted", "Adding -0.5 to 0 and 1 gives at most one half. At 2 the sum is three halves."),
    "RationalOp.Mul": ("decimal", "scaled", "The rate 1.25e-1 is exactly one eighth. Multiplying by 2 exceeds the bound."),
    "ArithMode.Wrapping": ("byte", "wraps", "254 plus two wraps to zero. From 253 the same addition yields 255."),
    "UseImports.Path": ("imported", "below", "The qualified imported bound accepts 0 and 1 but rejects 2."),
    "flag.experimental-struct-lets": ("destructure", "extracted", "A struct let reads the reachable field at 0, 1 and the failing 2."),
    "fair.visits": ("visits", "visits", "Weak fairness forces visits to 0 and 1. The jump cycle visits only 0 and 2."),
    "constrained.fair.visits": ("visits", "bounded", "The constraint excludes the jump to 2. The admitted toggle visits 1. The broken cycle alternates between 0 and -1."),
}


def additions():
    return {key: tuple((str(HERE / (stem + ".spock")), name + suffix) for suffix in ("_ok", "_bad"))
            for key, (stem, name, _) in EXERCISES.items()}


def files(entry):
    paths = [entry]
    if entry == str(HERE / "imported.spock"):
        paths.append(str(HERE / "bounds.spock"))
    return paths
