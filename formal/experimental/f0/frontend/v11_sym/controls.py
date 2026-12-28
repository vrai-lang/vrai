"""Controls: every rule of the symbolic checker, broken in turn.

    python3 -B controls.py BUILD OUT LEAN DUMP

OUT must not exist yet. The toy model is proved and audited first. Then:

- An `accepted` or `false` control is a theorem `check = true` or `check = false`, by the kernel. Each
  `false` differs from an accepted check, beside it here or in the toy proof, in the one thing it names.
- A `source` control changes one place of `controls/relay.spock` and keeps the certificate. The kernel
  proves which of the two checks is false, and that the other one still holds.
- A `rejected` control passes only if Lean refuses the file with the expected message.
"""
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import toy
from toy import HEADER, HERE, LIMITS, SOURCE, Lean

sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402

RULES = HEADER.replace("Relay", "Rules")
LITERAL = "(.ite (bool true) (bool true) (bool false))"
CONDS = "(.cond .leaf .leaf .leaf)"
POSITIVE = "says .model 0 (.cell 0)"
OLD, NEW = "(pair (.cell 0) (.cell 1))", "(pair (.cell 0) (.val (.int 5)))"
CELLS = "[(.cell 0, .cell 0), (.cell 1, .val (.int 5))]"
TOP = "[⟨top, [(-1, 0)]⟩, ⟨-top, [(1, 0)]⟩]"
GUARD = "(.require (.call 0 [.var 0]) (.ret (.var 0)))"

ONE_TWO = "(.lit (.list [.int 1, .int 2]))"
ZERO_ONE = "(.lit (.list [.int 0, .int 1]))"
BOTH = "(.call 2 [.var 0])"
POSITIVES = "(.move (.split 0) [.move (.vacuous HYP) [], .leaf, .leaf])"
KNOWN = f"(.call (.know true {POSITIVES.replace('HYP', '0')} {POSITIVES.replace('HYP', '1')}))"
EVAL = "(.case (.leaf ()))"
ONE = "(.ret (int 1))"
ZERO = "(.lit (.int 0), none, bool true)"
REST = "(.bind, none, .call 1 [.var 0])"
MATCHES = "(.move (.split 0) [.match_ .leaf, .match_ .leaf, .match_ .leaf])"


def parts(value: str, which: int) -> str:
    """Function 0 of the model as a part of function 2, which is `0 && 1`."""
    return ("Case.check T (fun x (_ : Unit) => Why.check T [] x .model 0 true (.cell 0) (.hyp 0)) 64 "
            f"(ctx [ints] [] [testHyp .model 2 {value} (.cell 0)]) "
            f"(.move (.part 0 0) [.move (.part 0 {which}) [.leaf ()]])")


def total(ds: str, n: int, env: str, e: str, t: str, hyps: str = "[]", want: str = "none") -> str:
    return f"Total.check T .model 64 {want} (ctx {ds} [] {hyps}) {n} {env} {e} {t}"


def wanted(want: str, e: str, t: str, hyps: str = "[]") -> str:
    """The term gives this Boolean, and not just some Boolean."""
    return total("[ints]", 64, "[.cell 0]", e, t, hyps, f"(some {want})")


def why(hyps: str, goal: str, reason: str, ds: str = "[ints, ints]", tables: str = "T [shown]") -> str:
    return f"Why.check {tables} (ctx {ds} [] {hyps}) {goal} {reason}"


def framed(facts: str) -> str:
    """The successor by a frame with a fact, in a context that has these facts."""
    return (f"Why.check fields [above positiveCell] (ctx [ints, ints] {facts} [says .model 0 {OLD}]) "
            f".model 0 true {NEW} (.same 0 0 {CELLS})")


def holes(subs: str, ranges: str, cert: str) -> str:
    return f"runs (ctx []) [] {ONE} {cert} (fills {subs} {ranges})"


def fault(e: str, facts: str) -> str:
    return f"match sev model ⟨[.int], {facts}⟩ 64 [.cell 0] {e} with | .fault => true | _ => false"


# Facts of `ends`: cell 2 is the half of the sum from below and from above, and the ends are not negative and small,
# as is the half, which is checked for overflow like any other result.
HALF = ["⟨0, [(-1, 0), (-1, 1), (2, 2)]⟩", "⟨-1, [(1, 0), (1, 1), (-2, 2)]⟩", "⟨0, [(-1, 0)]⟩", "⟨0, [(-1, 1)]⟩",
        "⟨-9, [(1, 0)]⟩", "⟨-8, [(1, 1)]⟩", "⟨0, [(-1, 2)]⟩", "⟨-9, [(1, 2)]⟩"]


def middle(without: int | None = None, by: int = 2) -> str:
    facts = ", ".join(f for i, f in enumerate(HALF) if i != without)
    return f"yields [{facts}] (half (add (.var 0) (.var 1)) {by}) (.lin 0 [(1, 2)])"


# Cell 0 is not negative and small, and cell 1 is its quotient by 3 from below and from above.
THIRD = ["⟨0, [(-1, 0), (3, 1)]⟩", "⟨-2, [(1, 0), (-3, 1)]⟩", "⟨0, [(-1, 0)]⟩", "⟨-90, [(1, 0)]⟩", "⟨0, [(-1, 1)]⟩",
         "⟨-30, [(1, 1)]⟩"]


def dividing(op: str, want: str, without: int | None = None, by: int = 3, e: str = "(.var 0)", more: str = "") -> str:
    """What this operator makes of cell 0 and a constant, with those facts."""
    facts = ", ".join([f for i, f in enumerate(THIRD) if i != without] + ([more] if more else []))
    return f"yields [{facts}] (.op (.arith .{op} true 64) [{e}, int {'(%d)' % by if by < 0 else by}]) {want}"


def exact(op: str, a: int, b: int, says: str) -> str:
    """The canonical evaluator and the symbolic one on two numbers of 8 bits."""
    e = f"(.op (.arith .{op} true 8) [int ({a}), int ({b})])"
    ok, value = (".fault", "true") if says == "fault" else (".ok (.int z)", f"z == {says}")
    return (f"(match eval model 64 [] {e} with | {ok} => {value} | _ => false) && "
            f"(match sev model ⟨[], []⟩ 64 [] {e} with | {'.fault => true' if says == 'fault' else f'.ok s => Cube.equal ⟨[], []⟩ s (val ({says}))'} | _ => false)")


def ranging(low: tuple[int, int], high: tuple[int, int], e: str, want: str = "true") -> str:
    """The Boolean that a quantifier gives, with cell 0 and cell 1 within these bounds."""
    bounds = (f"⟨{a}, [(-1, {i})]⟩, ⟨{-b}, [(1, {i})]⟩" for i, (a, b) in enumerate((low, high)))
    return f"yields [{', '.join(bounds)}] {e} (.val (.bool {want}))"


# The list under toSet is the result of a comprehension. Its first two members may coincide.
MINIMUM = "(.op .min [.op .toSet [.list [.var 0, .var 1, .var 0]]])"
MAXIMUM = "(.op .max [.op .toSet [.list [.var 0, .var 1, .var 0]]])"
LESS = "[⟨1, [(1, 0), (-1, 1)]⟩]"
MORE = "[⟨1, [(-1, 0), (1, 1)]⟩]"

SLICE = "(.op .slice [.list [.var 1, int 8, .var 0], .var 0, int 3])"
AT_ONE = "[⟨1, [(-1, 0)]⟩, ⟨-1, [(1, 0)]⟩]"

JOIN = "(.op .union [.list [int 2], .op .toSet [.list [.var 0]]])"
JOIN_RECORDS = ("(.op .union [.lit (.list [.con 0 [.int 1, .bool true]]), "
                ".list [.con 0 [.var 0, bool false]]])")
FIXED = ".val (.con 0 [.int 1, .bool true])"
SYMBOLIC = ".con 0 [.cell 0, .val (.bool false)]"
COLLECT_SET = "(.op .toSet [.collect (.list [.var 1, .var 0, .var 1]) (.list [.var 0])])"
REMOVE = "(.op .diff [.list [int 1, int 2], .op .toSet [.list [.var 0]]])"
REMOVE_PAIR = ("(.op .diff [.list [.con 0 [int 1, bool true], .con 0 [int 1, bool false]], "
               ".op .toSet [.list [.con 0 [.var 0, bool true]]]])")

# Label, check, value.
CHECKS = [
    ("a singleton needs no order", "yields [] (.op .toSet [.list [.var 0]]) (.list [.cell 0])", True),
    ("union inserts before a larger member", f"yields {AT_ONE} {JOIN} (.list [.cell 0, val 2])", True),
    ("union inserts after a smaller member", f"yields [⟨3, [(-1, 0)]⟩] {JOIN} (.list [val 2, .cell 0])", True),
    ("union cannot assume the order", f"yields [] {JOIN} (.list [.cell 0, val 2])", False),
    ("union drops repeated integers", f"yields [⟨2, [(-1, 0)]⟩, ⟨-2, [(1, 0)]⟩] {JOIN} (.list [.cell 0])", True),
    ("union orders records by their first unequal field",
     f"yields [⟨2, [(-1, 0)]⟩] {JOIN_RECORDS} (.list [{FIXED}, {SYMBOLIC}])", True),
    ("union breaks a symbolic tie on the next field",
     f"yields {AT_ONE} {JOIN_RECORDS} (.list [{SYMBOLIC}, {FIXED}])", True),
    ("union cannot use a later field before deciding the first",
     f"yields [] {JOIN_RECORDS} (.list [{SYMBOLIC}, {FIXED}])", False),
    ("union cannot discard a record with a different last field",
     f"yields {AT_ONE} {JOIN_RECORDS} (.list [{SYMBOLIC}])", False),
    ("a comprehension drops equal records",
     f"yields {AT_ONE} (.op .toSet [.list [.con 0 [.var 0], .con 0 [int 1]]]) (.list [.con 0 [val 1]])", True),
    ("constructor tags decide before symbolic payloads",
     "yields [] (.op .toSet [.list [.con 1 [.var 0], .con 0 [.var 1]]]) "
     "(.list [.con 0 [.cell 1], .con 1 [.cell 0]])", True),
    ("a comprehension sorts and deduplicates", f"yields {LESS} {COLLECT_SET} (.list [.cell 0, .cell 1])", True),
    ("union with a comprehension drops overlap",
     f"yields {LESS} (.op .union [{COLLECT_SET}, .list [.var 0]]) (.list [.cell 0, .cell 1])", True),
    ("union still evaluates duplicate operands", "faults [] (.op .union [.list [int 1], .list [int 1, half (int 1) 0]])", True),
    ("a minimum need not order the larger members",
     "yields [⟨1, [(-1, 0)]⟩, ⟨1, [(-1, 1)]⟩] "
     "(.op .min [.op .toSet [.list [.var 1, .var 0, int 0]]]) (val 0)", True),
    ("remove a symbolic integer", f"yields {AT_ONE} {REMOVE} (.list [val 2])", True),
    ("do not keep the removed integer", f"yields {AT_ONE} {REMOVE} (.list [val 1, val 2])", False),
    ("a missing integer leaves the set unchanged", f"yields [⟨3, [(-1, 0)]⟩] {REMOVE} (.list [val 1, val 2])", True),
    ("an unknown integer cannot be assumed absent", f"yields [] {REMOVE} (.list [val 1, val 2])", False),
    ("remove the matching record only", f"yields {AT_ONE} {REMOVE_PAIR} (.list [.con 0 [val 1, .val (.bool false)]])", True),
    ("removing a symbolic key preserves the membership bit of the other key",
     "turns ⟨[.int, bools], " + AT_ONE + "⟩ .diff "
     "[.pick [.cell 1, .cell 1] (items [1, 2]), .list [.cell 0]] (.pick [.cell 1] (items [2]))", True),
    ("an empty set still evaluates the removed element",
     "faults [] (.op .diff [.list [], .op .toSet [.list [.var 0, half (int 1) 0]]])", True),
    ("slice from the minimum of a comprehension",
     "yields [⟨1, [(-1, 0)]⟩, ⟨-1, [(1, 0)]⟩, ⟨2, [(-1, 1)]⟩] "
     "(.op .slice [.list [int 7, int 8, int 9], .op .min [.op .toSet [.collect (.list [.var 1, .var 0]) (.list [.var 0])]], int 2]) "
     "(.list [val 8])", True),
    ("slice keeps the suffix symbolic", f"yields {AT_ONE} {SLICE} (.list [val 8, .cell 0])", True),
    ("slice does not keep the discarded head", f"yields {AT_ONE} {SLICE} (.list [.cell 1, val 8, .cell 0])", False),
    ("slice at the end is empty", f"yields [⟨3, [(-1, 0)]⟩, ⟨-3, [(1, 0)]⟩] {SLICE} (.list [])", True),
    ("slice below zero faults", f"faults [⟨1, [(1, 0)]⟩] {SLICE}", True),
    ("slice backwards faults", f"faults [⟨4, [(-1, 0)]⟩] {SLICE}", True),
    ("slice beyond the end faults", "faults [⟨2, [(-1, 0)]⟩] (.op .slice [.list [.var 1], int 0, .var 0])", True),
    ("minimum keeps the smaller first entry", f"yields {LESS} {MINIMUM} (.cell 0)", True),
    ("minimum ignores a repeated larger entry", f"yields {MORE} {MINIMUM} (.cell 1)", True),
    ("minimum is not the first entry", f"yields {MORE} {MINIMUM} (.cell 0)", False),
    ("minimum needs the order", f"yields [] {MINIMUM} (.cell 0)", False),
    ("minimum of an empty set faults", "faults [] (.op .min [.op .toSet [.list []]])", True),
    ("minimum still evaluates a later fault", "faults [] (.op .min [.op .toSet [.list [.var 0, half (int 1) 0]]])", True),
    ("min of a symbolic list takes its head", "yields [] (.op .min [.list [.var 0, .var 1]]) (.cell 0)", True),
    ("max of a symbolic list takes its last entry", "yields [] (.op .max [.list [.var 0, .var 1]]) (.cell 1)", True),
    ("max of an empty list faults", "faults [] (.op .max [.list []])", True),
    ("maximum keeps the larger second entry", f"yields {LESS} {MAXIMUM} (.cell 1)", True),
    ("maximum ignores a repeated smaller entry", f"yields {MORE} {MAXIMUM} (.cell 0)", True),
    ("maximum is not the smaller entry", f"yields {LESS} {MAXIMUM} (.cell 0)", False),
    ("maximum needs the order", f"yields [] {MAXIMUM} (.cell 0)", False),
    ("maximum of an empty set faults", "faults [] (.op .max [.op .toSet [.list []]])", True),
    ("maximum still evaluates a later fault", "faults [] (.op .max [.op .toSet [.list [.var 0, half (int 1) 0]]])", True),
    ("a maximum need not order the smaller members",
     "yields [⟨-9, [(1, 0)]⟩, ⟨-9, [(1, 1)]⟩] "
     "(.op .max [.op .toSet [.list [.var 1, .var 0, int 10]]]) (val 10)", True),
    # Set intersection, disjointness, subset, count-based emptiness, and map key removal.
    ("intersection of bit sets with non-nested universes",
     "gives .inter [some12, .pick [.lit true, .cell 2] (items [2, 4])] (.pick [.cell 1] (items [2]))", True),
    ("intersection of disjoint bit sets is empty",
     "gives .inter [some12, .pick [.cell 2] (items [4])] (.pick [] [])", True),
    ("intersection drops elements excluded by a linear fact",
     "turns disjointPair .inter [.pick [.cell 0] (items [1]), .pick [.cell 1] (items [1])] "
     "(.pick [.lit false] (items [1]))", True),
    ("intersection cannot drop overlapping bits without the fact",
     "turns loose .inter [.pick [.cell 0] (items [1]), .pick [.cell 1] (items [1])] "
     "(.pick [.lit false] (items [1]))", False),
    ("intersection with a symbolic element keeps it when equal",
     f"yields {AT_ONE} (.op .inter [.list [int 1, int 2], .op .toSet [.list [.var 0]]]) (.list [val 1])", True),
    ("intersection with a symbolic element drops it when unequal",
     "yields [⟨3, [(-1, 0)]⟩] (.op .inter [.list [int 1, int 2], .op .toSet [.list [.var 0]]]) (.list [])", True),
    ("intersection with an unknown element cannot assume absence",
     "yields [] (.op .inter [.list [int 1, int 2], .op .toSet [.list [.var 0]]]) (.list [])", False),
    ("intersection still evaluates a faulting operand",
     "faults [] (.op .inter [.list [], .op .toSet [.list [half (int 1) 0]]])", True),
    ("disjoint bit sets by linear exclusion, is_empty",
     "evals disjointPair [.pick [.cell 0, .cell 2] (items [1, 2]), .pick [.cell 1, .lit false] (items [1, 2])] "
     "(.op .isEmpty [.op .inter [.var 0, .var 1]]) (.val (.bool true))", True),
    ("disjoint bit sets by linear exclusion, eq empty",
     "evals disjointPair [.pick [.cell 0] (items [1]), .pick [.cell 1] (items [1])] "
     "(.op .eq [.op .inter [.var 0, .var 1], .lit (.list [])]) (.val (.bool true))", True),
    ("disjoint bit sets by linear exclusion, empty eq inter",
     "evals disjointPair [.pick [.cell 0] (items [1]), .pick [.cell 1] (items [1])] "
     "(.op .eq [.lit (.list []), .op .inter [.var 0, .var 1]]) (.val (.bool true))", True),
    ("disjoint bit sets by linear exclusion, ne empty",
     "evals disjointPair [.pick [.cell 0] (items [1]), .pick [.cell 1] (items [1])] "
     "(.op .ne [.op .inter [.var 0, .var 1], .lit (.list [])]) (.val (.bool false))", True),
    ("overlapping bit sets short-circuit with an undecided sibling",
     "evals loose [.pick [.cell 0, .lit true] (items [1, 2]), .pick [.cell 1, .lit true] (items [1, 2])] "
     "(.op .isEmpty [.op .inter [.var 0, .var 1]]) (.val (.bool false))", True),
    ("overlapping bit sets are not equal to empty",
     "evals loose [.pick [.cell 0, .lit true] (items [1, 2]), .pick [.cell 1, .lit true] (items [1, 2])] "
     "(.op .ne [.op .inter [.var 0, .var 1], .lit (.list [])]) (.val (.bool true))", True),
    ("bit sets without exclusion are not known disjoint",
     "evals loose [.pick [.cell 0] (items [1]), .pick [.cell 1] (items [1])] "
     "(.op .isEmpty [.op .inter [.var 0, .var 1]]) (.val (.bool true))", False),
    ("subset of bit sets by linear implication",
     "turns subsetPair .subset [.pick [.cell 0, .lit false] (items [1, 2]), .pick [.cell 1] (items [1])] "
     "(.val (.bool true))", True),
    ("subset fails when a bit lacks its implication",
     "turns loose .subset [.pick [.cell 0] (items [1]), .pick [.cell 1] (items [1])] "
     "(.val (.bool true))", False),
    ("subset short-circuits on a missing witness with an undecided sibling",
     "turns loose .subset [.pick [.cell 0, .lit true] (items [1, 2]), .pick [.cell 1] (items [1])] "
     "(.val (.bool false))", True),
    ("symbolic element subset when equal to a member",
     f"yields {AT_ONE} (.op .subset [.list [.var 0], .list [int 1, int 2]]) (.val (.bool true))", True),
    ("symbolic element subset is false when unequal to all members",
     "yields [⟨3, [(-1, 0)]⟩] (.op .subset [.list [.var 0], .list [int 1, int 2]]) (.val (.bool false))", True),
    ("symbolic element subset needs bounds",
     "yields [] (.op .subset [.list [.var 0], .list [int 1, int 2]]) (.val (.bool true))", False),
    ("bit set with zero count bound is empty",
     "turns emptyBits .isEmpty [.pick [.cell 0, .cell 1] (items [1, 2])] (.val (.bool true))", True),
    ("bit set with positive count bound is not empty",
     "turns nonemptyBits .isEmpty [.pick [.cell 0, .cell 1] (items [1, 2])] (.val (.bool false))", True),
    ("bit set without count bound is not known empty",
     "turns loose .isEmpty [.pick [.cell 0, .cell 1] (items [1, 2])] (.val (.bool true))", False),
    ("map remove drops a concrete key and keeps symbolic values",
     "yields [] (.op .remove [.list [.con 0 [int 1, .var 0], .con 0 [int 2, .var 1]], int 1]) "
     "(.list [.con 0 [val 2, .cell 1]])", True),
    ("map remove does not keep the removed key",
     "yields [] (.op .remove [.list [.con 0 [int 1, .var 0], .con 0 [int 2, .var 1]], int 1]) "
     "(.list [.con 0 [val 1, .cell 0], .con 0 [val 2, .cell 1]])", False),
    ("map remove of a missing key leaves the map unchanged",
     "yields [] (.op .remove [.list [.con 0 [int 1, .var 0]], int 2]) (.list [.con 0 [val 1, .cell 0]])", True),
    ("map remove of a symbolic key with bounds",
     f"yields {AT_ONE} (.op .remove [.list [.con 0 [int 1, .var 1], .con 0 [int 2, int 9]], .var 0]) "
     "(.list [.con 0 [val 2, val 9]])", True),
    ("map remove of an unknown key cannot assume absence",
     "yields [] (.op .remove [.list [.con 0 [int 1, .var 1]], .var 0]) "
     "(.list [.con 0 [val 1, .cell 1]])", False),
    ("map remove on a partial map preserves the other entry bit and payload",
     "turns ⟨[.int, bools], " + AT_ONE + "⟩ .remove "
     "[.pick [.cell 1, .cell 1] [.con 0 [val 1, .cell 0], .con 0 [val 2, .cell 0]], .cell 0] "
     "(.pick [.cell 1] [.con 0 [val 2, .cell 0]])", True),
    # Fuel.
    ("literal ite at fuel 2", total("[]", 2, "[]", LITERAL, CONDS), True),
    ("literal ite at fuel 1", total("[]", 1, "[]", LITERAL, CONDS), False),
    ("literal ite at fuel 1, as a leaf", total("[]", 1, "[]", LITERAL, ".leaf"), False),
    ("literal ite at fuel 1 is a gap",
     f"match eval model 1 [] {LITERAL} with | .gap _ => true | _ => false", True),
    ("a false condition recorded at its own fuel",
     "Hyp.refuted T ⟨[], []⟩ ⟨.model, 1, [.val (.bool true)], .var 0, false⟩", True),
    ("a false condition recorded as a negation at that fuel",
     "Hyp.refuted T ⟨[], []⟩ ⟨.model, 1, [.val (.bool true)], .op .not [.var 0], true⟩", False),
    # A guard with a call that faults unless an earlier part holds.
    ("guarded call", total("[ints]", 64, "[.cell 0]", "(.call 2 [.var 0])", "guarded"), True),
    ("the same call without its guard",
     total("[ints]", 64, "[.cell 0]", "(.call 1 [.var 0])", "(each3 0)"), False),
    ("the same call citing a guard that is not in scope",
     total("[ints]", 64, "[.cell 0]", "(.call 1 [.var 0])",
           "(.move (.split 0) [.move (.vacuous 0) [], .leaf, .leaf])"), False),
    ("guarded call, a true hypothesis called false",
     total("[ints]", 64, "[.cell 0]", "(.call 2 [.var 0])",
           "(.call (.cond (each3 0) (.move (.split 0) [.move (.vacuous 0) [], .move (.vacuous 0) [], .leaf]) .leaf))"),
     False),
    ("guarded call with too little fuel",
     total("[ints]", 4, "[.cell 0]", "(.call 2 [.var 0])", "guarded"), False),
    ("not a Boolean", total("[ints]", 64, "[.cell 0]", "(.call 3 [.var 0])", ".leaf"), False),
    # The other rules of totality.
    ("a negation", total("[ints]", 64, "[.cell 0]", "(.op .not [.call 0 [.var 0]])", "(.flip (each3 0))"), True),
    ("a negation that faults", total("[ints]", 64, "[.cell 0]", "(.op .not [.call 1 [.var 0]])",
                                     "(.flip (each3 0))"), False),
    ("a quantifier, element by element", total("[]", 64, "[]", f"(.all {ONE_TWO} (.call 1 [.var 0]))",
                                               "(.each [.leaf, .leaf])"), True),
    ("an existential, element by element", total("[]", 64, "[]", f"(.exists_ {ONE_TWO} (.call 1 [.var 0]))",
                                                 "(.each [.leaf, .leaf])"), True),
    ("a quantifier with an element left out", total("[]", 64, "[]", f"(.all {ONE_TWO} (.call 1 [.var 0]))",
                                                    "(.each [.leaf])"), False),
    ("a local", total("[ints]", 64, "[.cell 0]", "(.let_ (.var 0) (.call 0 [.var 0]))", "(.let_ (each3 0))"), True),
    ("a local whose body faults",
     total("[ints]", 64, "[.cell 0]", "(.let_ (.var 0) (.call 1 [.var 0]))", "(.let_ (each3 0))"), False),
    ("a match", total("[ints]", 64, "[.cell 0]", f"(.match_ (.var 0) [{ZERO}, {REST}])", MATCHES), True),
    ("a match whose arm faults", total("[ints]", 64, "[.cell 0]", f"(.match_ (.var 0) [{REST}])", MATCHES), False),
    ("a match without the arm", total("[ints]", 64, "[.cell 0]", f"(.match_ (.var 0) [{ZERO}])", MATCHES), False),
    # A Boolean that is wanted, part by part.
    ("a conjunction that holds", wanted("true", BOTH, KNOWN, f"[{POSITIVE}]"), True),
    ("the same without the hypothesis", wanted("true", BOTH, KNOWN), False),
    ("the same, wanted false", wanted("false", BOTH, KNOWN, f"[{POSITIVE}]"), False),
    ("a true condition known as false", wanted("true", BOTH, KNOWN.replace("know true", "know false"),
                                               f"[{POSITIVE}]"), False),
    ("a false condition known as false", wanted("false", "(.ite (bool false) (bool true) (bool false))",
                                                "(.know false .leaf .leaf)"), True),
    ("the branch that it does not take", wanted("true", "(.ite (bool false) (bool true) (bool false))",
                                                "(.know false .leaf .leaf)"), False),
    ("an unknown condition, one branch false", wanted("true", "(.ite (.call 0 [.var 0]) (bool true) (bool false))",
                                                      "(.cond (each3 0) .leaf .leaf)"), False),
    ("an unknown condition, both branches true",
     wanted("true", "(.ite (.call 0 [.var 0]) (bool true) (bool true))", "(.cond (each3 0) .leaf .leaf)"), True),
    ("a negation of what fails", wanted("true", "(.op .not [bool false])", "(.flip .leaf)"), True),
    ("a negation of what holds", wanted("true", "(.op .not [bool true])", "(.flip .leaf)"), False),
    ("all of the elements", wanted("true", f"(.all {ONE_TWO} (.call 0 [.var 0]))", "(.each [.leaf, .leaf])"), True),
    ("all but one of the elements", wanted("true", f"(.all {ZERO_ONE} (.call 0 [.var 0]))",
                                           "(.each [.leaf, .leaf])"), False),
    ("all of nothing", wanted("true", "(.all (.lit (.list [])) (bool true))", "(.each [])"), True),
    ("all of nothing, wanted false", wanted("false", "(.all (.lit (.list [])) (bool true))", "(.each [])"), False),
    ("some of nothing", wanted("false", "(.exists_ (.lit (.list [])) (bool true))", "(.each [])"), True),
    ("some of nothing, wanted true", wanted("true", "(.exists_ (.lit (.list [])) (bool true))", "(.each [])"), False),
    ("a predicate, part by part", why(f"[{POSITIVE}]", ".model 2 true (.cell 0)", f"(.parts {KNOWN})"), True),
    ("a predicate, part by part, called false",
     why(f"[{POSITIVE}]", ".model 2 false (.cell 0)", f"(.parts {KNOWN})"), False),
    ("a predicate of the model", why("[]", ".model 0 true (.val (.int 1))", "(.parts .leaf)"), True),
    ("a predicate of the hint at the same index", why("[]", ".hint 0 true (.val (.int 1))", "(.parts .leaf)"), False),
    # Consequences of a hypothesis.
    ("the first part of a conjunction", parts("true", 0), True),
    ("the second part, called the first", parts("true", 1), False),
    ("a part of a conjunction that is false", parts("false", 0), False),
    ("a case that the facts exclude",
     "Case.check T (fun _ (_ : Unit) => false) 64 (ctx [.int] [⟨1, [(1, 0)]⟩, ⟨0, [(-1, 0)]⟩]) "
     "(.move (.absurd [1, 1]) [])", True),
    ("a case that the facts allow",
     "Case.check T (fun _ (_ : Unit) => false) 64 (ctx [.int] [⟨0, [(1, 0)]⟩, ⟨0, [(-1, 0)]⟩]) "
     "(.move (.absurd [1, 1]) [])", False),
    # Tables.
    ("a hypothesis of the model for the model", why(f"[{POSITIVE}]", ".model 0 true (.cell 0)", "(.hyp 0)"), True),
    ("a hypothesis of the hint for the hint",
     why("[says .hint 0 (.cell 0)]", ".hint 0 true (.cell 0)", "(.hyp 0)"), True),
    ("same index, model for hint", why(f"[{POSITIVE}]", ".hint 0 true (.cell 0)", "(.hyp 0)"), False),
    ("same index, hint for model",
     why("[says .hint 0 (.cell 0)]", ".model 0 true (.cell 0)", "(.hyp 0)"), False),
    ("another function", why(f"[{POSITIVE}]", ".model 2 true (.cell 0)", "(.hyp 0)"), False),
    ("another argument", why(f"[{POSITIVE}]", ".model 0 true (.cell 1)", "(.hyp 0)"), False),
    ("the other Boolean", why(f"[{POSITIVE}]", ".model 0 false (.cell 0)", "(.hyp 0)"), False),
    ("a place past the hypotheses", why(f"[{POSITIVE}]", ".model 0 true (.cell 0)", "(.hyp 1)"), False),
    ("a guard with less fuel",
     why("[⟨.model, 60, [.cell 0], .call 0 [.var 0], true⟩]", ".model 0 true (.cell 0)", "(.hyp 0)"), True),
    ("a guard with more fuel than the goal",
     why("[⟨.model, budget + 1, [.cell 0], .call 0 [.var 0], true⟩]", ".model 0 true (.cell 0)", "(.hyp 0)"), False),
    # Hypotheses stay in their branch.
    ("two guarded branches", f"runs (ctx [ints]) [.cell 0] (.arms [{GUARD}, {GUARD}]) (.arms [first, first])", True),
    ("the guard of a sibling branch",
     "runs (ctx [ints]) [.cell 0] forked (.arms [first, .done (.hyp 0)])", False),
    ("a branch left out", f"runs (ctx [ints]) [.cell 0] (.arms [{GUARD}, {GUARD}]) (.arms [first])", False),
    ("one certificate for each element",
     f"runs (ctx []) [] (.any {ONE_TWO} (.ret (.var 0))) (.any [.done {EVAL}, .done {EVAL}])", True),
    ("an element left out", f"runs (ctx []) [] (.any {ONE_TWO} (.ret (.var 0))) (.any [.done {EVAL}])", False),
    ("a second action on the first one's state",
     f"runs (ctx []) [] (.bind (.ret (int 1)) (.ret (.var 0))) (.done {EVAL})", True),
    ("a second action on a state that breaks the goal",
     f"runs (ctx []) [] (.bind (.ret (int 0)) (.ret (.var 0))) (.done {EVAL})", False),
    ("a possible state called off", "runs (ctx [ints]) [.cell 0] (.ret (.var 0)) .off", False),
    # Holes.
    ("a hole and what fills it", holes(f"[(.done {EVAL}, [])]", "0 1", "(.hole 0)"), True),
    ("a hole that nothing fills", f"runs (ctx []) [] {ONE} (.hole 0)", False),
    ("a hole past the last certificate", holes(f"[(.done {EVAL}, [])]", "0 1", "(.hole 1)"), False),
    ("a hole filled with a refused certificate", holes("[(.off, [])]", "0 1", "(.hole 0)"), False),
    ("a hole filled with a part of its group", holes(f"[(.hole 0, [.done {EVAL}])]", "0 1", "(.hole 0)"), True),
    ("a hole filled with a refused part", holes("[(.hole 0, [.off])]", "0 1", "(.hole 0)"), False),
    ("a hole filled with another group", holes(f"[(.hole 1, []), (.done {EVAL}, [])]", "0 2", "(.hole 0)"), False),
    ("a hole in a part", holes(f"[(.hole 0, [.hole 1, .done {EVAL}])]", "0 1", "(.hole 0)"), False),
    ("a hole of another piece", holes("[(.off, [])]", "1 1", "(.hole 0)"), True),
    ("a part of another piece", holes("[(.hole 0, [.off])]", "0 1 1 9", "(.hole 0)"), True),
    ("a hole of another piece past the last certificate", holes("[(.off, [])]", "1 1", "(.hole 1)"), False),
    ("a part of another piece past the last one", holes("[(.hole 1, [.off])]", "0 1 1 9", "(.hole 0)"), False),
    # Cells.
    ("a fresh cell", "runs (ctx [ints]) [.cell 0] (.any (.lit (.list [.int 1])) (.ret (.var 0))) "
     "(.fresh (.done (.case (.move (.split 1) [.leaf ()]))))", True),
    ("a fresh cell whose index is in use",
     "runs (ctx [ints]) [.cell 1] (.any (.lit (.list [.int 1])) (.ret (.var 0))) "
     "(.fresh (.done (.case (.move (.split 1) [.leaf ()]))))", False),
    ("a fresh cell whose index a hypothesis uses",
     "runs (ctx [ints] [] [says .model 0 (.cell 1)]) [.cell 0] (.any (.lit (.list [.int 1])) (.ret (.var 0))) "
     "(.fresh (.done (.case (.move (.split 1) [.leaf ()]))))", False),
    # A minimum can be attained by either input, including a tie.
    ("minimum at most the first", "minimum (rel .le (.var 0) (.var 1)) [.done (), .done ()]", True),
    ("minimum at most the second", "minimum (rel .le (.var 0) (.var 2)) [.done (), .done ()]", True),
    ("minimum strictly below the first", "minimum (rel .lt (.var 0) (.var 1)) [.done (), .done ()]", False),
    ("missing minimum case", "minimum (bool true) [.done ()]", False),
    ("extra minimum case", "minimum (bool true) [.done (), .done (), .done ()]", False),
    ("minimum of an empty set", "minimum (bool true) [] []", False),
    ("fault in the last element", "minimum (bool true) [.done (), .done (), .done ()] "
     "[.var 0, .var 1, .call 1 [int 0]]", False),
    ("minimum without fuel for its elements", "minimum (bool true) [.done (), .done ()] (fuel := 4)", False),
    # A maximum can be attained by either input, including a tie.
    ("maximum at least the first", "maximum (rel .ge (.var 0) (.var 1)) [.done (), .done ()]", True),
    ("maximum at least the second", "maximum (rel .ge (.var 0) (.var 2)) [.done (), .done ()]", True),
    ("maximum strictly above the first", "maximum (rel .gt (.var 0) (.var 1)) [.done (), .done ()]", False),
    ("missing maximum case", "maximum (bool true) [.done ()]", False),
    ("extra maximum case", "maximum (bool true) [.done (), .done (), .done ()]", False),
    ("maximum of an empty set", "maximum (bool true) [] []", False),
    ("maximum fault in the last element", "maximum (bool true) [.done (), .done (), .done ()] "
     "[.var 0, .var 1, .call 1 [int 0]]", False),
    ("maximum without fuel for its elements", "maximum (bool true) [.done (), .done ()] (fuel := 4)", False),
    # An integer of a range with unknown ends.
    ("a pick is at most the last integer", "picked [] (rel .le (.var 0) (.var 2)) (.range (.done ()))", True),
    ("a pick is below the last integer, which skips it", "picked [] (rel .lt (.var 0) (.var 2)) (.range (.done ()))", False),
    ("a pick is below the end that a range leaves out", "picked [] (rel .lt (.var 0) (.var 2)) (.range (.done ())) false", True),
    ("a pick is at least the first integer", "picked [] (rel .ge (.var 0) (.var 1)) (.range (.done ()))", True),
    ("a pick is above the first integer, which skips it", "picked [] (rel .gt (.var 0) (.var 1)) (.range (.done ()))", False),
    ("nothing is picked from an empty range", "picked [⟨1, [(-1, 0), (1, 1)]⟩] (bool false) (.range (.move (.absurd [1, 1, 1]) []))", True),
    ("nothing is picked from a range that may have one integer",
     "picked [⟨0, [(-1, 0), (1, 1)]⟩] (bool false) (.range (.move (.absurd [1, 1, 1]) []))", False),
    ("a range with fuel for its ends", "picked [] (bool true) (.range (.done ())) true 3", True),
    ("a range without fuel for its ends", "picked [] (bool true) (.range (.done ())) true 2", False),
    ("a range with an end that faults", "picked [] (bool true) (.range (.done ())) (d := .op (.range true) [.var 0, half (int 1) 0])", False),
    ("a range with an end that is no integer", "picked [] (bool true) (.range (.done ())) (ds := [.int, bools])", False),
    ("a range with an end that is unknown", "picked [] (bool true) (.range (.done ())) (ds := [.int, .any])", False),
    ("a pick whose cell is in use", "picked [] (bool true) (.range (.done ())) (env := [.cell 0, .cell 1, .cell 2])", False),
    ("a pick whose cell a fact uses", "picked [⟨0, [(1, 2)]⟩] (bool true) (.range (.done ()))", False),
    ("a pick from a list, called a range", "picked [] (bool true) (.range (.done ())) (d := .lit (.list [.int 1]))", False),
    ("a range with unknown ends, called a list without elements", "picked [] (bool true) (.any [])", False),
    ("a range with unknown ends, called a known domain", "picked [] (bool true) (.fresh (.done ()))", False),
    # A witness from such a range.
    ("the first integer, if there is one", "takes (apart 0) (.within (.cell 0))", True),
    ("the last integer, if there is one", "takes (apart 0) (.within (.cell 1))", True),
    ("the first integer of a range that may be empty", "takes [] (.within (.cell 0))", False),
    ("the first integer of an empty range", "takes [⟨1, [(-1, 0), (1, 1)]⟩] (.within (.cell 0))", False),
    ("the end that a range leaves out", "takes (apart 0) (.within (.cell 1)) false", False),
    ("the first integer below the end that a range leaves out", "takes (apart 1) (.within (.cell 0)) false", True),
    ("the first integer, where that end may be the same", "takes (apart 0) (.within (.cell 0)) false", False),
    ("a forged pick above the last integer", "takes (apart 0) (.within (.lin 1 [(1, 1)]))", False),
    ("a forged pick below the first integer", "takes (apart 0) (.within (.lin (-1) [(1, 0)]))", False),
    ("a forged pick that is no integer", "takes (apart 0) (.within (.val (.bool true)))", False),
    ("a pick by its place in a range with unknown ends", "takes (apart 0) (.at 0)", False),
    ("a pick by a term with known values, from such a range", "takes (apart 0) (.term (.cell 0))", False),
    ("a bound on an integer cell", "(Move.open T (ctx [ints]) (.ask ⟨0, [(1, 0)]⟩)).isSome", True),
    ("a bound on a Boolean cell, which counts as 0 or 1", "(Move.open T (ctx [bools]) (.ask ⟨0, [(1, 0)]⟩)).isSome", True),
    ("a bound on an unknown cell", "(Move.open T (ctx [.any]) (.ask ⟨0, [(1, 0)]⟩)).isSome", False),
    ("a bound on an undeclared cell", "(Move.open T (ctx [ints]) (.ask ⟨0, [(1, 1)]⟩)).isSome", False),
    ("a split of an undeclared cell", "(Move.open T (ctx [ints]) (.split 1)).isSome", False),
    ("a split of all integers", "(Move.open T (ctx [.int]) (.split 0)).isSome", False),
    ("a split with a case left out",
     "Case.check T (fun _ _ => true) 64 (ctx [ints]) (.move (.split 0) [.leaf (), .leaf ()])", False),
    ("one cell, one value", "Cube.fits ⟨[], []⟩ [.val (.int 1)] (pair (.cell 0) (.cell 0)) "
     "(pair (.val (.int 1)) (.val (.int 1)))", True),
    ("one cell, two values", "Cube.fits ⟨[], []⟩ [.val (.int 1)] (pair (.cell 0) (.cell 0)) "
     "(pair (.val (.int 1)) (.val (.int 2)))", False),
    ("finite slot accepts a bounded payload", "slotFits [.con 1 [.int 1], .con 1 [.int 2], .con 1 [.int 3]]", True),
    ("finite slot accepts a translated integer in another constructor",
     "slotFits [.con 4 [.int 2], .con 4 [.int 3], .con 4 [.int 4]] 4 1", True),
    ("finite slot misses the low end", "slotFits [.con 1 [.int 2], .con 1 [.int 3]]", False),
    ("finite slot misses the high end", "slotFits [.con 1 [.int 1], .con 1 [.int 2]]", False),
    ("finite slot has a hole under this tag",
     "slotFits [.con 1 [.int 1], .con 2 [.int 2], .con 1 [.int 3]]", False),
    ("finite slot cannot take part of a pair",
     "slotFits [.con 1 [.int 1], .con 1 [.int 2, .int 2], .con 1 [.int 3]]", False),
    ("finite slot has an unbounded payload",
     "Cube.seats ⟨[.int], []⟩ [.con 1 [.cell 0]] ⟨[.fin [.con 1 [.int 1]]], []⟩", False),
    ("finite slot payload overflows before construction",
     "faults [⟨top, [(-1, 0)]⟩, ⟨-top, [(1, 0)]⟩] (.con 1 [add (.var 0) (int 1)])", True),
    ("cells that satisfy a cube", "Cube.seats ⟨[], []⟩ [.val (.int 2), .val (.int 3)] tied", True),
    ("cells that break a linear fact", "Cube.seats ⟨[], []⟩ [.val (.int 4), .val (.int 3)] tied", False),
    ("a cell without a value", "Cube.seats ⟨[], []⟩ [.val (.int 2)] tied", False),
    ("a value outside the domain", "Cube.seats ⟨[], []⟩ [.val (.int 3)] ⟨[ints], []⟩", False),
    # An integer cell, value by value.
    ("every value between two bounds", "(Move.open T (ctx [.int] oneToThree) (.pin 0 1 3)).isSome", True),
    ("more values than the bounds allow", "(Move.open T (ctx [.int] oneToThree) (.pin 0 0 5)).isSome", True),
    ("the last value left out", "(Move.open T (ctx [.int] oneToThree) (.pin 0 1 2)).isSome", False),
    ("the first value left out", "(Move.open T (ctx [.int] oneToThree) (.pin 0 2 2)).isSome", False),
    ("values without an upper bound", "(Move.open T (ctx [.int] [⟨1, [(-1, 0)]⟩]) (.pin 0 1 3)).isSome", False),
    ("values without a lower bound", "(Move.open T (ctx [.int] [⟨-3, [(1, 0)]⟩]) (.pin 0 1 3)).isSome", False),
    ("integer values of a Boolean cell", "(Move.open T (ctx [bools]) (.pin 0 1 3)).isSome", False),
    ("integer values of an undeclared cell", "(Move.open T (ctx [.int] oneToThree) (.pin 1 1 3)).isSome", False),
    ("a value without its case",
     "Case.check T (fun _ _ => true) 64 (ctx [.int] oneToThree) (.move (.pin 0 1 3) [.leaf (), .leaf ()])", False),
    # Step properties.
    ("a step that rises", "keeps [0] (val 1) (val 2) (.all [.leaf])", True),
    ("the same step turned round", "keeps [0] (val 2) (val 1) (.all [.leaf])", False),
    ("a step from every value", "keeps [0] (.cell 0) (val 3) (.all [each3 0]) [ints]", True),
    ("a step from every value, one of which does not rise", "keeps [0] (.cell 0) (val 2) (.all [each3 0]) [ints]", False),
    ("a step that changes nothing", "keeps [0] (val 1) (val 1) .same", True),
    ("the same, with the property asked", "keeps [0] (val 1) (val 1) (.all [.leaf])", False),
    ("a step that changes something, said to change nothing", "keeps [0] (val 2) (val 1) .same", False),
    ("two unknown states, said to be the same", "keeps [0] (.cell 0) (.cell 1) .same [ints, ints]", False),
    ("a property that would fault, on a step that changes nothing", "keeps [1] (val 1) (val 1) .same", True),
    ("a property that faults", "keeps [1] (val 1) (val 1) (.all [.leaf])", False),
    ("two properties", "keeps [0, 1] (val 1) (val 2) (.all [.leaf, .leaf])", True),
    ("two properties and one reason", "keeps [0, 1] (val 1) (val 2) (.all [.leaf])", False),
    ("one property and two reasons", "keeps [0] (val 1) (val 2) (.all [.leaf, .leaf])", False),
    ("no property", "keeps [] (val 2) (val 1) (.all [])", True),
    ("function 0 of the model, which holds of this step", "Total.check T .model 64 (some true) (ctx []) budget "
     "[val 2, val 1] (.call 0 [.var 0, .var 1]) .leaf", True),
    ("function 0 of the properties, which does not", "Total.check T .steps 64 (some true) (ctx []) budget "
     "[val 2, val 1] (.call 0 [.var 0, .var 1]) .leaf", False),
    ("a property past the table", "keeps [2] (val 1) (val 2) (.all [.leaf])", False),
    ("a successor without its source", "edgeGoal T [⟨0, \"p\", 0⟩] (ctx []) (val 2) (.leaf (.all [.leaf]))", False),
    # Sets of known elements and sequences of bounded length.
    ("an element of a set is its bit", "gives .mem [.val (.int 1), some12] (.cell 0)", True),
    ("an element of a set is not another bit", "gives .mem [.val (.int 1), some12] (.cell 1)", False),
    ("an element whose bit is not set", "gives .mem [.val (.int 3), some12] (.val (.bool false))", True),
    ("a value that is no possible element", "gives .mem [.val (.int 9), some12] (.val (.bool false))", True),
    ("a bit in a cell that holds an integer",
     "gives .mem [.val (.int 1), .pick [.cell 4] (items [1])] (.cell 4)", False),
    ("a bit in an unknown cell", "gives .mem [.val (.int 1), .pick [.cell 3] (items [1])] (.cell 3)", False),
    ("elements that repeat", "gives .mem [.val (.int 1), .pick [.cell 0, .cell 1] (items [1, 1])] (.cell 0)", False),
    ("elements out of order", "gives .mem [.val (.int 1), .pick [.cell 0, .cell 1] (items [2, 1])] (.cell 1)", False),
    ("a union sets the bit",
     "gives .union [some12, exactly [3]] (.pick [.cell 0, .cell 1, .lit true] (items [1, 2, 3]))", True),
    ("a union that forgets the element", "gives .union [some12, exactly [3]] some12", False),
    ("a union that forgets the old bits",
     "gives .union [some12, exactly [3]] (.pick [.lit false, .cell 1, .lit true] (items [1, 2, 3]))", False),
    ("a union the other way round",
     "gives .union [exactly [3], some12] (.pick [.cell 0, .cell 1, .lit true] (items [1, 2, 3]))", True),
    ("a union with itself", "gives .union [some12, some12] some12", True),
    ("a union with an element that has no bit", "asks .union [some12, exactly [9]] 0", True),
    ("a union of two unknown bits",
     "asks .union [some12, .pick [.cell 2] (items [1])] 0", True),
    ("a difference clears the bit",
     "gives .diff [some12, exactly [1]] (.pick [.lit false, .cell 1, .lit false] (items [1, 2, 3]))", True),
    ("a difference that keeps the element", "gives .diff [some12, exactly [1]] some12", False),
    ("a difference from all elements asks for a bit", "asks .diff [exactly [1, 2, 3], some12] 0", True),
    ("a set and itself", "decides (loose.same 64 some12 some12) true", True),
    ("a set and a list with an element that it lacks", "decides (loose.same 64 some12 (exactly [1, 2, 3])) false", True),
    ("a set and a list that it may be", "decides (loose.same 64 some12 (exactly [1, 2])) true", False),
    ("possible elements that are all in range", "decides (sWithin [] loose 8 (.set (.range 1 3)) some12) true", True),
    ("a possible element out of range", "decides (sWithin [] loose 8 (.set (.range 1 2)) some12) true", False),
    ("a sequence of one", "holding true false 5 6 [5]", True),
    ("a sequence of two", "holding true true 5 6 [5, 6]", True),
    ("an empty sequence", "holding false false 5 6 []", True),
    ("a sequence with another element", "holding true false 5 6 [6]", False),
    ("a sequence that is longer", "holding true false 5 6 [5, 6]", False),
    ("a sequence out of order", "holding true true 5 6 [6, 5]", False),
    ("a sequence longer than its room", "holding true true 5 6 [5, 6, 7]", False),
    # Linear facts and overflow.
    ("facts without a solution", "Cube.refutes ⟨[.int], [⟨1, [(1, 0)]⟩, ⟨0, [(-1, 0)]⟩]⟩ [1, 1]", True),
    ("the same with zero weights", "Cube.refutes ⟨[.int], [⟨1, [(1, 0)]⟩, ⟨0, [(-1, 0)]⟩]⟩ [0, 0]", False),
    ("twice the first fact cancels the last",
     "Cube.refutes ⟨[.int, .int], [⟨0, [(1, 0), (-1, 1)]⟩, ⟨-1, []⟩, ⟨1, [(-2, 0), (2, 1)]⟩]⟩ [2, 0, 1]", True),
    ("including the middle fact loses the contradiction",
     "Cube.refutes ⟨[.int, .int], [⟨0, [(1, 0), (-1, 1)]⟩, ⟨-1, []⟩, ⟨1, [(-2, 0), (2, 1)]⟩]⟩ [2, 1, 1]", False),
    ("the same without one of the facts", "Cube.refutes ⟨[.int], [⟨1, [(1, 0)]⟩]⟩ [1]", False),
    ("facts with a solution", "Cube.refutes tied [1, 1, 1]", False),
    ("(highest + 1) - 1 faults", fault("(sub (add (.var 0) (int 1)) (int 1))", TOP), True),
    ("(highest - 1) + 1 does not", fault("(add (sub (.var 0) (int 1)) (int 1))", TOP), False),
    ("a sum that fits, with a partial sum that does not",
     fault("(.op .sum [.list [.var 0, int 1, int (-1)]])", TOP), True),
    # Maps.
    ("a Boolean at each key without splitting the input", "tabulated (many 3) (bool false)", True),
    ("the same map cannot promise true", "tabulated (many 3) (bool false) true", False),
    ("a missing key", "tabulated [.int 1] (bool false)", False),
    ("a duplicate key faults", "tabulated [.int 0, .int 0] (bool false)", False),
    ("a fault in a later row", "tabulated (many 2) (.call 1 [sub (int 1) (.var 0)])", False),
    ("a non-Boolean branch", "tabulated (many 3) (int 0)", False),
    ("all maps", "runs (ctx []) [] (maps (many 2) (many 3)) (.maps (.done (.case (.leaf ()))))", True),
    ("maps past what the engine goes over",
     "runs (ctx []) [] (maps (many 20) (many 10)) (.maps (.done (.case (.leaf ()))))", False),
    # Frames.
    ("reuse a quantified hypothesis with symbolic sequence membership and payloads", "maskedHistory", True),
    ("reuse a helper reading an unchanged field", "helperRead (bool true) false", True),
    ("the helper reads a changed field", "helperRead (bool true) true", False),
    ("the helper receives a changed gate", "helperRead (.op (.proj 1) [.var 0]) false", False),
    ("the helper argument faults after the write",
     "helperRead (.ite (.op (.proj 1) [.var 0]) (bool true) (.op (.arith .div true 64) [int 1, int 0])) false", False),
    ("reuse a quantified hypothesis across an unrelated write",
     "preserved (int 0) (pair (.list [.con 1 [val 1]]) (val 2))", True),
    ("a sequence gains an invalid element",
     "preserved (int 0) (pair (.list [.con 1 [val 1], .con 0 []]) (val 0))", False),
    ("a match arm reads the changed bound through three binders",
     "preserved (.op (.proj 1) [.var 3]) (pair (.list [.con 1 [val 1]]) (val 2))", False),
    ("a frame that reads what it shows", "Frame.decides fields shown", True),
    ("a frame that hides what it reads", "Frame.decides fields (frame .any ints)", False),
    ("a frame with a case left out",
     "Frame.decides fields { shown with tree := .move (.split 0) [.leaf (), .leaf ()] }", False),
    ("a conjunct that the step left alone",
     why(f"[says .model 0 {OLD}]", f".model 0 true {NEW}", f"(.same 0 0 {CELLS})", tables="fields [shown]"), True),
    ("a conjunct that reads what changed",
     why(f"[says .model 0 {OLD}]", ".model 0 true (pair (.val (.int 0)) (.cell 1))",
         "(.same 0 0 [(.cell 0, .val (.int 0)), (.cell 1, .cell 1)])", tables="fields [shown]"), False),
    ("a frame of the model for a predicate of the hint",
     why(f"[says .hint 0 {OLD}]", f".hint 0 true {NEW}", f"(.same 0 0 {CELLS})", tables="fields [shown]"), False),
    ("a hypothesis of the hint for a frame of the model",
     why(f"[says .hint 0 {OLD}]", f".model 0 true {NEW}", f"(.same 0 0 {CELLS})", tables="fields [shown]"), False),
    ("a frame with a fact that rules out a case", "Frame.decides fields (above positiveCell)", True),
    ("the same frame without the fact", "Frame.decides fields (above [])", False),
    ("a frame whose fact holds before and after", framed("positiveCell"), True),
    ("a frame whose fact may be false", framed("[]"), False),
    # Marks: cells that say whether another cell holds one of some values. `asked` has them.
    ("two marks of a cell that exclude each other", "asked.entails ⟨-1, [(1, 2), (1, 3)]⟩", True),
    ("the marks of two cells", "asked.entails ⟨-1, [(1, 2), (1, 4)]⟩", False),
    ("two marks of a cell with a value in common", "asked.entails ⟨-1, [(1, 2), (1, 5)]⟩", False),
    ("a mark is at most the sum of its parts", "asked.entails ⟨0, [(1, 5), (-1, 2), (-1, 3)]⟩", True),
    ("a mark and one of its parts", "asked.entails ⟨0, [(1, 5), (-1, 2)]⟩", False),
    ("a member is the mark for it", "turns asked .mem [.cell 0, exactly [1]] (.cell 2)", True),
    ("the values of a mark in another order", "turns asked .mem [.cell 0, exactly [2, 1]] (.cell 5)", True),
    ("the mark of other values", "turns asked .mem [.cell 0, exactly [1]] (.cell 3)", False),
    ("the mark of another cell", "turns asked .mem [.cell 1, exactly [2]] (.cell 3)", False),
    ("a member without a mark", "turns asked .mem [.cell 1, exactly [1]] (.cell 4)", False),
    ("a count of marks", "turns asked .len [.pick [.cell 2, .cell 4] (items [1, 2])] (.lin 0 [(1, 2), (1, 4)])", True),
    ("a count that forgets a mark", "turns asked .len [.pick [.cell 2, .cell 4] (items [1, 2])] (.lin 0 [(1, 2)])", False),
    ("a count of a cell that is no Boolean",
     "turns asked .len [.pick [.cell 2, .cell 0] (items [1, 2])] (.lin 0 [(1, 2), (1, 0)])", False),
    ("a set of two unknown elements", "among [.any [2, 4], .any [3, 5]]", True),
    ("the same set with an element of only one of them", "among [.cell 2, .any [3, 5]]", False),
    ("the same set with the marks of other values", "among [.any [3, 5], .any [2, 4]]", False),
    ("the same set as a list of both", "turns twice .toSet [.list [.cell 0, .cell 1]] (.list [.cell 0, .cell 1])", False),
    ("a Boolean cell supplies its own mark",
     "sieve (.op .eq [.var 1, bool true]) (.list []) (.pick [.cell 0] (items [7])) loose", True),
    ("the same bit cannot stand for its complement",
     "sieve (.op .eq [.var 1, bool false]) (.list []) (.pick [.cell 0] (items [7])) loose", False),
    ("a comprehension with a condition", "sieve isOne (.list []) (.pick [.cell 2] (items [7]))", True),
    ("the same with the bit of another condition", "sieve isOne (.list []) (.pick [.cell 3] (items [7]))", False),
    ("the same as if the condition held", "sieve isOne (.list []) (exactly [7])", False),
    ("a condition that is false gives something else", "sieve isOne (.list [.int 8]) (.pick [.cell 2] (items [7]))", False),
    ("a condition that is no Boolean", "sieve (.var 1) (.list []) (.pick [.cell 0] (items [7]))", False),
    ("the cases of a mark", "tells (.move (.split 5) [.leaf (), .leaf ()])", True),
    ("the cases of a mark with one left out", "tells (.move (.split 5) [.leaf ()])", False),
    ("the cases of another mark", "tells (.move (.split 2) [.leaf (), .leaf ()])", False),
    ("a state with its marks", "seated 1 2 [true, false, true, true]", True),
    ("a state with a mark that is wrong", "seated 1 2 [true, false, true, false]", False),
    ("a state with marks that it does not mean", "seated 0 2 [true, false, true, true]", False),
    # The half of a linear form.
    ("the half of a sum", middle(), True),
    ("the half without its upper bound", middle(0), False),
    ("the half without its lower bound", middle(1), False),
    ("the half of a sum that can be negative", middle(2), False),
    ("division rounds toward zero", "match eval model 64 [] (half (int (-3))) with | .ok (.int z) => z == -1 | _ => false",
     True),
    ("the half of a sum that can overflow", middle(4), False),
    ("a half that can overflow", middle(7), False),
    ("a third in place of the half", middle(by=3), False),
    # Quotient and remainder by a constant.
    ("a quotient", dividing("div", "(.cell 1)"), True),
    ("a quotient without its lower bound", dividing("div", "(.cell 1)", 0), False),
    ("a quotient without its upper bound", dividing("div", "(.cell 1)", 1), False),
    ("a quotient of a form that can be negative", dividing("div", "(.cell 1)", 2), False),
    ("a remainder", dividing("intRem", "(.lin 0 [(1, 0), (-3, 1)])"), True),
    ("a remainder of the other kind", dividing("rem", "(.lin 0 [(1, 0), (-3, 1)])"), True),
    ("a remainder of a form that can be negative", dividing("intRem", "(.lin 0 [(1, 0), (-3, 1)])", 2), False),
    ("the quotient in place of the remainder", dividing("intRem", "(.cell 1)"), False),
    ("a remainder by another number", dividing("intRem", "(.lin 0 [(1, 0), (-3, 1)])", by=4), False),
    ("a remainder by a negative number", dividing("intRem", "(.lin 0 [(1, 0), (-3, 1)])", by=-3), False),
    ("a remainder by zero", dividing("intRem", "(.lin 0 [(1, 0), (-3, 1)])", by=0), False),
    ("a quotient of the form three higher", dividing("div", "(.lin 1 [(1, 1)])", e="(add (.var 0) (int 3))"), True),
    ("the same, called the first quotient", dividing("div", "(.cell 1)", e="(add (.var 0) (int 3))"), False),
    ("a quotient of the form one higher, on the far side of a multiple",
     dividing("div", "(.lin 1 [(1, 1)])", e="(add (.var 0) (int 1))", more="⟨2, [(-1, 0), (3, 1)]⟩"), True),
    ("the same where the side is not known", dividing("div", "(.lin 1 [(1, 1)])", e="(add (.var 0) (int 1))"), False),
    ("a form below the divisor", "yields [⟨0, [(-1, 0)]⟩, ⟨-2, [(1, 0)]⟩] (.op (.arith .intRem true 64) [.var 0, int 3]) (.cell 0)", True),
    ("a form that can reach the divisor",
     "yields [⟨0, [(-1, 0)]⟩, ⟨-3, [(1, 0)]⟩] (.op (.arith .intRem true 64) [.var 0, int 3]) (.cell 0)", False),
    ("negative symbolic quotient truncates toward zero",
     dividing("div", "(.lin 0 [(-1, 1)])", e="(sub (int 0) (.var 0))", more="⟨1, [(-1, 0)]⟩"), True),
    ("a negative quotient still needs both bounds",
     dividing("div", "(.lin 0 [(-1, 1)])", 1, e="(sub (int 0) (.var 0))", more="⟨1, [(-1, 0)]⟩"), False),
    ("negative symbolic remainder keeps the dividend sign",
     dividing("intRem", "(.lin 0 [(-1, 0), (3, 1)])", e="(sub (int 0) (.var 0))", more="⟨1, [(-1, 0)]⟩"), True),
    ("negative symbolic remainder cannot use the unsigned residue",
     dividing("intRem", "(.lin 0 [(1, 0), (-3, 1)])", e="(sub (int 0) (.var 0))", more="⟨1, [(-1, 0)]⟩"), False),
    ("a remainder below zero keeps its sign", exact("intRem", -7, 3, "-1"), True),
    ("a quotient below zero is rounded toward zero", exact("div", -7, 3, "-2"), True),
    ("a quotient by zero faults", exact("div", 7, 0, "fault"), True),
    ("a remainder by zero faults", exact("rem", 7, 0, "fault"), True),
    ("a remainder of the other kind by zero faults", exact("intRem", 7, 0, "fault"), True),
    ("the least number by -1 overflows", exact("div", -128, -1, "fault"), True),
    ("`rem` of the least number by -1 faults, as its quotient does", exact("rem", -128, -1, "fault"), True),
    ("`intRem` of the least number by -1 is 0", exact("intRem", -128, -1, "0"), True),
    # An element at an unknown place.
    ("an element at a place that the facts give", "yields [⟨1, [(-1, 0)]⟩, ⟨-1, [(1, 0)]⟩] third (.val (.int 8))", True),
    ("the element before it", "yields [⟨1, [(-1, 0)]⟩, ⟨-1, [(1, 0)]⟩] third (.val (.int 7))", False),
    ("an element at a place that is one of two", "yields [⟨1, [(-1, 0)]⟩, ⟨-2, [(1, 0)]⟩] third (.val (.int 8))", False),
    ("an element at a place below zero", "faults [⟨1, [(1, 0)]⟩] third", True),
    ("an element past the end", "faults [⟨3, [(-1, 0)]⟩] third", True),
    ("an element at the last place", "faults [⟨2, [(-1, 0)]⟩, ⟨-2, [(1, 0)]⟩] third", False),
    # A quantifier over a range with unknown ends.
    ("some integer of a range that has it", ranging((1, 5), (5, 8), "(.exists_ span is5)"), True),
    ("some integer of a range that can start after it", ranging((1, 6), (5, 8), "(.exists_ span is5)"), False),
    ("some integer of a range that can end before it", ranging((1, 5), (4, 8), "(.exists_ span is5)"), False),
    ("some integer of a range that ends just before it", ranging((1, 5), (5, 8), "(.exists_ (span false) is5)"), False),
    ("some integer of a range that can be empty", ranging((1, 5), (0, 8), "(.exists_ span (bool true))"), False),
    ("no integer of a range", ranging((1, 4), (1, 4), "(.exists_ span is5)", "false"), True),
    ("all integers of a range", ranging((1, 9), (0, 8), "(.all span (upTo 8))"), True),
    ("all but the last integer of a range", ranging((1, 9), (0, 8), "(.all span (upTo 7))"), False),
    ("the same without the last", ranging((1, 9), (0, 8), "(.all (span false) (upTo 7))"), True),
    ("a range with a body that can fault", ranging((0, 9), (0, 8), "(.all span tenOver)"), False),
    ("the same range from one on", ranging((1, 9), (0, 8), "(.all span tenOver)"), True),
    ("a range that can be long", ranging((1, 9), (0, 100), "(.all span (upTo 100))"), False),
    # A set by kinds of element.
    ("the kinds of sorted sequences", "Nat.beq (kinds 3) 3", True),
    ("the same with too little fuel", "Nat.beq (kinds 3 10) 0", True),
    ("a sequence with a repeat", "ofKind 2 [1, 1, 3]", True),
    ("a sequence of another length", "ofKind 1 [1, 1, 3]", False),
    ("a sequence that is not sorted", "ofKind 2 [1, 3, 1]", False),
    ("a sequence with another value", "ofKind 2 [1, 1, 4]", False),
    ("all sequences are sorted", "covers 1 [.done (), .done (), .done ()]", True),
    ("the same with a kind left out", "covers 1 [.done (), .done ()]", False),
    ("the same with a kind too many", "covers 1 [.done (), .done (), .done (), .done ()]", False),
    ("the same where there are cells", "covers 1 [.done (), .done (), .done ()] [ints]", False),
    ("all sequences rise, which a repeat does not", "covers 2 [.done (), .done (), .done ()]", False),
    ("a sequence that is there", "reaches 0 [1]", True),
    ("another sequence in its place", "reaches 0 [2]", False),
    ("a sequence that is not known to be there", "reaches 9 [1]", False),
]

LIMIT = LIMITS["relay"]
HINT, STEP = f"(hint {LIMIT})", f"(stepCert {LIMIT})"
FIRST, SECOND = f"firstSteps {LIMIT}", f"secondSteps {LIMIT}"
FRAMES = f"decided (tables context.base.prog {HINT}) [turnOnly, turnOpen] "
AFTER = "(.con 0 [phases (.val waiting) (.cell 1), .cell 2, .cell 3])"


# The same constraint once more, now as one that judges a step. No check here covers that kind.
STEPPED = ("{ context with constraints := context.constraints ++ context.constraints.map fun k => "
           "{ k with source := { k.source with kind := .step } } }")


def start(cert: str = "startCert", pick: str = "pick", hint: str = HINT) -> str:
    return f"startCheck context {hint} place [turnOnly] {cert} {pick}"


def step(change: str = "", hint: str = HINT) -> str:
    return f"stepCheck context {hint} " + (f"{{ {STEP} with {change} }}" if change else STEP)


def pieces(*subs: str) -> str:
    return f"run := .any [.hole 0, .hole 1], subs := [{', '.join(f'({x}, [])' for x in subs)}]"


def parts(*subs: str) -> str:
    return f"run := .hole 0, subs := [(.any [.hole 0, .hole 1], [{', '.join(subs)}])]"


def halves(*subs: str) -> str:
    """The source state by itself, by the sign of a cell on which nothing in it depends."""
    return f"own := .move (.ask ⟨0, [(1, 3)]⟩) [.hole 0, .hole 1], ownSubs := [{', '.join(f'({x}, [])' for x in subs)}]"


def short(frame: int) -> str:
    return (f"frames := [turnOnly, turnWide, turnAll], run := .any [firstSteps {LIMIT} "
            f"(waitsShort 1 (.val waiting) (.cell 1) {frame}), {SECOND}]")


def rest(still: str = "[false, true, true, true]", hyp: int = 2, frame: int = 1) -> str:
    return (f"frames := [turnOnly, turnWhole, turnEvery, turnWide], run := .any [firstSteps {LIMIT} "
            f"(waitsRest 1 (.val waiting) (.cell 1) {still} {hyp} {frame}), {SECOND}]")


def piece(change: str, ranges: str) -> str:
    return f"F0.V11.Sym.stepRun context {HINT} {{ {STEP} with {change} }} {ranges}"


def of_source(state: str, i: int) -> str:
    return (f"Why.check (tables context.base.prog {HINT}) [turnOnly] (source context {HINT}) .model 2 true "
            f"{state} (.hyp {i})")


# The same on the toy model.
RELAY = [
    ("a start that cites the invariant as a hypothesis", start("(.move (.vacuous 0) [])"), False),
    ("a start that cites the source of a step",
     start("(.maps (.fresh (.guard invTotal (.done (.leaf (.keep [yes] [.cell 0, .cell 1, .cell 2, .val (.int 0)] "
           "[.hyp 1, .case (by2 2 ok ok)]))))))"), False),
    ("a start that calls the facts absurd", start("(.move (.absurd []) [])"), False),
    ("a path that the guard stops", start(pick="[.map [2, 2], .at 0]"), False),
    ("a path with a key left out", start(pick="[.map [0], .at 0]"), False),
    ("a path to no value", start(pick="[.map [0, 3], .at 0]"), False),
    ("a path that is too short", start(pick="[.map [0, 0]]"), False),
    ("a hint whose function 0 is false",
     start(hint=f"{{ {HINT} with q := ⟨[.lit (.bool false)], [], []⟩ }}"), False),
    ("the invariant of the source", of_source(f"{HINT}.shape", 1), True),
    ("the invariant of the successor, from that of the source", of_source(AFTER, 1), False),
    ("the invariant of the successor, as if assumed", of_source(AFTER, 3), False),
    ("without the inductive invariant", step(hint=f"{{ {HINT} with preds := [(.hint, 0)] }}"), False),
    ("without the facts", step(hint=f"{{ {HINT} with cube := {{ {HINT}.cube with facts := [] }} }}"), False),
    ("a successor past the bound of the hint", step(f"run := stepRun {LIMIT + 1}"), False),
    ("a step in two pieces", step(pieces(FIRST, SECOND)), True),
    ("a step without its second piece", step(pieces(FIRST)), False),
    ("a step with its pieces exchanged", step(pieces(SECOND, FIRST)), False),
    ("the first piece, beside a wrong one", piece(pieces(FIRST, FIRST), "0 1 0 0"), True),
    ("the wrong one", piece(pieces(FIRST, FIRST), "1 2 0 0"), False),
    ("a step in two parts of a group", step(parts(FIRST, SECOND)), True),
    ("a step without the second part", step(parts(FIRST)), False),
    ("a step with its parts exchanged", step(parts(SECOND, FIRST)), False),
    ("the first part, beside a wrong one", piece(parts(FIRST, FIRST), "0 1 0 1"), True),
    ("the wrong part", piece(parts(FIRST, FIRST), "0 1 1 2"), False),
    ("the source state in two pieces", step(halves("own", "own")), True),
    ("the source state without its second piece", step(halves("own")), False),
    ("the source state with a wrong second piece", step(halves("own", "own [.case exclusive]")), False),
    ("a source state that cannot be", step("own := .off"), False),
    ("no reason for one invariant of the model", step("own := own [.case exclusive]"), False),
    ("the reasons for two invariants exchanged", step("own := own [yes, .case exclusive]"), False),
    ("the source state without its range", step("own := (match own with | .arms ks => .arms ks.tail | t => t)"), False),
    ("no frame", step("frames := []"), False),
    ("a reason with the cells of its landing", step(short(1)), True),
    ("the same with a frame that reads a changed cell", step(short(2)), False),
    ("a landing with one look at the cells", step(rest()), True),
    ("the same with a mark on the changed cell", step(rest("[true, true, true, true]")), False),
    ("the same without a mark on the cell that is read", step(rest("[false, true, false, true]")), False),
    ("the same with a mark too few", step(rest("[false, true, true]")), False),
    ("the same with a mark too many", step(rest("[false, true, true, true, true]")), False),
    ("the same with a frame that reads the changed cell", step(rest(frame=2)), False),
    ("the same with a frame that does not say it is whole", step(rest(frame=3)), False),
    ("the same with a frame of part of the state", step(rest(frame=0)), False),
    ("the same from another hypothesis", step(rest(hyp=1)), False),
    ("a frame of part of the state that says it is whole", step("frames := [{ turnOnly with whole := true }]"), False),
    ("a frame that is not decided", step("frames := [turnOnly, turnOpen]"), False),
    ("the frames before it", FRAMES + "0 1", True),
    ("the frame itself", FRAMES + "1 2", False),
    ("a disabled branch as proof of a step", step("own := own (live := .leaf (.pick [.at 0]))"), False),
    ("`terminal`, which the model does not set", step("own := own (live := .leaf (.terminal yes))"), False),
    ("a start under a step constraint, which judges no start", start().replace("context", STEPPED, 1), True),
    ("a step under a step constraint that no landing answers", step().replace("context", STEPPED, 1), False),
]

GUARDED = "        require state.inv();\n"
# Label, text, replacement, does the start check hold, does the step check.
SOURCES = [
    ("the guard of the start lets everything through", GUARDED, GUARDED.replace("()", "() || true"), False, True),
    ("no start", GUARDED, GUARDED + "        require false;\n", False, True),
    ("every start is excluded", "served: 0 }", "served: LIMIT + 1 }", False, True),
    ("one start faults", "served: 0 }", "served: 0 / (turn - 1) }", False, True),
    ("a start breaks the invariant", "served: 0 }", "served: -1 }", False, True),
    ("a step without its guard", "require self.turn == p;", "", True, False),
    ("a step that leaves the invariant", "self.served + 1", "self.served - 1", True, False),
    ("an excluded state breaks an invariant", "    fn exclusive(self) -> Bool {\n        all",
     "    fn exclusive(self) -> Bool {\n        self.served <= LIMIT && all", True, False),
]


# A critical process never leaves. The certificate says so, and only the deadlock is in its way.
STUCK = ("        any p: Proc {\n", "        any p: Proc {\n            require self.pc[p] != Critical;\n")
STAYS = step("""run := .any [
  .move (.split 0) [.done (waits 1 (.val waiting) (.cell 1)),
    .move (.split 2) [.done (enters 1 (.val critical) (.cell 1)), .off], .off],
  .move (.split 1) [.done (waits 0 (.cell 0) (.val waiting)),
    .move (.split 2) [.off, .done (enters 0 (.cell 0) (.val critical))], .off]]""")
UNCHECKED = "{ context with base := { context.base with deadlock := false } }"
ENDS = STAYS.replace("run := ", "own := own (live := .leaf (.terminal (.hyp 1))), run := ")


def ending(f: int) -> str:
    """The same with `terminal`. Function 2 is `inv`, which hypothesis 1 says of every state."""
    return ENDS.replace("context", f"{{ context with base := {{ context.base with terminal := some {f} }} }}", 1)


# A state of that model without successors: process 1 is critical, and it is its turn.
STATE = (f"({HINT}.shape.inst fun i => match i with | 0 => critical | 1 => waiting | 2 => .int 1 | _ => .int 0)")
# A new function of the state, which `terminal` names, and what the evaluator says of that state.
TERMINALS = [
    (".lit (.bool true)", ".ok ([], none)", True),
    (".lit (.bool false)", ".ok ([], some .deadlock)", False),
    (".op (.arith .div true 64) [.lit (.int 1), .lit (.int 0)]", ".ok ([], some (.predicateFault _))", False),
    (".var 7", ".gap _", False),
]


def asked(body: str, says: str, value: bool) -> list[tuple[str, str, bool]]:
    """What `terminal` says without a raw successor, and whether the check takes it for an end."""
    base = "context.base"
    to = (f"{{ context with base := {{ {base} with terminal := some {base}.prog.funcs.length, prog := "
          f"{{ {base}.prog with funcs := {base}.prog.funcs ++ [{body}] }} }} }}")
    return [("", f"match ({to} : Context).base.look {STATE} with | {says} => true | _ => false", True),
            ("", ENDS.replace("(.hyp 1)", "(.case (.leaf ()))", 1).replace("context", to, 1), value)]


def theorems(rows: list[tuple[str, str, bool]]) -> str:
    return "".join(f"theorem control{i} : ({term}) = {str(value).lower()} := kernel_rfl%\n"
                   for i, (_, term, value) in enumerate(rows))


def checked(lean: Lean, cwd: Path, name: str, imports: str, rows: list[tuple[str, str, bool]]) -> list[str]:
    before = f"{imports}\n{RULES if name == 'Checks' else HEADER}\n"
    code, said = lean.module(cwd, name, before + theorems(rows))
    if code:
        wrong = {int(n) - before.count("\n") - 1 for n in re.findall(rf"^{name}\.lean:(\d+):", said, re.M)}
        raise SystemExit("\n".join(["not as expected:", *(rows[i][0] for i in sorted(wrong) if 0 <= i < len(rows)),
                                    said[:2000]]))
    return [f"{'accepted' if value else 'false'}\t{label}" for label, _, value in rows]


def reader(lean: Lean, cwd: Path) -> list[str]:
    """Change a file without changing its length, then read repeated subtrees at different types."""
    (cwd / "reader.json").write_text('{"a":1,"b":2}')
    (cwd / "rows.json").write_text('{"rows":[[[7,1],[7,1]],[[7,1],[7,2]]]}')
    lean.must(cwd, "Reader", """import SymRead
set_option Elab.async false
def first : Nat := sym% "reader.json" "a"
def second : Nat := sym% "reader.json" "b"
run_elab IO.FS.writeFile "reader.json" r#"{"a":3,"b":4}"#
def changed : Nat := sym% "reader.json" "a"
example : [first, second, changed] = [1, 2, 3] := rfl
open F0.V11.Sym
def certRows : List (Cert Nat) × List (Cert Int) := sym% "rows.json" "rows"
example : certRows = ([.done 1, .done 1], [.done 1, .done 2]) := rfl
""")
    # Leave asynchronous elaboration at its default here. Alternate files
    # with the same field, then corrupt a previously successful input.
    (cwd / "other.json").write_text('{"a":4}')
    (cwd / "nested.json").write_text('{"rows":[[[1,[[7,1],[6]]],[1,[[7,1],[6]]]],[[1,[[7,1],[6]]],[1,[[7,2],[6]]]]]}')
    lean.must(cwd, "Nested", """import SymRead
open F0.V11.Sym
def a : Nat := sym% "reader.json" "a"
def b : Nat := sym% "other.json" "a"
def c : Nat := sym% "reader.json" "a"
example : [a, b, c] = [3, 4, 3] := rfl
def trees : List (Cert Nat) × List (Cert Int) := sym% "nested.json" "rows"
example : trees = ([.arms [.done 1, .off], .arms [.done 1, .off]],
                   [.arms [.done 1, .off], .arms [.done 2, .off]]) := rfl
""")
    corrupt = rejected(lean, cwd, "Corrupt", "malformed overwritten certificate", """import SymRead
set_option Elab.async false
def before : Nat := sym% "other.json" "a"
example : before = 4 := rfl
run_elab IO.FS.writeFile "other.json" "{"
def after : Nat := sym% "other.json" "a"
""", "other.json:")
    return [corrupt, "accepted\tinterleaved files and nested certificates at two types",
            "accepted\tsymbolic fields follow a same-length change to the certificate",
            "accepted\trepeated symbolic subtrees respect their expected types and differing leaves"]


def source(lean: Lean, out: Path, i: int) -> str:
    label, old, new, starts, steps = SOURCES[i]
    text = SOURCE.read_text()
    if text.count(old) != 1:
        raise SystemExit(f"{label}: the text to replace is not there once")
    cwd = out / f"source{i}"
    lean.graph(cwd, text.replace(old, new))
    lean.must(cwd, "Data", toy.data("relay"))
    lean.must(cwd, "Checks", f"import Data\n{HEADER}\n" + theorems([("", start(), starts), ("", step(), steps)]))
    return f"source\t{label}: {'the step' if starts else 'the start'} is refused"


def deadlock(lean: Lean, out: Path) -> str:
    cwd = out / "deadlock"
    text = SOURCE.read_text()
    if text.count(STUCK[0]) != 1:
        raise SystemExit("deadlock: the text to replace is not there once")
    lean.graph(cwd, text.replace(*STUCK))
    lean.must(cwd, "Data", toy.data("relay"))
    lean.must(cwd, "Checks", f"import Data\n{HEADER}\n" + theorems([
        ("", start(), True), ("", STAYS, False), ("", STAYS.replace("context", UNCHECKED, 1), True),
        ("", ending(2), True), ("", ending(0), False), *(row for x in TERMINALS for row in asked(*x))]))
    return "\n".join([
        "source\ta deadlock: the step is refused, unless the model does not check deadlock or its "
        "`terminal` is proved",
        "source\t`terminal` is false without a raw successor: the step is refused",
        "source\t`terminal` faults without a raw successor: the step is refused",
        "source\t`terminal` has a gap without a raw successor: the step is refused"])


def rejected(lean: Lean, cwd: Path, name: str, label: str, text: str, message: str) -> str:
    code, said = lean.module(cwd, name, text)
    if code == 0 or message not in said:
        raise SystemExit(f"{label}: expected {message!r}, got {code}\n{said[:2000]}")
    return f"rejected\t{label}: {message}"


def around(context: str, place: str = "place") -> str:
    return (f"import Data\n{HEADER}\ntheorem bad : AroundC graph model {context} {place} :=\n"
            "  aroundC asked kernel_rfl% fun _ => kernel_rfl%\n")


def audits(lean: Lean, cwd: Path) -> list[str]:
    head = f"import Proof\n{HEADER}\n"
    lean.must(cwd, "SymHint", "")
    # Two writers that no list has: one is a program, and the other one only has the name of a writer.
    lean.must(cwd, "Helper", "def Helper.run (words : List String) : IO Unit := words.forM IO.println\n")
    lean.must(cwd, "NewHint", "")
    lean.must(cwd, "ByStates", head + f"theorem bad : {toy.STATEMENT} := (fun _ => _root_.result) @F0.V11.closedC\n")
    lean.must(cwd, "ByAxiom", head + f"axiom cheat : {toy.STATEMENT}\ntheorem bad : {toy.STATEMENT} := cheat\n")
    lean.must(cwd, "ByHint", f"import SymHint\n{head}theorem bad : {toy.STATEMENT} := _root_.result\n")
    for writer in ("Helper", "NewHint"):
        lean.must(cwd, f"By{writer}", f"import {writer}\n{head}theorem bad : {toy.STATEMENT} := _root_.result\n")
    lean.must(cwd, "BySearch", f"import V11Search\n{head}theorem bad : {toy.STATEMENT} := _root_.result\n")
    lean.must(cwd, "ByNothing", head + f"theorem bad (h : {toy.STATEMENT}) : {toy.STATEMENT} := h\n")
    says = {"ByStates": ("a proof that uses a state set", "uses the closure theorem"),
            "ByAxiom": ("a proof by an axiom", "unexpected axiom"),
            "ByHint": ("a proof that imports the certificate writer", "imports the hint module SymHint"),
            "ByHelper": ("a proof that imports a program", "imports the hint module Helper"),
            "ByNewHint": ("a proof that imports a writer that is new", "imports the hint module NewHint"),
            "BySearch": ("a proof that imports a search", "search or second reader"),
            "ByNothing": ("a proof that does not go through the symbolic theorem", "does not use")}
    found = []
    for name, (label, message) in says.items():
        text = toy.audit("bad", name)
        if name == "ByNothing":
            text = "".join(x for x in text.splitlines(True) if not x.startswith("example : Claim"))
        found.append(rejected(lean, cwd, f"Audit{name}", label, text, message))
    base = "{ context with base := { context.base with %s } }"
    wrong = "(kernel) application type mismatch"
    for name, label, term in [
            ("Deadlock", "a context that does not check deadlock", around(base % "deadlock := false")),
            ("Invariant", "a context without an invariant", around(base % "invariants := [0]")),
            ("Constraint", "a context without the constraint", around("{ context with constraints := [] }")),
            ("Next", "a context with another step", around(base % "next := 0")),
            ("Init", "another action as the start", around("context", "(place + 1)"))]:
        found.append(rejected(lean, cwd, f"Around{name}", label, term, wrong))
    return found


def main() -> None:
    build, out, exe, dump = (Path(x).resolve() for x in sys.argv[1:5])
    out.mkdir(parents=True)
    lean = Lean(build, exe, dump)
    subprocess.run(["just", "skeleton-control", build, exe, dump, "NumericRows", "PickedQuantifiers", "CaseBudget"],
                   cwd=HERE, check=True)
    toy.relay(lean, out)
    lean.must(out, "Rules", (HERE / "controls/Rules.lean").read_text())
    for model in LIMITS:
        toy.prove(lean, out, model)
    rules = out / "rules"
    rules.mkdir()
    with ThreadPoolExecutor(limited(4)) as pool:
        jobs = [pool.submit(checked, lean, rules, "Checks", "import Rules\nimport SourceStatementV11", CHECKS),
                pool.submit(checked, lean, out / "relay", "Checked", "import Data", RELAY),
                pool.submit(audits, lean, out / "relay"),
                pool.submit(reader, lean, rules)]
        sources = [pool.submit(source, lean, out, i) for i in range(len(SOURCES))]
        sources.append(pool.submit(deadlock, lean, out))
    wrong = [str(e) for job in (*jobs, *sources) if (e := job.exception())]
    if wrong:
        raise SystemExit("\n\n".join(wrong))
    lines = [line for job in jobs for line in job.result()] + [line for job in sources for line in job.result().splitlines()]
    (out / "controls.tsv").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))
    print(len(lines), "controls passed")


if __name__ == "__main__":
    main()
