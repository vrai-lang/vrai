import HitRead
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.HitRead.Controls

set_option Elab.async false
set_option maxRecDepth 65536

-- field.spock and keyed.spock use Meter { #value: Int } and ready(self).
def meter (n : Int) : V := .con 0 [.int n]
def state (counter : V) : V := .con 0 [.int 1, counter]
def value : Core := .op (.proj 0) [.var 0]
def equals (n : Int) : Core := .op .eq [value, .lit (.int n)]
def division : Core := .op (.arith .div true 64) [value, .lit (.int 0)]
def prog : Prog :=
  ⟨[equals 0, equals 1, .op .eq [division, .lit (.int 1)], value], [], [[[.int]]]⟩

def direct : Goal := ⟨prog, [.int, .data 0], .field 1, 1⟩
def keyed : Goal := ⟨prog, [.int, .map .bool (.data 0)], .keyed 1, 1⟩
def key (b : Bool) : Option V := some (.bool b)
def pair (b : Bool) (n : Int) := pairOf (.bool b) (meter n)
def both (a b : Int) := state (.list [pair false a, pair true b])
def ready := state (meter 1)

/-- Field(1) requires no key and passes the actual meter to ready. -/
theorem direct_read :
    read direct ready none = .ok true ∧
    read direct (state (meter 0)) none = .ok false ∧
    read direct ready (key true) = .gap (.frame "carrier path") := by
  decide +kernel

/-- Keyed(1) uses precisely the supplied key, even with a hit elsewhere. -/
theorem keyed_read :
    read keyed (both 0 1) (key true) = .ok true ∧
    read keyed (both 0 1) (key false) = .ok false ∧
    read keyed (both 1 0) (key true) = .ok false ∧
    read keyed (both 1 0) (key false) = .ok true := by
  decide +kernel

/-- A required key cannot be omitted. Indexing a missing key faults even
when a different key is present and ready. -/
theorem missing_key :
    read keyed (both 0 1) none = .gap (.frame "carrier path") ∧
    read keyed (state (.list [pair true 1])) (key false) = .fault := by
  decide +kernel

/-- Strict key order rejects conflicting and identical duplicates as well
as a descending table. In each case unchecked lookup would hit. -/
theorem strict_keys :
    read keyed (state (.list [pair true 1, pair true 0])) (key true) =
      .gap (.frame "noncanonical carrier map") ∧
    read keyed (state (.list [pair true 1, pair true 1])) (key true) =
      .gap (.frame "noncanonical carrier map") ∧
    read keyed (state (.list [pair true 1, pair false 0])) (key true) =
      .gap (.frame "noncanonical carrier map") := by
  decide +kernel

/-- Canonical pairs require tag zero. Ordinary find ignores this tag. -/
theorem pair_tag :
    read keyed (state (.list [.con 1 [.bool true, meter 1]])) (key true) =
      .gap (.frame "noncanonical carrier map") := by
  decide +kernel

/-- The slot must exist, match the carrier kind and select exactly one
field even if the adjacent field has the same type and satisfies ready. -/
theorem fixed_slot :
    read { direct with carrier := .field 2 } ready none = .gap (.frame "carrier slot") ∧
    read { direct with carrier := .field 0 } ready none = .gap (.frame "carrier path") ∧
    read { keyed with carrier := .field 1 } (both 0 1) none = .gap (.frame "carrier path") ∧
    read ⟨prog, [.data 0, .data 0], .field 0, 1⟩ (.con 0 [meter 0, meter 1]) none =
      .ok false := by
  decide +kernel

/-- State tag, arity, payload and all map entries must fit the layout.
The predicate alone could succeed on each selected first projection. -/
theorem malformed :
    read direct (.con 1 [.int 1, meter 1]) none = .gap (.frame "state constructor") ∧
    read direct (.con 0 [.int 1, meter 1, meter 1]) none = .gap (.frame "tuple arity") ∧
    read direct (state (.con 0 [.int 1, .int 0])) none = .gap (.frame "payload arity") ∧
    read keyed (state (.list [pairOf (.bool false) (.int 0), pair true 1])) (key true) =
      .gap (.frame "value shape") := by
  decide +kernel

/-- The fixed predicate index matters. Missing and non-Boolean calls
remain query errors, distinct from a successful false result. -/
theorem fixed_predicate :
    read { direct with predicate := 0 } ready none = .ok false ∧
    read { direct with predicate := 0 } (state (meter 0)) none = .ok true ∧
    read { direct with predicate := 4 } ready none = .gap (.frame "function") ∧
    read { direct with predicate := 3 } ready none = .gap (.frame "predicate value") := by
  decide +kernel

/-- Division by zero in a reached Boolean predicate must propagate. -/
theorem query_fault :
    read { keyed with predicate := 2 } (both 0 1) (key true) = .fault := by
  decide +kernel

open Lean in
run_cmd do
  for root in [``receiver_sound, ``locate_sound, ``answer_sound, ``read_sound,
      ``direct_read, ``keyed_read, ``missing_key, ``strict_keys, ``pair_tag, ``fixed_slot,
      ``malformed, ``fixed_predicate, ``query_fault] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.HitRead.Controls
