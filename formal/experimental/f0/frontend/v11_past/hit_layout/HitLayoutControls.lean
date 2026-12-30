import HitLayout
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.HitLayout.Controls
open Surface

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def s : Span := ⟨0, 1⟩

def ty (name : String) (args : List TypeExpr := []) : TypeExpr :=
  .mk (.path ⟨[⟨name, s⟩], s⟩ args) s

def field (name : String) (t : TypeExpr) : FieldDecl := ⟨⟨name, s⟩, t, s⟩

def meter : Decl := .struct [field "#value" (ty "Int")]
def count := field "n" (ty "Int")
def counter := field "#counter" (ty "Meter")
def counters (k v : String) := field "#counter" (ty "Map" [ty k, ty v])

-- Two concrete declarations with the same payload make an index substitution observable.
def fixture (fs : List FieldDecl) : Env :=
  { decls := [("Meter", meter), ("Other", meter), ("State", .struct fs)],
    aliases := [], funcs := [], acts := [] }

-- field.spock and keyed.spock after the model's Counter = Meter substitution.
def direct := fixture [count, counter]
def keyed := fixture [count, counters "Bool" "Meter"]
def swapped := fixture [counter, count]
def newKey := fixture [count, counters "Int" "Meter"]
def newValue := fixture [count, counters "Bool" "Other"]

def accepts (env : Env) (k : Option Ty) : Bool :=
  (check env "State" 1 "#counter" 0 k).isSome

/-- Positive layouts retain both the field order and the unbounded
Meter payload needed by the later reader. -/
theorem reference_forms :
    (check direct "State" 1 "#counter" 0 none).map Layout.types =
      some [Ty.int, Ty.data 0] ∧
    (check keyed "State" 1 "#counter" 0 (some .bool)).map Layout.types =
      some [Ty.int, Ty.map Ty.bool (Ty.data 0)] ∧
    (check direct "State" 1 "#counter" 0 none).map Layout.raw =
      some [[[Ty.int]], [[Ty.int]], [[Ty.int, Ty.data 0]]] ∧
    (check keyed "State" 1 "#counter" 0 (some .bool)).map Layout.raw =
      some [[[Ty.int]], [[Ty.int]], [[Ty.int, Ty.map Ty.bool (Ty.data 0)]]] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def erased : Defs := [[[.never]], [[.never]], [[.never, .never]]]

/-- Slot order matters even though both fields erase to never. -/
theorem field_order :
    defsOf direct = .ok erased ∧ defsOf swapped = .ok erased ∧
    accepts direct none = true ∧ accepts swapped none = false ∧
    (check swapped "State" 0 "#counter" 0 none).isSome = true := by
  refine ⟨rfl, rfl, ?_⟩
  decide +kernel

/-- Require the exact map key type even when the entire map erases. -/
theorem map_key :
    defsOf keyed = .ok erased ∧ defsOf newKey = .ok erased ∧
    accepts keyed (some .bool) = true ∧ accepts newKey (some .bool) = false ∧
    accepts newKey (some .int) = true := by
  refine ⟨rfl, rfl, ?_⟩
  decide +kernel

/-- The value declaration must match even with identical payloads and
identical erased tables. Changing just the requested receiver restores a match. -/
theorem map_value :
    defsOf keyed = .ok erased ∧ defsOf newValue = .ok erased ∧
    accepts keyed (some .bool) = true ∧ accepts newValue (some .bool) = false ∧
    (check newValue "State" 1 "#counter" 1 (some .bool)).isSome = true := by
  refine ⟨rfl, rfl, ?_⟩
  decide +kernel

/-- A missing owner, a non-struct owner and an unresolved field type all fail. -/
theorem declaration_required :
    (recover direct "Missing").isNone = true ∧
    (recover { direct with decls := [("State", .atoms ["only"])] } "State").isNone = true ∧
    (recover (fixture [count, field "#counter" (ty "Missing")]) "State").isNone = true := by
  decide +kernel

/-- A valid first match cannot excuse a second declaration or duplicate field. -/
theorem unambiguous_only :
    accepts { direct with decls := direct.decls ++ [("State", .struct [])] } none = false ∧
    accepts { direct with decls := direct.decls ++ [("Meter", meter)] } none = false ∧
    accepts (fixture [counter, counter]) none = false := by
  decide +kernel

/-- The exact named field must exist at the requested slot. Equal types
at the same position with a different name do not suffice. -/
theorem slot_identity :
    (check direct "State" 2 "#counter" 0 none).isNone = true ∧
    accepts (fixture [count, field "other" (ty "Meter")]) none = false ∧
    (check direct "State" 1 "#counter" 1 none).isNone = true := by
  decide +kernel

/-- Direct and keyed paths cannot be interchanged. -/
theorem carrier_kind :
    accepts direct (some .bool) = false ∧ accepts keyed none = false := by
  decide +kernel

/-- A valid signature for the state does not supply a missing payload
signature. The raw table must load successfully for every declaration. -/
theorem payload_required :
    accepts { direct with decls := [("Meter", .struct [field "#value" (ty "Missing")]),
      ("Other", meter), ("State", .struct [count, counter])] } none = false := by
  decide +kernel

/-- A data index that points to an atom domain cannot be a struct receiver. -/
theorem struct_receiver :
    accepts { direct with decls := [("Meter", .atoms ["unit"]), ("Other", meter),
      ("State", .struct [count, counter])] } none = false := by
  decide +kernel

open Lean in
run_cmd do
  for root in [``mapM_at, ``recovered, ``signature_at, ``projection, ``zip_exact,
      ``int_exact, ``type_exact, ``check_sound, ``reference_forms, ``field_order,
      ``map_key, ``map_value, ``declaration_required, ``unambiguous_only,
      ``slot_identity, ``carrier_kind, ``payload_required, ``struct_receiver] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.HitLayout.Controls
