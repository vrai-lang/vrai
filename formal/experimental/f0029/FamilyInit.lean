import FamilySetup
import FamilyNumbers

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Family.Decl.Replay
open Pipeline.Surface.Tr.Fragment (Header headerKey)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def valueType : Check.Ty → Check.Ty
  | .map _ t | .set t => t
  | _ => .bool

def typeIndex : Check.Ty → Nat
  | .def_ id => id
  | _ => 0

def asMap {s k env d e t}
    (eq : t = Check.Ty.map (.def_ carrierId) (valueType t))
    (h : Raw s k env d e (some (.map (.def_ carrierId) (valueType t))) (.map (.def_ carrierId) (valueType t))) :
    Raw s k env d e (some t) t := by
  generalize valueType t = v at *
  rw [eq]; exact h

def asSet {s k env d e t}
    (eq : t = Check.Ty.set (valueType t))
    (h : Raw s k env d e (some (.set (valueType t))) (.set (valueType t))) :
    Raw s k env d e (some t) t := by
  generalize valueType t = v at *
  rw [eq]; exact h

def asData {s k env d e t}
    (eq : t = Check.Ty.def_ (typeIndex t))
    (h : Raw s k env d e (some (.def_ (typeIndex t))) (.def_ (typeIndex t))) :
    Raw s k env d e (some t) t := by
  generalize typeIndex t = v at *
  rw [eq]; exact h

def initHeader := (source methods syntaxHeader.init).get (by kernel_rfl)

attribute [local irreducible] Check.stepAt Check.stepBlockAt Check.exprAt Check.exprBodyAt

def initProof (xs : List Ident) :
    Derivation (entry xs initHeader) (headerKey initHeader) (context schema.names stateId initHeader).scopes
      (Check.stepBlockAt checkDepth initHeader.2.body (.def_ stateId)) := by
  have r : Root (entry xs initHeader) := bodyRoot (by kernel_rfl)
  refine bodyStep (stateStep (Replay.record r (.inr rfl) (literal r bodyScope bodyState
    (by rw [ite_eq_right (by decide)]; kernel_rfl) ?_ (complete (by kernel_rfl)))))
  repeat' first
    | refine assignInt r (by kernel_rfl) (by dsimp only; kernel_rfl) (by kernel_rfl) ?_
    | refine assign (by kernel_rfl) (by kernel_rfl) (Replay.record r (.inr rfl) ?_) ?_
    | exact noFields
    | refine asMap (by kernel_rfl) (mapInit bodyScope r bodyAtoms (by kernel_rfl) (by kernel_rfl) (Replay.record r (.inr rfl) ?_))
    | exact asSet (by kernel_rfl) emptySet
    | refine asSet (by kernel_rfl) (Replay.singleton (Replay.record r (.inr rfl) ?_))
    | exact asData (by kernel_rfl) (bare r (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl))

run_cmd audit ``initProof

def initializer (xs : List Ident) :
    Segment schema.names stateId (declared xs) [initHeader] :=
  Segment.action initHeader (by kernel_rfl) rfl (initProof xs)

theorem initChecked (xs : List Ident) :
    ∃ u, (Check.defineCallable initHeader.1 none initHeader.2).run (declared xs) =
      .ok ((),putLog (declared xs) u) ∧ ∀ x, u.refs.getD x [] = [] := by
  have mem : initHeader ∈ methods :=
    List.mem_of_find?_eq_some (by kernel_rfl : source methods header.init = some initHeader)
  obtain ⟨u,v,graph⟩ := (initializer xs).replay (noCalls xs)
    (unused (of_decide_eq_true (by kernel_rfl))) (of_decide_eq_true (by kernel_rfl))
  have checked := visit_one (tablesAt xs) (startAt xs) mem v
  rw [put_capture] at checked
  refine ⟨u,checked,fun x => ?_⟩
  rw [graph]
  change (if headerKey initHeader = x then (initProof xs).calls else []) = []
  split <;> kernel_rfl

#print axioms initChecked
run_cmd audit ``initChecked
end F0029.Induction.Run
