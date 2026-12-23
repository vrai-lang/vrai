import SourceConstraints
import ConstraintData

/-! Ways a constraint or a witness could hide a failure. Each is refuted for
the source in `controls.spock`, through the reader the corpus models use.
Compile beside `graph.json`, the exported syntax of that file, and those of
`ambiguous.spock`, `nat.spock` and `nat_constant.spock`. -/

namespace F0.Constrained.Controls
open SourceSem
open SourceDraft (stateIn edgeIn)
set_option Elab.async false
set_option maxRecDepth 65536

def subject : Surface.Graph := inputGraph% "graph.json"

def at' (x : Int) : Val := .record "State" ["x"] (.ofList [.int x])

/-- A model of the file, once the kernel has seen the reader accept it. -/
def model (m : String) (ok : (read subject m).toOption.isSome = true) : Context :=
  (read subject m).toOption.get ok

def good := model "good" (by decide +kernel)
def cutOff := model "cut_off" (by decide +kernel)
def unsatisfiable := model "unsatisfiable" (by decide +kernel)
def hiddenStart := model "hidden_start" (by decide +kernel)
def hiddenSuccessor := model "hidden_successor" (by decide +kernel)
def maskedDeadlock := model "masked_deadlock" (by decide +kernel)

theorem goodBound : Bound subject "good" .full good := ⟨rfl,rfl⟩
theorem cutOffBound : Bound subject "cut_off" .full cutOff := ⟨rfl,rfl⟩
theorem unsatisfiableBound : Bound subject "unsatisfiable" .full unsatisfiable := ⟨rfl,rfl⟩
theorem hiddenStartBound : Bound subject "hidden_start" .full hiddenStart := ⟨rfl,rfl⟩
theorem hiddenSuccessorBound : Bound subject "hidden_successor" .full hiddenSuccessor := ⟨rfl,rfl⟩
theorem maskedDeadlockBound : Bound subject "masked_deadlock" .full maskedDeadlock := ⟨rfl,rfl⟩

/-! ### Positive -/

def slot : List SourceDraft.Setting := [("constraints",2)]
def witness : Witness := ⟨policy,[],slot,[[at' 0,at' 1,at' 2]],none⟩
def hints : List (List (List Hint)) := [[[some (0,1)],[some (0,2)],[some (0,0)]]]
def cutHints : List (List (List Hint)) := [[[some (0,1)],[some (0,2)],[none]]]

theorem good_safe : SafeC subject "good" .full :=
  whole_sound (w := witness) (starts := [some (0,0)]) (hints := hints) (by decide +kernel)

/-- Every successor of the last state is excluded. That is not a deadlock. -/
theorem cut_off_safe : SafeC subject "cut_off" .full :=
  whole_sound (w := witness) (starts := [some (0,0)]) (hints := cutHints) (by decide +kernel)

/-! ### An unsatisfiable constraint has no verdict of either kind -/

theorem unsatisfiable_no_safe : ¬ SafeC subject "unsatisfiable" .full := by
  rw [safeC_iff unsatisfiableBound]
  exact no_start (by decide +kernel) (by decide +kernel)

private theorem first_start {c : Base} {ks} : ∀ {tr}, path c tr → SourceDraft.allowed ks tr →
    ∃ v ∈ c.starts, stateIn ks v = .ok true
  | [], p, _ => p.elim
  | [v], p, a => ⟨v,p,a⟩
  | _::_::_, p, a => first_start p.1 a.2

theorem unsatisfiable_no_violation (tr f) :
    ¬ ViolationC subject "unsatisfiable" .full tr f := by
  rintro ⟨c,b,h⟩
  cases b.1.symm.trans unsatisfiableBound.1
  have out : ∀ v ∈ unsatisfiable.base.starts, stateIn unsatisfiable.filters v ≠ .ok true := by
    decide +kernel
  have some : unsatisfiable.filters ≠ [] := by decide +kernel
  unfold Context.ViolationC at h
  split at h
  · contradiction
  · exact h.elim
  · obtain ⟨v,hv,ok⟩ := first_start h.2.1 h.2.2.1
    exact out v hv ok

/-! ### A constraint cannot hide a broken invariant -/

theorem hidden_start_no_safe : ¬ SafeC subject "hidden_start" .full := by
  rw [safeC_iff hiddenStartBound]
  exact hidden_start (v := at' 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem hidden_successor_no_safe : ¬ SafeC subject "hidden_successor" .full := by
  rw [safeC_iff hiddenSuccessorBound]
  exact hidden_successor (v := at' 0) (w := at' 9) (by decide +kernel)
    (.start (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-! ### A constraint cannot mask a deadlock -/

def stuck : Witness := ⟨policy,[],slot,[[at' 2,at' 1,at' 0]],some .deadlock⟩

theorem masked_deadlock_found :
    ViolationC subject "masked_deadlock" .full [at' 2,at' 1,at' 0] .deadlock :=
  violation (w := stuck) (by decide +kernel) rfl

theorem masked_deadlock_no_safe : ¬ SafeC subject "masked_deadlock" .full := by
  rw [safeC_iff maskedDeadlockBound]
  obtain ⟨c,b,h⟩ := masked_deadlock_found
  cases b.1.symm.trans maskedDeadlockBound.1
  exact exclusive (by decide +kernel) h

/-! ### Values, names and faults follow the engine -/

def orderFault := model "order_fault" (by decide +kernel)
def lateFault := model "late_fault" (by decide +kernel)
theorem orderFaultBound : Bound subject "order_fault" .full orderFault := ⟨rfl,rfl⟩
theorem lateFaultBound : Bound subject "late_fault" .full lateFault := ⟨rfl,rfl⟩

/-- A lexicographic order of sets would call this model safe. -/
theorem order_fault_no_safe : ¬ SafeC subject "order_fault" .full := by
  rw [safeC_iff orderFaultBound]
  exact failing (v := at' 0) (f := .predicateFault 0) (by decide +kernel)
    (.start (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem order_stop_safe : SafeC subject "order_stop" .full :=
  whole_sound (w := witness) (starts := [some (0,0)]) (hints := hints) (by decide +kernel)

/-- No constrained counterexample rests on a fault. -/
theorem fault_no_violation {c : Context} {tr f} (some : c.filters ≠ []) (bad : certain f = false) :
    ¬ c.ViolationC tr f := by
  intro h
  unfold Context.ViolationC at h
  split at h
  · contradiction
  · exact h
  · rw [bad] at h
    cases h.1

theorem late_fault_no_violation (tr n) :
    ¬ ViolationC subject "late_fault" .full tr (.predicateFault n) := by
  rintro ⟨c,b,h⟩
  cases b.1.symm.trans lateFaultBound.1
  exact fault_no_violation (by decide +kernel) rfl h

/-- `resolveName` would read `X` as `A::X` and call this model safe. -/
theorem ambiguous_refused :
    (match read (inputGraph% "ambiguous.json") "ambiguous" with
      | .error (.admission e) => e == "ambiguous name"
      | _ => false) = true := by decide +kernel

/-! ### An empty collection does not hide the type of its elements

The engine stores `x - 1` as a `Nat` and faults at x = 0. Nothing here converts
it, so each of these models would be safe if `Seq<Nat>` had rules. -/

def natSubject : Surface.Graph := inputGraph% "nat.json"

def natModel (m : String) (ok : (read natSubject m).toOption.isSome = true) : Context :=
  (read natSubject m).toOption.get ok

def natField := natModel "field" (by decide +kernel)
def natBinding := natModel "binding" (by decide +kernel)
def natParameter := natModel "parameter" (by decide +kernel)
def natResult := natModel "result" (by decide +kernel)
theorem natFieldBound : Bound natSubject "field" .full natField := ⟨rfl,rfl⟩
theorem natBindingBound : Bound natSubject "binding" .full natBinding := ⟨rfl,rfl⟩
theorem natParameterBound : Bound natSubject "parameter" .full natParameter := ⟨rfl,rfl⟩
theorem natResultBound : Bound natSubject "result" .full natResult := ⟨rfl,rfl⟩

def held (x : Int) : Val := .record "Held" ["x","l"] (.ofList [.int x,.seq .nil])
def plain (x : Int) : Val := .record "Plain" ["x"] (.ofList [.int x])

theorem nat_field_no_safe : ¬ SafeC natSubject "field" .full := by
  rw [safeC_iff natFieldBound]
  exact unclean (v := held 0) (by decide +kernel)
    (.start (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem nat_binding_no_safe : ¬ SafeC natSubject "binding" .full := by
  rw [safeC_iff natBindingBound]
  exact unclean (v := plain 0) (by decide +kernel)
    (.start (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem nat_parameter_no_safe : ¬ SafeC natSubject "parameter" .full := by
  rw [safeC_iff natParameterBound]
  exact unclean (v := plain 0) (by decide +kernel)
    (.start (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem nat_result_no_safe : ¬ SafeC natSubject "result" .full := by
  rw [safeC_iff natResultBound]
  exact unclean (v := plain 0) (by decide +kernel)
    (.start (by decide +kernel) (by decide +kernel)) (by decide +kernel)

def natConstraint := natModel "constraint_nat" (by decide +kernel)
def natAction := natModel "action_result" (by decide +kernel)
def natNoResult := natModel "action_no_result" (by decide +kernel)
theorem natConstraintBound : Bound natSubject "constraint_nat" .full natConstraint := ⟨rfl,rfl⟩
theorem natActionBound : Bound natSubject "action_result" .full natAction := ⟨rfl,rfl⟩
theorem natNoResultBound : Bound natSubject "action_no_result" .full natNoResult := ⟨rfl,rfl⟩

/-- The state itself is clean by the canonical rules, which know `Nat`. Only the
constraint needs v1.1, and it must check the state as well. -/
theorem constraint_nat_clean : natConstraint.base.diagnostic (held 0) = .ok none := by
  decide +kernel

theorem constraint_nat_no_safe : ¬ SafeC natSubject "constraint_nat" .full := by
  rw [safeC_iff natConstraintBound]
  exact no_start (by decide +kernel) (by decide +kernel)

theorem action_result_no_safe : ¬ SafeC natSubject "action_result" .full := by
  rw [safeC_iff natActionBound]
  exact unclean (v := plain 0) (by decide +kernel)
    (.start (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- The type of an action counts even where the action has no result. -/
theorem action_no_result_no_safe : ¬ SafeC natSubject "action_no_result" .full := by
  rw [safeC_iff natNoResultBound]
  exact unclean (v := plain 0) (by decide +kernel)
    (.start (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem nat_constant_refused :
    (match read (inputGraph% "nat_constant.json") "constant" with
      | .error (.admission e) => e == "constant type"
      | _ => false) = true := by decide +kernel

/-! ### Altered evidence is refused -/

def try' (m : String) (w : Witness) (hs := hints) : Bool :=
  whole subject m .full w [some (0,0)] hs

theorem intact : try' "good" witness = true := by decide +kernel

theorem altered :
    try' "good" {witness with policy := "canonical-finite/1"} = false ∧
    try' "good" {witness with constraints := []} = false ∧
    try' "good" {witness with constraints := [("constraints",3)]} = false ∧
    try' "good" {witness with constraints := slot ++ slot} = false ∧
    try' "good" {witness with omitted := [("constraints",2)]} = false ∧
    try' "good" {witness with failure := some .deadlock} = false ∧
    try' "good" {witness with states := [[at' 0,at' 1]]} = false ∧
    try' "good" {witness with states := [[at' 0,at' 1,at' 7]]} = false ∧
    try' "good" witness [[[some (0,1)],[some (0,2)],[none]]] = false ∧
    try' "good" witness [[[some (0,1)],[some (0,1)],[some (0,0)]]] = false ∧
    try' "good" witness [[[some (0,1)],[some (0,2)]]] = false ∧
    whole subject "good" .full witness [none] hints = false ∧
    whole subject "good" (.projected slot []) {witness with omitted := slot}
      [some (0,0)] hints = false := by decide +kernel

/-- The evidence of a sound model proves nothing about the others. -/
theorem borrowed :
    try' "unsatisfiable" witness = false ∧ try' "hidden_start" witness = false ∧
    whole subject "hidden_start" .full witness [some (0,0),none] hints = false ∧
    whole subject "hidden_successor" .full {witness with states := [[at' 0]]}
      [some (0,0)] [[[none]]] = false ∧
    try' "masked_deadlock" witness [[[some (0,1)],[some (0,2)],[]]] = false ∧
    trace subject "hidden_start" .full ⟨policy,[],slot,[[at' 9]],some (.predicateFalse 0)⟩ = false ∧
    trace subject "hidden_successor" .full
      ⟨policy,[],slot,[[at' 9,at' 0]],some (.predicateFalse 0)⟩ = false := by decide +kernel

/-- The v1.0 reader still refuses a constrained model outright. -/
theorem v1_refuses : (Canonical.read subject "good").toOption.isNone = true := by decide +kernel

/-- The claim names the constraint. Without it there is no claim to make. -/
theorem named {scope pending out} : ¬ SourceDraft.ClaimC subject "good" scope [] pending out := by
  rintro ⟨c,r,_,_,_,k,_⟩
  cases r.symm.trans goodBound.1
  exact absurd k (by decide +kernel)

end F0.Constrained.Controls
