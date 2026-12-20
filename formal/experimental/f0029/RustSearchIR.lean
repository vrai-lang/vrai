import CertifiedRun.Cover

/- Direct replay for #585. Keep the ordered IR values, even when two
   states coincide. No relation on the set of visited states could
   identify the particular path returned by the engine. -/
namespace F0029.RustSearch
open SpockIR Pipeline.Lowering

def returned (r : M α) : Bool := r.toOption.isSome

theorem returned_ok {r : M α} (h : returned r = true) : ∃ v, r = .ok v := by
  cases r with
  | error => cases h
  | ok v => exact ⟨v,rfl⟩

def containsRow (r : M (List Val)) (x : Val) : Bool :=
  match r with
  | .ok xs => SpockCert.memB x xs
  | .error _ => false

theorem containsRow_ok {r : M (List Val)} {x : Val} (h : containsRow r x = true) :
    ∃ xs, r = .ok xs ∧ x ∈ xs := by
  cases r with
  | error => cases h
  | ok xs => exact ⟨xs,rfl,SpockCert.memB_iff.mp h⟩

/-- The index is in the ordered IR invariant list, before the generated
    type predicate is inserted into the translated slot list. -/
structure FirstFalse (c : Ctx) (x : Val) (i : Nat) : Prop where
  typed : InTy c (stateTy c.prog) x
  step : ∃ ys, c.successors x = .ok ys
  defined : ∀ f ∈ c.prog.model.invariants, ∃ b, c.predicate f x = .ok b
  earlier : ∀ f ∈ c.prog.model.invariants.take i, c.predicate f x = .ok true
  failed : ∃ f, c.prog.model.invariants[i]? = some f ∧ c.predicate f x = .ok false

def falseAt (c : Ctx) (x : Val) (i : Nat) : Bool :=
  match c.prog.model.invariants[i]? with
  | none => false
  | some f => (c.predicate f x).toOption == some false

def firstFalseB (c : Ctx) (x : Val) (i : Nat) : Bool :=
  @decide _ (CertifiedRun.rangeD c (stateTy c.prog) x) &&
  returned (c.successors x) &&
  c.prog.model.invariants.all (fun f => returned (c.predicate f x)) &&
  (c.prog.model.invariants.take i).all (fun f => holds (c.predicate f x)) &&
  falseAt c x i

variable {c : Ctx} {x : Val} {i : Nat}

theorem firstFalse_ok (h : firstFalseB c x i = true) : FirstFalse c x i := by
  simp only [firstFalseB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, holds_iff] at h
  obtain ⟨⟨⟨⟨ty,step⟩,all⟩,before⟩,bad⟩ := h
  refine ⟨ty,returned_ok step,fun f m => returned_ok (all f m),before,?_⟩
  unfold falseAt at bad
  split at bad
  · contradiction
  · next f hf =>
      obtain ⟨b,hb⟩ := returned_ok (all f (List.mem_of_getElem? hf))
      rw [hb] at bad
      cases b
      · exact ⟨f,hf,hb⟩
      · cases bad

/-- Every prefix state has a complete, clean expansion. Follow precisely
    the advertised edge through the constraints, with no stutter rule. -/
def Path (c : Ctx) (i : Nat) : Val → List Val → Prop
  | v, [] => FirstFalse c v i
  | v, w :: ws =>
    (∃ ys, c.successors v = .ok ys ∧ IRLocal c v ys) ∧
    Certificate273.Next c v w ∧ Path c i w ws

def pathB (c : Ctx) (i : Nat) : Val → List Val → Bool
  | v, [] => firstFalseB c v i
  | v, w :: ws =>
    CertifiedRun.row c v && containsRow (c.successors v) w &&
    holds (c.inModel v w) && pathB c i w ws

theorem path_ok : ∀ {v ws}, pathB c i v ws = true → Path c i v ws
  | _, [], h => firstFalse_ok h
  | v, w :: ws, h => by
    simp only [pathB, Bool.and_eq_true, holds_iff] at h
    obtain ⟨ys,expansion,mem⟩ := containsRow_ok h.1.1.2
    exact ⟨CertifiedRun.row_sound h.1.1.1,⟨ys,expansion,mem,h.1.2⟩,path_ok h.2⟩

theorem path_refutes : ∀ {v ws}, Path c i v ws → IRReach c v → ¬ IRSafe c
  | v, [], final, reach, safe => by
    obtain ⟨f,atIndex,bad⟩ := (show FirstFalse c v i from final).failed
    obtain ⟨_,_,localChecks⟩ := safe.local_ v reach
    have good := localChecks.holds.2 f (List.mem_of_getElem? atIndex)
    rw [bad] at good
    cases good
  | _, _ :: _, path, reach, safe => by
    rw [Path] at path
    obtain ⟨_,⟨_,step,mem,admitted⟩,rest⟩ := path
    exact path_refutes rest (.step reach step mem admitted) safe

def Replay (c : Ctx) (i : Nat) : List Val → Prop
  | [] => False
  | x :: xs => CertifiedRun.initial c = true ∧ Certificate273.Init c x ∧ Path c i x xs

def replayB (c : Ctx) (i : Nat) : List Val → Bool
  | [] => false
  | v :: vs =>
    CertifiedRun.initial c && containsRow c.initStates v && holds (c.stateIn v) && pathB c i v vs

theorem replay_ok {xs : List Val} (h : replayB c i xs = true) :
    Replay c i xs ∧ ¬ IRSafe c := by
  cases xs with
  | nil => cases h
  | cons v vs =>
    simp only [replayB, Bool.and_eq_true, holds_iff] at h
    obtain ⟨starts,init,mem⟩ := containsRow_ok h.1.1.2
    have path := path_ok h.2
    exact ⟨⟨h.1.1.1,⟨starts,init,mem,h.1.2⟩,path⟩,path_refutes path (.init init mem h.1.2)⟩

#print axioms replay_ok
end F0029.RustSearch
