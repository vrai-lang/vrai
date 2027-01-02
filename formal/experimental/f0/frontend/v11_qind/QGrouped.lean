import QRestricted

namespace F0.V11.QInd
open Sym

/-- A fair action may group several next steps under an extra guard.
For legality, a total guard can only remove results. Enabledness is
always checked on the original, guarded action. -/
def Box.partsOf (b : Box) (q : Prog) (j : Job) : List Job :=
  match j with
  | ⟨n+1,env,.require e (.arms as)⟩ =>
    if b.forall (fun c => defined ((sev q c n env e).bind (Sv.truth c))) then
      splitJobs q q.acts.length ⟨n,env,.arms as⟩
    else [j]
  | _ => [j]

theorem parts_sound {b : Box} {ρ q j Q} (sat : b.dom.Sat ρ)
    (ok : ∀ t ∈ b.partsOf q j, Good (t.exec q ρ) Q) : Good (j.exec q ρ) Q := by
  unfold Box.partsOf at ok
  split at ok
  · split at ok
    · rename_i test
      obtain ⟨c,sc,h⟩ := verified sat test
      obtain ⟨v,eq⟩ := defined_some h
      have val := bool_result sc eq
      have pass := good_runs ok
      rw [split_eq] at pass
      simp only [Job.exec,run,interp,runStep,insts_map,eval] at val pass ⊢
      rw [val]
      cases v
      · exact good_none
      · exact pass
    · exact ok _ List.mem_cons_self
  · exact ok _ List.mem_cons_self

def Box.grouped (b : Box) (f : Fairness) : List Job :=
  (b.fairJobs f).flatMap fun x => b.partsOf f.table x.2

/-- Indices are local to the jobs extracted from this pair of links.
Every next job needs a proof. Those cited by a fairness clause use the
intersection of the links and no more fuel than the fair action. -/
structure MatchPlan where
  fuel : Nat
  links : List Nat

def Box.runAt (b : Box) (r : Restriction) (p : Program) (f : Fairness)
    (a : MatchPlan) (x : Job × Nat) : Bool :=
  if x.2 ∈ a.links then
    Nat.ble a.fuel x.1.fuel && b.passed r (common p.prog f.table) {x.1 with fuel := a.fuel}
  else b.passed r p.prog x.1

def Aligned (js : List Job) (n : Nat) : List Job → List Nat → Prop
  | [], [] => True
  | x :: xs, i :: is =>
    (match nth js i with
     | some u => u.env = x.env ∧ u.act = x.act ∧ Nat.ble n x.fuel = true
     | none => False) ∧ Aligned js n xs is
  | _, _ => False

theorem aligned_mem {js n xs is} (h : Aligned js n xs is) {x : Job} (m : x ∈ xs) :
    ∃ i ∈ is, ∃ u, nth js i = some u ∧ u.env = x.env ∧ u.act = x.act ∧ n ≤ x.fuel := by
  induction xs generalizing is with
  | nil => cases m
  | cons y ys ih =>
    cases is with
    | nil => cases h
    | cons i is =>
      rcases List.mem_cons.mp m with rfl | m
      · have hit := h.1
        split at hit <;> try contradiction
        rename_i u eq
        exact ⟨i,List.mem_cons_self,u,eq,hit.1,hit.2.1,Nat.ble_eq.mp hit.2.2⟩
      · obtain ⟨k,mk,pass⟩ := ih h.2 m
        exact ⟨k,List.mem_cons_of_mem _ mk,pass⟩

variable {b : Box} {r : Restriction} {a : MatchPlan} {p : Program} {f : Fairness} {ρ : Nat → V}

theorem checked_next (sat : b.dom.Sat ρ) (free : Free r.pairs ρ)
    (ok : (b.next p).zipIdx.all (b.runAt r p f a) = true) :
    Good (runs (Job.exec p.prog ρ) (b.next p)) (b.arrives r (b.shape.inst ρ)) := by
  apply good_runs
  intro t m
  obtain ⟨i,mem⟩ := List.mem_iff_getElem?.mp m
  have check := List.all_eq_true.mp ok (t,i) (List.mem_zipIdx_iff_getElem?.mpr mem)
  simp only [Box.runAt] at check
  split at check
  · obtain ⟨le,pass⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨ws,run_,each⟩ := passed_sound sat free pass
    exact ⟨ws,transferred (common_extends p.prog f.table) (u := {t with fuel := a.fuel})
      ⟨rfl,rfl,Nat.ble_eq.mp le⟩ run_,each⟩
  · exact passed_sound sat free check

theorem checked_fair {ws} (sat : b.dom.Sat ρ) (free : Free r.pairs ρ)
    (tables : common p.prog f.table = common f.table p.prog)
    (ok : (b.next p).zipIdx.all (b.runAt r p f a) = true)
    (links : Aligned (b.next p) a.fuel (b.grouped f) a.links)
    (ran : runs (Job.exec p.prog ρ) (b.next p) = .done ws false)
    {k} (m : k ∈ f.clauses) :
    Good (runs (Job.exec f.table ρ) (b.fair f k)) (· ∈ ws) := by
  apply good_runs
  intro t mt
  apply parts_sound sat
  intro x mx
  have here : x ∈ b.grouped f := List.mem_flatMap.mpr ⟨(k,t),
    List.mem_flatMap.mpr ⟨k,m,List.mem_map_of_mem mt⟩,mx⟩
  obtain ⟨i,mi,u,eq,args,body,le⟩ := aligned_mem links here
  have mem := nth_mem eq
  rw [nth_get] at eq
  have check := List.all_eq_true.mp ok (u,i) (List.mem_zipIdx_iff_getElem?.mpr eq)
  simp only [Box.runAt,mi,ite_true] at check
  obtain ⟨bound,pass⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨us,action,_⟩ := passed_sound sat free pass
  have step := transferred (common_extends p.prog f.table) (u := {u with fuel := a.fuel}) (v:=u)
    ⟨rfl,rfl,Nat.ble_eq.mp bound⟩ action
  rw [tables] at action
  exact ⟨us,transferred (common_extends f.table p.prog) (u := {u with fuel := a.fuel}) ⟨args,body,le⟩ action,
    fun _ h => member_of_runs step h ran mem⟩

end F0.V11.QInd
