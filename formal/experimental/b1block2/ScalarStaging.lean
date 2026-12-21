import ScalarActuals

namespace B1.V1.Strict
open Surface F0029.Machine
open TypedTLA (ValEnv)

def saved (vs : Values) := vs.map fun (b,v) => (b.name,v)

def Runs (p : At) (ρ : ValEnv) (as : List Child) : Observation → Prop
  | .fault => p.actuals as = .fault ∧
      ∀ b, (hide (as.map Child.binding) b).evalIn p.depth p.calls ρ = .err
  | .values us vs => p.actuals as = .ok us ∧ Parameters (as.map Child.param) us vs ∧
      keys vs = as.map (·.id.text) ∧
      ∀ b, (hide (as.map Child.binding) b).evalIn p.depth p.calls ρ =
        b.evalIn p.depth p.calls (stage ρ (saved vs))

variable {r : ReaderAt} {p : At} {ρ : ValEnv} {as : List Child}

private theorem actuals_cons (a : Child) :
    p.actuals (a :: as) = (do
      let u ← p.source a
      let us ← p.actuals as
      pure (u :: us)) := rfl

private theorem hide_cons (a : Child) (b) :
    (hide ((a :: as).map Child.binding) b).evalIn p.depth p.calls ρ =
    match p.machine ρ a with
    | .ok v => (hide (as.map Child.binding) b).evalIn p.depth p.calls
        (ρ.extend (temp a.id.text) v)
    | .err => .err := by
  simp only [hide,List.map_cons,List.foldr_cons,Child.binding,Term.evalIn,At.machine]
  cases a.term.evalIn p.depth p.calls ρ <;> rfl

-- Left-to-right, in the original caller, stopping exactly at a reached
-- argument fault. The continuation can ignore every formal.
theorem runs (ready : ∀ a ∈ as, Ready r a) {o} (ev : children p ρ as = some o) :
    Runs p ρ as o := by
  induction as generalizing ρ o with
  | nil =>
    cases ev
    exact ⟨rfl,.nil,rfl,fun _ => rfl⟩
  | cons a as ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ready
    rw [children] at ev
    split at ev
    · next u v left right =>
      obtain ⟨_,test,rest⟩ := Option.bind_eq_some_iff.mp ev
      obtain ⟨out,step,last⟩ := Option.bind_eq_some_iff.mp rest
      have more := ih tail step
      have same := equalAt_iff.mp (guard_ok.mp test)
      cases out with
      | fault =>
        cases last
        obtain ⟨src,mach⟩ := more
        refine ⟨?_,fun b => ?_⟩
        · rw [actuals_cons,left,src]; rfl
        · rw [hide_cons,right]; exact mach b
      | values us vs =>
        cases last
        obtain ⟨src,params,names,mach⟩ := more
        refine ⟨?_,.cons head.legal head.scalar same params,?_,fun b => ?_⟩
        · rw [actuals_cons,left,src]; rfl
        · exact congrArg (List.cons a.id.text) names
        · rw [hide_cons,right]; exact mach b
    · next left right =>
      cases ev
      refine ⟨?_,fun b => ?_⟩
      · rw [actuals_cons,left]; rfl
      · rw [hide_cons,right]
    · contradiction

private theorem otherKey {x} {vs : Values} (absent : x ∉ keys vs) :
    stage ρ (saved vs) (temp x) = ρ (temp x) := by
  induction vs generalizing ρ with
  | nil => rfl
  | cons pair vs ih =>
    change x ∉ pair.1.name :: keys vs at absent
    simp only [List.mem_cons,not_or] at absent
    change stage (ρ.extend (temp pair.1.name) pair.2) (saved vs) _ = _
    rw [ih absent.2]
    simp [ValEnv.extend,temp_inj,absent.1]

def Holds (ρ : ValEnv) (vs : Values) :=
  ∀ pair ∈ vs, ρ (temp pair.1.name) = some pair.2

theorem holds {vs : Values} (nd : (keys vs).Nodup) : Holds (stage ρ (saved vs)) vs := by
  induction vs generalizing ρ with
  | nil => simp [Holds]
  | cons pair vs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp (show (pair.1.name :: keys vs).Nodup from nd)
    change Holds (stage (ρ.extend (temp pair.1.name) pair.2) (saved vs)) (pair :: vs)
    unfold Holds
    refine List.forall_mem_cons.mpr ?_
    exact ⟨by rw [otherKey ne]; simp [ValEnv.extend],ih tail⟩

-- A real user binder cannot overwrite any staged slot. A nested call
-- may reuse the same slots in its own expression-local environment.
private theorem reveal_aux {vs : Values} {xs : Bindings}
    (names : xs.map Prod.fst = keys vs) (legal : ∀ x ∈ keys vs, Lex.allowed x = true)
    (hit : Holds ρ vs) (depth calls b) :
    (reveal xs b).evalIn depth calls ρ = b.evalIn depth calls (enter ρ vs) := by
  induction vs generalizing xs ρ with
  | nil => cases xs <;> first | rfl | contradiction
  | cons pair vs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      change x.1 :: xs.map Prod.fst = pair.1.name :: keys vs at names
      obtain ⟨key,tail⟩ := List.cons.inj names
      obtain ⟨a,ls⟩ := List.forall_mem_cons.mp (show ∀ x ∈ pair.1.name :: keys vs, _ from legal)
      have got := hit pair (List.mem_cons_self ..)
      have next : Holds (ρ.extend pair.1.name pair.2) vs := by
        intro y mem
        simp [ValEnv.extend,Ne.symm (fresh a y.1.name),hit y (List.mem_cons_of_mem _ mem)]
      change (Term.bind x.1 (.name (temp x.1)) (reveal xs b)).evalIn _ _ _ = _
      rw [key,Term.evalIn,machine_name got]
      exact ih tail ls next

theorem reveal_all {vs : Values} (ready : ∀ a ∈ as, Ready r a)
    (names : keys vs = as.map (·.id.text)) (nd : (keys vs).Nodup) (t : Term) :
    (reveal (as.map Child.binding) t).evalIn p.depth p.calls (stage ρ (saved vs)) =
      t.evalIn p.depth p.calls (enter (stage ρ (saved vs)) vs) := by
  refine reveal_aux ?_ ?_ (holds nd) _ _ _
  · rw [List.map_map,names]; rfl
  · rw [names]
    intro x mem
    obtain ⟨a,hit,rfl⟩ := List.mem_map.mp mem
    exact (ready a hit).legal

end B1.V1.Strict
