import TupleEnum

namespace TupleProof.Dispatch
open SourceSem Surface

def emit (l : Column) (x : Val) (ys : Batch) : Run :=
  .done (ys.map fun y => l.row (y.getD x)) false

def select (l : Column) (x : Val) (fallback : Batch) : List (Val × Batch) → Run
  | [] => emit l x fallback
  | (k,ys) :: rest =>
    match (Res.ok (decide (x = k)) : Res Bool) with
    | .ok true => emit l x ys
    | .ok false => select l x fallback rest
    | .fault => .done [] true
    | .gap g => .gap g

def valid (l : Column) (v : Val) : Bool :=
  match v with
  | .record t [f] (.cons x .nil) => t == l.owner && f == l.field && l.scalar.valid x
  | _ => false

def accepts (l : Column) (live : Bool) (ys : Batch) :=
  (!live || !ys.isEmpty) && ys.all (fun v => v.all l.scalar.valid)

def Plan.check (p : Plan) (c : Ctx) (starts : List Val) :=
  let ok := accepts p.col c.frame.deadlock.enabled
  starts.all (valid p.col) && ok p.otherwise && p.tests.all (fun a => ok a.2)

def Bridge (c : Ctx) (p : Plan) : Prop :=
  ∀ x, step c (p.col.row x) = select p.col x p.otherwise p.tests ∧ preds c (p.col.row x) = []

private theorem select_ok {l x live last ts}
    (hx : l.scalar.valid x) (h : accepts l live last)
    (hs : ts.all (fun a : Val × Batch => accepts l live a.2)) :
    ∃ ws, select l x last ts = .done ws false ∧
      (live = true → ws ≠ []) ∧ ∀ w ∈ ws, ∃ y, w = l.row y ∧ l.scalar.valid y := by
  have good (ys : Batch) (hy : accepts l live ys) :
      ∃ ws, emit l x ys = .done ws false ∧
        (live = true → ws ≠ []) ∧ ∀ w ∈ ws, ∃ y, w = l.row y ∧ l.scalar.valid y := by
    simp only [accepts,Bool.and_eq_true,List.all_eq_true] at hy
    refine ⟨_,rfl,?_,?_⟩
    · intro hl
      simpa [hl] using hy.1
    intro w hw
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hw
    exact ⟨_,rfl,by cases y with
      | none => exact hx
      | some z => exact hy.2 _ mem⟩
  induction ts with
  | nil => exact good _ h
  | cons a ts ih =>
    obtain ⟨k,ys⟩ := a
    simp only [List.all_cons,Bool.and_eq_true] at hs
    rw [select]
    cases decide (x = k)
    · exact ih hs.2
    · exact good _ hs.1

private theorem raw {v : Val} {ws} (h : v ∈ dedup ws) : v ∈ ws := by
  induction ws with
  | nil => exact h
  | cons a as ih =>
    rw [dedup,List.mem_cons] at h
    exact List.mem_cons.mpr (h.imp_right fun t => ih (List.mem_filter.mp t).1)

theorem establishContext {c starts p}
    (bridge : Bridge c p) (ok : p.check c starts) : ContextSafe c starts := by
  simp only [Plan.check,Bool.and_eq_true,List.all_eq_true] at ok
  have closed := fun x (hx : p.col.scalar.valid x) =>
    select_ok hx ok.1.2 (List.all_eq_true.mpr ok.2)
  apply byInvariant (fun v => ∃ x, v = p.col.row x ∧ p.col.scalar.valid x)
  · intro v hv
    have h := ok.1.1 v hv
    unfold valid at h
    split at h <;> try contradiction
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨_,by rw [h.1.1,h.1.2]; rfl,h.2⟩
  · rintro _ ⟨x,rfl,hx⟩ w edge
    obtain ⟨ws,e,_,hw⟩ := closed x hx
    simp only [Follows,successors,(bridge x).1,e] at edge
    exact hw w (raw edge)
  · rintro _ ⟨x,rfl,hx⟩
    obtain ⟨ws,e,live,_⟩ := closed x hx
    simp [diagnose,(bridge x).1,(bridge x).2,e,firstIndex]
    exact live

theorem establish {g m c starts p} (loaded : load g m = .ready c starts)
    (bridge : Bridge c p) (ok : p.check c starts) : Safe g m :=
  onGraph loaded (establishContext bridge ok)

def Safety (g : Graph) (m : String) : Prop :=
  ∃ i c starts, read g m = some i ∧ load i.graph m = .ready c starts ∧
    Bridge c i.plan ∧ Safe i.graph m

theorem fromRead (g m) (hit : (read g m).isSome)
    (ready : (F0.loaded ((read g m).get hit).graph m).isSome)
    (bridge : Bridge ((F0.loaded ((read g m).get hit).graph m).get ready).val.1
        ((read g m).get hit).plan)
    (ok : ((read g m).get hit).plan.check
        ((F0.loaded ((read g m).get hit).graph m).get ready).val.1
        ((F0.loaded ((read g m).get hit).graph m).get ready).val.2) : Safety g m :=
  ⟨_,_,_,(Option.some_get hit).symm,((F0.loaded _ _).get ready).property,bridge,establish ((F0.loaded _ _).get ready).property bridge ok⟩

macro "prove_dispatch" : tactic => `(tactic| (
  apply TupleProof.Dispatch.fromRead _ _ (by decide +kernel) (by decide +kernel)
  · intro x; exact ⟨rfl,rfl⟩
  · exact rfl))

end TupleProof.Dispatch
