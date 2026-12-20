import FamilyRecursion

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)
open Pipeline.Surface.Tr.Fragment (run_root)

-- First-error and empty-queue cases from FragmentLower and FragmentBodies.
private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

/-- Building the file order never changes the checker, even with repeated paths. -/
theorem first_error_nil (st : St) :
    (Check.firstError []).run st = .ok (none, st) := by
  unfold Check.firstError
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, ← Array.forIn_toList]
  generalize stepEq : (fun (u : SrcUnit) (_ : List String) => _) = step
  have walk (xs : List SrcUnit) (files : List String) :
      ∃ ys, (forIn xs files step).run st = .ok (ys, st) := by
    induction xs generalizing files with
    | nil => exact ⟨_, rfl⟩
    | cons u xs ih =>
      rw [List.forIn_cons, StateT.run_bind]
      rw [← stepEq] at *
      dsimp only
      split <;> exact ih _
  obtain ⟨ys, h⟩ := walk st.units.toList []
  rw [h]
  rfl

theorem drain_empty (st : St) (empty : st.pending = []) :
    drainPending.run st = .ok ([], st) := by
  unfold drainPending
  dsimp only
  erw [Std.Legacy.Range.forIn_eq_forIn_range']
  have steps : ([:checkDepth] : Std.Legacy.Range).size = 99999 + 1 := by decide
  rw [steps, List.range'_succ, List.forIn_cons]
  simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, pure_bind, empty]
  rfl


structure Preserved (t u : St) : Prop where
  root : Root u
  model : u.model = t.model
  calls : u.callables = t.callables
  defs : u.fnDefs = t.fnDefs
  empty : u.pending = []

theorem unchanged (u : St) (rs : List Frame.Ref) :
    let v := rs.foldl recordRef u
    v.cur = u.cur ∧ v.pending = u.pending ∧ v.callables = u.callables ∧
      v.refs = u.refs ∧ v.fnDefs = u.fnDefs := by
  induction rs generalizing u with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons p ps ih => exact ih (recordRef u p)

structure Accepted (hs : List Header) (h : Frame.Header) (s t u v : St) : Prop where
  success : (Check.run false).run s =
    .ok ({invariants := h.invs.map key, deadlock := h.deadlock},v)
  model : v.model = s.model
  calls : v.callables = t.callables
  defs : v.fnDefs = t.fnDefs
  resolution : Resolved hs h u v

set_option maxHeartbeats 1000000 in
theorem complete {ns id hs h s t u} (a : Tables ns id hs s t)
    (goals : Targets ns id hs h) (entries : s.model.entries = h.entries)
    (one : h.more = []) (req : h.tail ≠ .plain)
    (checked : defineCallables.run t = .ok ([], u))
    (keep : Preserved t u) (acyclic : Acyclic u) :
    Accepted hs h s t u (lowered id u h.init h.next h.invs) := by
  let v := lowered id u h.init h.next h.invs
  have resolution := resolve_all a goals keep.root keep.calls keep.defs
    (by rw [keep.model,a.model,entries]) one req
  obtain ⟨cur,pending,calls,refs,defs⟩ := unchanged (after id u h.init h.next) h.invs
  have zero : v.cur = 0 := cur.trans keep.root.cur
  have empty : v.pending = [] := pending.trans keep.empty
  have graph : edges v = edges u := congrArg (fun m x => m.getD x []) refs
  have same : v.callables = u.callables := calls
  have checkedGraph : Acyclic v := by
    intro x ps r hit
    rw [same] at hit
    rw [graph]
    exact acyclic x ps r hit
  refine ⟨?_,resolution.model.trans (keep.model.trans a.model),
    same.trans keep.calls,defs.trans keep.defs,resolution⟩
  have run := run_root _ _ u v keep.root.cur zero resolution.run
  rw [a.rest]
  unfold bodies
  rw [StateT.run_bind, checked, ok_bind, StateT.run_bind, first_error_nil, ok_bind]
  dsimp only
  rw [StateT.run_bind, run, ok_bind, StateT.run_bind, drain_empty v empty, ok_bind,
      StateT.run_bind, first_error_nil, ok_bind]
  dsimp only
  rw [StateT.run_bind, mark v checkedGraph]
  rfl

run_cmd Induction.audit ``complete

end F0029.Family.Decl
