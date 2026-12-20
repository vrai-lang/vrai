import InstanceDirect

/- Use the lower-level every-N body lemmas. Neither a complete nominal
name table nor the absence of declared constants is needed here. -/
namespace F0029.Instance.Direct
open _root_.Surface _root_.Surface.Check Family.Decl
open Pipeline.Surface.Tr.Fragment (Schema Header headerKey RecordScope headers run_root
  leaveBody bodyLoop bodyLoop_nil)
set_option maxHeartbeats 1800000
set_option Elab.async false

variable {s : St} {i : Nat} {h : Frame.Input} {ns : Family.Decl.Names}
  {owner : Schema} {hs : List Header} {l : Log}

structure MethodsReady (owner : Schema) (ns : Family.Decl.Names) (i : Nat)
    (hs : List Header) (s : St) : Prop where
  scope : RecordScope owner i s
  size : s.units.size = 1
  plain : s.units[0]!.file.items.all (Calls.simple owner) = true
  list : s.units[0]!.file.items.flatMap headers = hs
  valid : hs.all (Methods.valid owner ns) = true
  args : hs.all (fun f => argumentsOK f.2) = true
  installed : ∀ f ∈ hs, s.callables.get? (headerKey f) = some (Methods.callable ns i f.2)
  empty : s.pending = []
  outside : s.within = none

theorem MethodsReady.start (a : MethodsReady owner ns i hs s) :
    defineCallables.run s = (bodyLoop hs []).run s := by
  rw [single_loop a.scope a.size (fun _ hx => Calls.single
    (List.all_eq_true.mp a.plain _ hx)),a.list]

theorem MethodsReady.run (a : MethodsReady owner ns i hs s) (r : Root s)
    (v : Visits ns i s hs (capture s) l) :
    defineCallables.run s = .ok ([],putLog s l) := by
  have walk (xs : List Header) (sub : xs ⊆ hs) (u t : Log) (seq : Visits ns i s xs u t) :
      (bodyLoop xs []).run (putLog s u) = .ok ([],putLog s t) := by
    induction seq with
    | nil l => exact bodyLoop_nil _ [] a.empty
    | @cons f tail u mid last body _ ih =>
      have scope : RecordScope owner i (putLog s u) :=
        ⟨⟨a.scope.plain.cur,a.scope.plain.root,a.scope.plain.subs,a.scope.plain.structs,
          a.scope.plain.types⟩,a.scope.other,a.scope.hit,a.scope.layout⟩
      have mem := sub (show f ∈ f :: tail from .head _)
      rw [body_cons scope (List.all_eq_true.mp a.valid _ mem)
        (List.all_eq_true.mp a.args _ mem) (a.installed _ mem) body]
      have back : {leaveBody (putLog s u) (putLog (enterBody ns i f s) mid) with cur := 0} =
          putLog s mid := by
        unfold leaveBody putLog enterBody
        dsimp only
        rw [← r.cur,← a.outside,← r.synthetic]
      rw [back]
      exact ih (fun _ hx => sub (.tail _ hx))
  rw [a.start]
  exact walk hs (List.Subset.refl _) _ _ v

theorem Requests.logged (q : Requests i h s) (l : Log) : Requests i h (putLog s l) :=
  ⟨⟨q.root.cur,q.root.root,q.root.uses,q.root.record,q.root.mono,q.root.synthetic,
    q.root.dispatch⟩,q.entries,q.direct,q.named,q.init,q.next,q.invs⟩

theorem finish (q : Requests i h s) (a : MethodsReady owner ns i hs s)
    (v : Visits ns i s hs (capture s) l) (acyclic : Acyclic (putLog s l)) :
    Calls.atBodies s = .ok (info h,{result i h (putLog s l) with effects := []}) := by
  let t := putLog s l
  let u := result i h t
  obtain ⟨cur,pending,calls,refs,_⟩ := unchanged (after i t h.init h.next) h.invs
  have zero : u.cur = 0 := cur.trans q.root.cur
  have empty : u.pending = [] := pending.trans a.empty
  have graph : edges u = edges t := congrArg (fun m x => m.getD x []) refs
  have same : u.callables = t.callables := calls
  have safe : Acyclic u := by
    intro x ps r hit
    rw [same] at hit
    rw [graph]
    exact acyclic x ps r hit
  have settings := run_root _ _ t u q.root.cur zero (lower (q.logged l))
  unfold Calls.atBodies bodies
  rw [StateT.run_bind,a.run q.root v,pass,StateT.run_bind,first_error_nil,pass]
  dsimp only
  rw [StateT.run_bind,settings,pass,StateT.run_bind,drain_empty u empty,pass,
      StateT.run_bind,first_error_nil,pass]
  dsimp only
  rw [StateT.run_bind,mark u safe]
  rfl

theorem noEdges (none : ∀ x, l.refs.getD x [] = []) : Acyclic (putLog s l) := by
  intro _ _ _ _
  refine ⟨1,by decide,?_⟩
  simp [edges,putLog,none,Safe]

#print axioms finish
run_cmd Induction.audit ``finish
run_cmd Induction.audit ``noEdges
end F0029.Instance.Direct
