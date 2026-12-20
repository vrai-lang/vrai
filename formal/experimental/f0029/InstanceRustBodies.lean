import RustSearchPredicates
import InstanceRustInit
import InstanceMembers

/- Extend the actual initial log with segments covering the entire tail.
   Outside recorded sites, the same checker state remains available to
   the model settings pass. -/
namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check Family.Decl
open Pipeline.Surface.Tr.Fragment (checkedHeader)
open Instance.Run (start methods initDecl tables initialPart beforeStep dispatch afterStep prior later)

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

theorem callsOfVisits {owner ns id hs s t xs l u}
    (a : Tables ns id hs s t) (b : Start owner ns id hs t)
    (sub : xs ⊆ hs) (visits : Visits ns id t xs l u) :
    calls (xs.map checkedHeader) (putLog t l) = some (putLog t u) := by
  induction visits with
  | nil => rfl
  | @cons h tail l mid last body _ ih =>
    have step := visitOne a b (sub (show h ∈ h :: tail from .head _))
      (Visits.cons body (.nil mid))
    rw [List.map_cons,calls,step]
    exact ih (fun _ hx => sub (.tail _ hx))

def restPart := beforeStep.join (dispatch.join afterStep)
def remainingMethods := prior ++ ([Instance.Run.next] ++ later)

theorem splitMethods : methods = initDecl :: remainingMethods := by kernel_rfl

theorem remainingSchedule :
    (atBodies true).1.tail = remainingMethods.map checkedHeader := by
  rw [itinerary,splitMethods]
  rfl

theorem separated : (initialPart.sites ++ restPart.sites).Nodup :=
  of_decide_eq_true (by kernel_rfl)

def bodyNotes := restPart.summary.get (by kernel_rfl) initialNotes

def recordedPost (t : St) : Prop :=
  ∃ v, t = putLog Instance.Run.declared v ∧ notes v = bodyNotes ∧
    ∀ x, v.refs.getD x [] = restPart.outgoing x

theorem recordedBodies : ∃ t, Bodies (atBodies true).1 (atBodies true).2 t ∧ recordedPost t := by
  apply recordedTail
  intro u init
  obtain ⟨_,nd,disjoint⟩ := List.nodup_append.mp separated
  have free : Free u restPart.sites := fun x hx =>
    init.fresh x fun h => disjoint x h x hx rfl
  obtain ⟨v,visits,tracking,_,refs⟩ := restPart.run u nd free
  have sub : remainingMethods ⊆ methods := by
    rw [splitMethods]
    exact fun _ h => .tail _ h
  have hits := callsOfVisits tables start sub visits
  have flushed := drain_empty (putLog Instance.Run.declared v) start.empty
  refine ⟨_,?_,v,rfl,?_,?_⟩
  · rw [remainingSchedule]
    have done := callsContinue hits (Bodies.done flushed)
    rwa [List.append_nil] at done
  · exact (tracking _ (Option.some_get (show restPart.summary.isSome = true by kernel_rfl)).symm).trans
      (congrArg _ init.annotations)
  · intro x
    rw [refs,init.edges,List.nil_append]

def bodyPost (r : Bool) (t : St) : Prop :=
  if r then recordedPost t else t = dispatched

theorem swept (r : Bool) :
    ∃ t, Bodies (atBodies r).1 (atBodies r).2 t ∧ bodyPost r t := by
  cases r with
  | false => exact ⟨_,plainBodies,rfl⟩
  | true => exact recordedBodies

theorem callables (r : Bool) :
    ∃ t, defineCallables.run (baseState r) = .ok ([],t) ∧ bodyPost r t := by
  obtain ⟨t,passed,post⟩ := swept r
  exact ⟨t,Bodies.pass (scheduled_at r) passed,post⟩

/-- Each dispatched step contributes an edge even in plain mode. -/
theorem emittedEdges (s : St) (id : Nat) (caller : String) (targets : List String) (x : String) :
    (emitted s id caller targets).refs.getD x [] =
      s.refs.getD x [] ++ (if caller = x then targets else []) := by
  have fold (l : Log) (ys : List String) :
      (ys.foldl (fun z y => (z.ensure id).edge caller y true) l).refs.getD x [] =
        l.refs.getD x [] ++ (if caller = x then ys else []) := by
    induction ys generalizing l with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons,ih,edge_lookup,Log.ensures.2]
      split <;> simp
  exact fold (Family.Decl.capture s) targets

theorem rejectDroppedEdges :
    defineCallables.run (baseState false) ≠ .ok ([],before) := by
  have two : chosenPlan.2.2.length = 2 := by
    have eq : chosenPlan.2.2 = (actions false).map methodKeyOf := by
      have hit : dispatchPlan false = some chosenPlan := (Option.some_get _).symm
      simp only [dispatchPlan,Bind.bind,Option.bind,Option.pure_def] at hit
      repeat' (split at hit <;> first | contradiction | dsimp only at hit | skip)
      exact congrArg (fun p : Nat × String × List String => p.2.2) (Option.some.inj hit).symm
    have count := congrArg List.length (order false)
    simp only [names,List.length_map] at count
    simp [eq,actions,tailOf,count]
  intro wrong
  have eq := (Prod.mk.inj (Except.ok.inj (plainSweep.symm.trans wrong))).2
  have grew := emittedEdges before chosenPlan.1 chosenPlan.2.1 chosenPlan.2.2 chosenPlan.2.1
  change dispatched.refs.getD _ _ = _ at grew
  rw [eq,ite_eq_left (by rfl)] at grew
  have n := congrArg List.length grew
  simp [two] at n

#print axioms rejectDroppedEdges
run_cmd Induction.audit ``rejectDroppedEdges
#print axioms callsOfVisits
#print axioms swept
#print axioms callables
run_cmd Induction.audit ``callsOfVisits
run_cmd Induction.audit ``swept
run_cmd Induction.audit ``callables

end F0029.RustSearch.Kernel
