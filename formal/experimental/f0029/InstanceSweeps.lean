import InstanceTargets
import FamilyLocals

/- Each production loop runs in declaration order. Reuse the successful
type keys as the input to the value loop, carrying the actual intermediate
state through both diagnostic collectors. -/
namespace F0029.Instance.Schedule
open _root_.Surface _root_.Surface.Check Family.Decl
open Pipeline.Surface.Tr.Fragment (run_root)
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev Step := String → St → St → Prop

inductive Walk (step : Step) : List String → St → St → Prop where
  | nil (s) : Walk step [] s s
  | cons {k ks s u t} : step k s u → Walk step ks u t → Walk step (k :: ks) s t

def readType (k : String) (s t : St) : Prop :=
  let d := s.consts.get! k
  (do let _ ← inUnit d.unit (constTy k d.item.name.span) : Check.M Unit).run s = .ok ((),t)

def readValue (k : String) (s t : St) : Prop :=
  let d := s.consts.get! k
  ∃ e, d.value = some e ∧
    (inUnit d.valueUnit do
      let _ ← withBody (freshBody (.const d.fromModel))
        (expr e (some (s.constTys.get! k)))).run s = .ok ((),t)

private theorem clean {s t : St} (act : Check.M Unit) (ok : act.run s = .ok ((),t)) :
    (Check.collect act).run s = .ok (none,t) := by
  unfold Check.collect
  change tryCatch ((act >>= fun _ => pure (none : Option Diag)).run s)
    (fun d => (pure (some d) : Check.M _).run s) = _
  rw [StateT.run_bind,ok]
  rfl

private theorem pass {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

private theorem sweep {α : Type} (act : String → α → Check.M (ForInStep α))
    (advance : α → String → α) {step : Step}
    (hit : ∀ k a s u, step k s u → (act k a).run s = .ok (.yield (advance a k),u))
    {ks s t} (proof : Walk step ks s t) (a : α) :
    (forIn ks a act).run s = .ok (ks.foldl advance a,t) := by
  induction proof generalizing a with
  | nil => rfl
  | cons one _ ih =>
    rw [List.forIn_cons,StateT.run_bind,hit _ _ _ _ one,pass]
    exact ih _

private theorem order (ks done : List String) (ds : List Diag) :
    ks.foldl (fun p k => (p.1,p.2 ++ [k])) (ds,done) = (ds,done ++ ks) := by
  induction ks generalizing done with
  | nil => simp
  | cons k ks ih => simp [List.foldl_cons,ih]

theorem run {s u t : St} {ks} (keys : s.constOrder = ks)
    (tys : Walk readType ks s u) (vals : Walk readValue ks u t) :
    defineConsts.run s = .ok ([],t) := by
  unfold defineConsts
  rw [StateT.run_bind,StateT.run_get,pure_bind]
  dsimp only
  rw [keys]
  generalize stepEq : (fun (_ : String) (_ : List Diag × List String) => _) = act
  have first (k a l r) (ok : readType k l r) :
      (act k a).run l = .ok (.yield (a.1,a.2 ++ [k]),r) := by
    rw [← stepEq]
    dsimp only
    rw [StateT.run_bind,StateT.run_get,pure_bind]
    dsimp only
    rw [StateT.run_bind,clean _ ok]
    rfl
  have done := sweep act (fun p k => (p.1,p.2 ++ [k])) first tys ([],[])
  rw [order,List.nil_append] at done
  rw [StateT.run_bind,done,pass]
  dsimp only
  generalize valueEq : (fun (_ : String) (_ : List Diag) => _) = value
  have second (k a l r) (ok : readValue k l r) :
      (value k a).run l = .ok (.yield a,r) := by
    obtain ⟨e,someValue,check⟩ := ok
    rw [← valueEq]
    dsimp only
    rw [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_bind,StateT.run_get,pure_bind]
    dsimp only
    rw [someValue]
    dsimp only
    rw [StateT.run_bind,clean _ check]
    rfl
  have next := sweep value (fun a _ => a) second vals []
  have idle (xs : List String) : xs.foldl (fun (a : List Diag) _ => a) [] = [] := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  rw [idle] at next
  rw [StateT.run_bind,next]
  rfl

theorem continueAt {s t : St} (done : defineConsts.run s = .ok ([],t)) :
    Calls.finish s = Calls.atBodies t := by
  have same : Calls.remaining.run s = Family.Decl.bodies.run t := by
    unfold Calls.remaining
    rw [StateT.run_bind,done]
    rfl
  rw [Calls.finish,Calls.atBodies,same]

run_cmd Induction.audit ``run
run_cmd Induction.audit ``continueAt
end F0029.Instance.Schedule
