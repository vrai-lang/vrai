import FamilyFinish
import Pipeline.Surface.Tr.FragmentBodies

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)

open Pipeline.Surface.Tr.Fragment
  (Schema receiver RecordScope owner_type leaveBody checkBody bodyLoop bodyLoop_nil
    checkedHeader SimpleItem run_root fn_items headers)

-- The supported action can additionally bind a carrier parameter.
def argumentsOK (f : FnItem) : Bool :=
  match f.params with
  | [] => true
  | [.mk x _ _] => f.selfParam.isSome && x.text != "self"
  | _ => false

def context (ns : Names) (id : Nat) (h : Header) : Check.Body :=
  let self := h.2.selfParam.isSome
  let args := h.2.params.zip ((h.2.params.mapM (Methods.param ns)).getD [])
  let bindings := args.map fun (.mk n pt _,t) => (n.text,t,Check.Opaque.ofType pt)
  { ctx := match h.2.kind with | .fn => .fn | .action => .action
    scopes := [bindings ++ (if self then [("self",.def_ id,.none)] else [])]
    owner := receiver id h.1.isSome
    hasSelf := self
    selfTy := if self then .def_ id else .bool }

def enterBody (ns : Names) (id : Nat) (h : Header) (st : St) : St :=
  { st with
    within := some (headerKey h)
    synthetic := lawCopy h.1 h.2
    selfTy? := receiver id h.1.isSome
    body := context ns id h }

private theorem catch_run {α : Type} {a : Check.M α} {k : Check.Diag → Check.M α} {t : St} :
    (tryCatch a k).run t = tryCatch (a.run t) (fun d => (k d).run t) := rfl

private theorem wrapped (ns : Names) (st : St) (id : Nat) (h : Header) (act : Check.M Unit) :
    (do
      modify fun s => { s with within := some (headerKey h), synthetic := lawCopy h.1 h.2 }
      withSelfTy (receiver id h.1.isSome) (withBody (context ns id h) act)
      modify fun s => { s with within := none, synthetic := false } : Check.M Unit).run st =
      (act.run (enterBody ns id h st)).map (fun r => ((), leaveBody st r.2)) := by
  simp only [withSelfTy, withBody, StateT.run_bind, StateT.run_get, StateT.run_modify,
    StateT.run_pure, pure_bind, catch_run]
  cases eq : act.run (enterBody ns id h st) with
  | ok r => cases r; unfold enterBody at eq; rw [eq]; rfl
  | error d => unfold enterBody at eq; rw [eq]; rfl

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

theorem callable_body {s id st ns} (scope : RecordScope s id st) {h : Header}
    (ok : Methods.valid s ns h = true) (args : argumentsOK h.2 = true)
    (hit : st.callables.get? (headerKey h) = some (Methods.callable ns id h.2)) :
    (Check.defineCallable h.1 none h.2).run st =
      ((checkBody id h.2).run (enterBody ns id h st)).map (fun r => ((), leaveBody st r.2)) := by
  rcases h with ⟨o,f⟩
  simp only [Methods.valid, Bool.and_eq_true, Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨_,own⟩,_⟩,ts,params⟩ := ok
  have key : (callableKey o f).run st = .ok (headerKey (o,f),st) := by
    cases o <;> simp [callableKey,q,Check.unit,scope.plain.cur,scope.plain.root,headerKey] <;> rfl
  have owner : (o.mapM namedType).run st = .ok (receiver id o.isSome,st) := by
    cases o with
    | none => rfl
    | some x =>
      have eq : x.text = s.state := eq_of_beq own
      have hit : st.names.get? x.text = some (.def_ id) := by rw [eq,scope.hit]
      simp only [Option.mapM, StateT.run_map, owner_type st scope.plain x id hit]
      rfl
  rw [← wrapped, Check.defineCallable]
  dsimp only
  rw [StateT.run_bind, key, ok_bind, StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [hit]
  dsimp only at args
  unfold argumentsOK at args
  split at args
  · rename_i ps
    cases k : f.kind <;> cases self : f.selfParam <;>
      simp only [Methods.callable,Methods.parameterTypes,k,self,ps,StateT.run_bind,
        pure_bind,owner,ok_bind,checkBody,context] <;> rfl
  · rename_i n pt loc ps
    obtain ⟨self,ne⟩ := Bool.and_eq_true_iff.mp args
    rw [ps,List.mapM_cons] at params
    cases p : Methods.param ns (.mk n pt loc) <;> simp [p] at params
    cases k : f.kind <;>
      simp only [Methods.callable,Methods.parameterTypes,k,self,ps,StateT.run_bind,
        pure_bind,owner,ok_bind,checkBody,context,List.mapM_cons,p] <;>
      simp [List.head!, List.lookup, beq_eq_false_iff_ne.mpr (bne_iff_ne.mp ne)] <;> rfl
  · contradiction

theorem single_loop {s id st} (scope : RecordScope s id st)
    (size : st.units.size = 1) (simple : ∀ i ∈ st.units[0]!.file.items, SimpleItem s i) :
    Check.defineCallables.run st = (bodyLoop (st.units[0]!.file.items.flatMap headers) []).run st := by
  have items := run_root _ _ st st scope.plain.cur scope.plain.cur (fn_items scope simple)
  unfold Check.defineCallables
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [size, show List.range 1 = [0] by rfl, List.forIn_cons, StateT.run_bind, StateT.run_bind,
    StateT.run_bind, items, ok_bind]
  unfold bodyLoop
  simp only [StateT.run_bind, StateT.run_pure, pure_bind, List.forIn_nil, bind_assoc]
  rfl

private theorem collect_root (st : St) (cur : st.cur = 0) (act : Check.M Unit) :
    (Check.collect (inUnit 0 act)).run st =
      match act.run st with
      | .ok (_, t) => .ok (none, {t with cur := 0})
      | .error d => .ok (some (if d.file.isNone then {d with file := some st.units[0]!.path}
                               else d), st) := by
  have update : {st with cur := 0} = st := by rw [← cur]
  simp only [Check.collect, inUnit, catch_run, StateT.run_bind, StateT.run_get,
    StateT.run_modify, StateT.run_pure, pure_bind, update, cur]
  cases act.run st with
  | ok r => cases r; rfl
  | error d => rfl


theorem body_cons {s id st ns} (scope : RecordScope s id st) {h : Header}
    (ok : Methods.valid s ns h = true) (args : argumentsOK h.2 = true)
    (hit : st.callables.get? (headerKey h) = some (Methods.callable ns id h.2))
    {inner : St} (done : (checkBody id h.2).run (enterBody ns id h st) = .ok ((),inner))
    (hs : List Header) :
    (bodyLoop (h :: hs) []).run st =
      (bodyLoop hs []).run {leaveBody st inner with cur := 0} := by
  unfold bodyLoop
  simp only [List.map_cons, checkedHeader]
  rw [List.forIn_cons, StateT.run_bind, StateT.run_bind]
  rw [StateT.run_bind, collect_root st scope.plain.cur, callable_body scope ok args hit, done]
  rfl

run_cmd Induction.audit ``body_cons

end F0029.Family.Decl
