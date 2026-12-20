import InstanceValues

/- A one-declaration schedule runs both production loops, including the
diagnostic collectors. The initial table and the value-unit lookup are
the same ones used for the standalone expression checks. -/
namespace F0029.Instance.Literal
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (run_root)
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option Elab.async false

private theorem bang {α : Type} [Inhabited α] {m : Std.HashMap String α} {k v}
    (h : m.get? k = some v) : m.get! k = v := by
  rw [Std.HashMap.get?_eq_getElem?] at h
  obtain ⟨mem,eq⟩ := Std.HashMap.getElem?_eq_some_iff.mp h
  rw [Std.HashMap.get!_eq_getElem!,getElem!_pos _ _ mem,eq]

private theorem clean {s t : St} (act : Check.M Unit) (ok : act.run s = .ok ((),t)) :
    (Check.collect act).run s = .ok (none,t) := by
  unfold Check.collect
  change tryCatch ((act >>= fun _ => pure (none : Option Diag)).run s)
    (fun d => (pure (some d) : Check.M _).run s) = _
  rw [StateT.run_bind,ok]
  rfl

private theorem pass {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

private theorem discardValue {α : Type} {s t : St} {u : Nat} {x : α}
    {f : Check.M α} (ok : (inUnit u f).run s = .ok (x,t)) :
    (inUnit u (f >>= fun _ => pure ())).run s = .ok ((),t) := by
  have catches {β : Type} (a : Check.M β) (h : Diag → Check.M β) (st : St) :
      (tryCatch a h).run st = tryCatch (a.run st) (fun d => (h d).run st) := rfl
  simp only [inUnit,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,catches] at ok ⊢
  cases eq : f.run {s with cur := u} with
  | error d => rw [eq] at ok; contradiction
  | ok r =>
    obtain ⟨y,v⟩ := r
    rw [eq] at ok
    cases ok
    rfl

theorem singleton {g name} {w : Witness g name} {s v} (a : Agrees w s v)
    (root : s.cur = 0) (keys : s.constOrder = [v.key]) :
    defineConsts.run s = .ok ([],recorded (typed s v.key) v.pos) := by
  have first : (Check.collect (do
      let _ ← inUnit v.decl.unit (constTy v.key v.decl.item.name.span)
      pure ())).run s = .ok (none,typed s v.key) := by
    apply clean
    rw [StateT.run_bind,a.units.1,run_root _ _ _ _ root (show (typed s v.key).cur = 0 from root) a.type]
    rfl
  have second : (Check.collect (inUnit v.decl.valueUnit do
      let _ ← withBody (freshBody (.const v.decl.fromModel))
        (expr (.mk (.int v.n) v.pos) (some .int))
      pure ())).run (typed s v.key) = .ok (none,recorded (typed s v.key) v.pos) := by
    apply clean
    exact discardValue a.body
  have hit := bang a.lookup
  have info : (typed s v.key).constTys.get! v.key = .int := by
    apply bang
    simp only [typed,Std.HashMap.get?_insert,beq_self_eq_true,↓reduceIte]
  unfold defineConsts
  simp only [StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind,keys,List.forIn_cons,List.forIn_nil,
    hit,first,pass,List.nil_append,show (typed s v.key).consts = s.consts from rfl,info,a.input,second]
  rfl

run_cmd Induction.audit ``singleton
end F0029.Instance.Literal
