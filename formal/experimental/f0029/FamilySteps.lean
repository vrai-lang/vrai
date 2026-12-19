import FamilyNotes

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)

def Free (l : Log) (xs : List Site) := ∀ x ∈ xs, l.types.get? x = none

structure Delta (l u : Log) (xs : List Site) (caller : String) (cs : List String) : Prop where
  types : ∀ x ∉ xs, u.types.get? x = l.types.get? x
  graph : ∀ x, u.refs.getD x [] = l.refs.getD x [] ++ (if caller = x then cs else [])

structure Derivation (s : St) (caller : String) (env : Env) (cmd : Check.M Unit) where
  sites : List Site
  calls : List String
  summary : Summary := none
  run : ∀ l, sites.Nodup → Free l sites → ∃ u,
    cmd.run (atEnv s env l) = .ok ((),atEnv s env u) ∧
      WithNotes summary l u (Delta l u sites caller calls)

abbrev Step (s : St) (caller : String) (env : Env) (id d : Nat) (e : Expr) :=
  Derivation s caller env (stepAt d e (.def_ id))

theorem receive {s id owner caller} (a : Active s owner caller id)
    (env : Env) (l : Log) (p : Span) (d : Nat)
    (fresh : l.types.get? (slot p) = none) :
    Save s env l (saves s l p (.def_ id)) (d+3) (.mk .selfValue p) none (.def_ id) := by
  rw [← a.selfTy]
  exact self_read a.toRoot p d a.hasSelf fresh (.inl rfl)

theorem Log.ensures {l : Log} {id} :
    (l.ensure id).types = l.types ∧ (l.ensure id).refs = l.refs := by
  unfold Log.ensure
  split <;> exact ⟨rfl,rfl⟩

theorem Log.sent_lookup (l : Log) (caller owner : String) (m : Ident) (x : String) :
    (l.sent caller owner m).refs.getD x [] =
      l.refs.getD x [] ++ (if caller = x then [methodName owner m] else []) :=
  edge_lookup (uses l m.span (.fn (methodName owner m))) _ _ true x

def call0 {s id owner caller} {env : Env} (a : Active s owner caller id)
    {p m sp d}
    (hit : s.callables.get? (methodName owner m) = some (.action [.def_ id] (.def_ id))) :
    Step s caller env id (d+5) (send p m [] sp) where
  sites := [slot p]
  calls := [methodName owner m]
  summary := some fun a => (a.save p (.def_ id)).use m.span (.fn (methodName owner m))
  run := by
    intro l _ free
    let r := saves s l p (.def_ id)
    refine ⟨(r.ensure id).sent caller owner m, invoke a p m sp (d+2)
      (receive a env l p d (free _ (.head _))) hit (vs := []) ?_,?_,?_,?_⟩
    · rw [callArgsAt]; rfl
    · simp only [r,notes_sent,notes_ensure,notes_save]
    · intro x hx
      change (r.ensure id).types.get? x = _
      rw [Log.ensures.1]
      simp [r,saves,Std.HashMap.getElem?_insert, Ne.symm (show x ≠ slot p by simpa using hx)]
    · intro x
      rw [Log.sent_lookup,Log.ensures.2]; rfl

def call1 {s id owner caller} {env : Env} (a : Active s owner caller id)
    {p m sp d t} {x : Ident} {q r}
    (bound : env.findSome? (fun scope => scope.lookup x.text) = some (t,Check.Opaque.none))
    (hit : s.callables.get? (methodName owner m) = some (.action [.def_ id,t] (.def_ id))) :
    Step s caller env id (d+7) (send p m [.mk none (localExpr x q r)] sp) where
  sites := [slot p,slot r]
  calls := [methodName owner m]
  summary := some fun a =>
    (((a.save p (.def_ id)).use q (.local_ x.text)).save r t).use m.span (.fn (methodName owner m))
  run := by
    intro l nd free
    let first := saves s l p (.def_ id)
    let mid := first.ensure id
    let last := saves s (uses mid q (.local_ x.text)) r t
    simp only [List.nodup_cons,List.mem_singleton] at nd
    have fresh : mid.types.get? (slot r) = none := by
      unfold mid
      rw [Log.ensures.1]
      have h := free (slot r) (by simp)
      simpa [first,saves,Std.HashMap.getElem?_insert,nd.1] using h
    refine ⟨last.sent caller owner m,invoke a p m sp (d+4)
      (receive a env l p (d+2) (free _ (.head _))) hit (vs := [{ty := t}]) ?_,?_,?_,?_⟩
    · have arg := local_read (env := env) a.toRoot x q r d bound fresh (.inr rfl)
      unfold Save at arg
      rw [callArgsAt]
      dsimp only
      erw [StateT.run_bind]
      have pos : (positional [.mk none (localExpr x q r)]).run (atEnv s env mid) =
          .ok ((),atEnv s env mid) := rfl
      rw [pos]
      simp [List.mapM_cons]
      rw [show ∀ {α β : Type} (z : α) (k : α → Except Check.Diag β), (Except.ok z >>= k) = k z from fun _ _ => rfl]
      dsimp only
      rw [arg]
      rfl
    · simp only [last,mid,first,notes_sent,notes_save,notes_use,notes_ensure]
    · intro y hy
      simp only [List.mem_cons,not_or,List.not_mem_nil] at hy
      change (mid.types.insert (slot r) t).get? y = _
      unfold mid
      rw [Log.ensures.1]
      simp [first,saves,Std.HashMap.getElem?_insert,Ne.symm hy.1,Ne.symm hy.2.1]
    · intro y
      rw [Log.sent_lookup]
      change mid.refs.getD y [] ++ _ = _
      unfold mid
      rw [Log.ensures.2]
      rfl

end F0029.Family.Decl
