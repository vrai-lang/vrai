import FamilyLocals

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

def Log.pattern (l : Log) (sp : Span) (t : Ty) :=
  {l with patterns := l.patterns.insert (slot sp) t}

theorem domain {s ns te id name labels} (a : Scope ns s) (d : Nat)
    (ty : scalar ns te = some (.def_ id))
    (atoms : s.types[id]? = some ⟨name,.atoms labels⟩) :
    (domainWantAt (d+4) (.type te) none).run s = .ok (.def_ id,s) := by
  have finiteRun : (Check.finite (.def_ id)).run s = .ok (true,s) := by
    obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp atoms
    unfold Check.finite
    rw [show checkDepth = 99999 + 1 by rfl, Check.finite.go]
    simp [StateT.run_bind,defOf,getElem!_pos s.types id lt,eq]
    rfl
  rw [domainWantAt]
  dsimp only
  rw [StateT.run_bind,scalar_run a d ty,ok_bind]
  simp [isBv,StateT.run_bind,finiteRun,ok_bind]
  rfl

def varBinder (x : Ident) (p sp : Span) (te : TypeExpr) (z : Span) :=
  Binder.mk (.mk (.path ⟨[x],p⟩) sp) (.type te) z

theorem bind_one {s ns te id name labels} (a : Scope ns s) (r : Root s) (d : Nat)
    (ty : scalar ns te = some (.def_ id))
    (atoms : s.types[id]? = some ⟨name,.atoms labels⟩)
    (x : Ident) (p sp z : Span) (l : Log) (env : Env) :
    (bindersAt (d+5) [varBinder x p sp te z] false).run (atEnv s ([] :: env) l) =
      .ok (([.def_ id],[]),atEnv s ([(x.text,.def_ id,.none)] :: env) (l.pattern sp (.def_ id))) := by
  have scope : Scope ns (atEnv s ([] :: env) l) :=
    ⟨⟨a.cur,a.root,a.subs,a.structs,a.types⟩,a.names⟩
  have first := domain scope d ty (name := name) (labels := labels) atoms
  rw [bindersAt]
  dsimp only [varBinder]
  rw [List.forIn_cons,StateT.run_bind,StateT.run_bind,StateT.run_bind,first,ok_bind]
  simp [notePat,StateT.run_bind,atEnv,putLog,r.record,r.mono,r.synthetic,r.cur]
  rfl

run_cmd Induction.audit ``bind_one

end F0029.Family.Decl
