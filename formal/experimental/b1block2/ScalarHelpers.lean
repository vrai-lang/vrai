import ScalarFormals

namespace B1.V1
open Surface Lex

private theorem shrink : ∀ xs : List String, xs.eraseDups.length ≤ xs.length
  | [] => Nat.le_refl _
  | x::xs => by
    rw [List.eraseDups_cons,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ (Nat.le_trans (shrink _) (List.length_filter_le ..))
termination_by xs => xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem distinct_keys {xs} (h : distinct xs = true) : xs.Nodup := by
  have eq := eq_of_beq (Bool.and_eq_true_iff.mp h).2
  clear h
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.eraseDups_cons,List.length_cons,Nat.succ.injEq] at eq
    have go {ys : List String} (e : ys.eraseDups.length = xs.length)
        (less : ys.Sublist xs) : ys = xs := by
      exact less.eq_of_length (Nat.le_antisymm less.length_le (e ▸ shrink ys))
    have same := go eq (List.filter_sublist ..)
    rw [same] at eq
    refine List.nodup_cons.mpr ⟨?_,ih eq⟩
    intro mem
    have := List.filter_eq_self.mp same x mem
    simp at this

private def param : Param → Option Lex.Binder
  | .mk x t _ => do
    guard (allowed x.text)
    return ⟨x.text,x.span,← scalar t⟩

theorem Parameters.formals {ps us vs} (h : Parameters ps us vs) :
    ps.mapM param = some (vars vs) := by
  induction h with
  | nil => rfl
  | cons ok ty _ _ ih =>
    rw [List.mapM_cons,ih]
    simp [param,guard,ok,ty,vars]

-- Recover the actual resolution of this body in its parameter-only scope
-- and the freshness premise from the existing helper pass.
theorem checked_helper {f : FnItem} {env out us vs}
    (check : helper env f = some out) (args : Parameters f.params us vs) :
    (keys vs).Nodup ∧
    ∃ v, Lex.block (resolve 127) {env with vars := vars vs, receiver := false}
        false f.body = some v ∧ out.2 = v.uses := by
  unfold helper at check
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok,Option.some.injEq] at check
  obtain ⟨_,_,_,_,bs,hbs,_,nd,v,body,_,_,eq⟩ := check
  have hit : f.params.mapM param = some bs := hbs
  cases Option.some.inj (hit.symm.trans args.formals)
  cases eq
  exact ⟨distinct_keys nd,v,body,rfl⟩

theorem helper_lookup {f : FnItem} {env out us vs}
    (check : helper env f = some out) (args : Parameters f.params us vs)
    {x : Ident} {b} (pick : lookup (vars vs) x.text = some b)
    (ctx : SourceSem.Ctx) (p sp n δ) :
    ∃ s u v, SourceSem.bindParams ctx ⟨[],none,[]⟩ f.params us = .ok s ∧ s.self = none ∧
      Same b.kind u v ∧ SourceSem.eval (n+1) ctx s (F0029.Raw.path x p sp) = .ok u ∧
      ∀ ρ, (F0029.Machine.Term.name x.text).evalIn n δ (enter ρ vs) = .ok v := by
  have nd := (checked_helper check args).1
  let empty : TypedTLA.ValEnv := fun _ => none
  obtain ⟨s,hs,self,ok⟩ := args.isolated nd ctx empty
  obtain ⟨u,v,k,src,_⟩ := ok.path (x := x) pick p sp n ctx δ
  refine ⟨s,u,v,hs,self,k,src,?_⟩
  intro ρ
  obtain ⟨_,u',v',k',src',key⟩ := ok pick
  have left : u = u' := by
    rw [F0029.Raw.path,SourceSem.eval] at src
    simp only [SourceSem.support,SourceSem.resolveName,src',SourceSem.Res.ok.injEq] at src
    exact src.symm
  subst u'
  cases k.unique k'
  exact machine_name ((args.noncapture nd ctx ρ empty pick).trans key) n δ

end B1.V1
