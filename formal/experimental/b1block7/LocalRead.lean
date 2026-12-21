import LocalStep

namespace B1.V1.Receiver

theorem step_eq {bs ys : Lex.Names} {b} (step : Lex.extend bs b = some ys) :
    ys = b :: bs ∧ Lex.allowed b.name = true := by
  unfold Lex.extend at step
  split at step
  · next ok =>
    exact ⟨(Option.some.inj step).symm,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1⟩
  · contradiction

end B1.V1.Receiver

namespace B1.V1.Receiver.Locals
open Surface F0029

-- Inversion of the existing lexical loop. Keep the exact ordered uses
-- and declaration spans, including reads before a shadowing step.
inductive Reading (n : Nat) : Lex.Env → List Stmt → Expr → Lex.Value → Prop
  | tail : Lex.resolve n env false b = some v → Reading n env [] b v
  | cons {x : Ident} :
      Lex.resolve n env false a = some u →
      Lex.extend env.vars ⟨x.text,x.span,u.kind⟩ = some (⟨x.text,x.span,u.kind⟩ :: env.vars) →
      Reading n {env with vars := ⟨x.text,x.span,u.kind⟩ :: env.vars} ss b v →
      Reading n env (localLet x i j k a :: ss) b ⟨v.kind,u.uses ++ v.uses⟩

variable {ss : List Stmt} {n : Nat} {env : Lex.Env} {b : Expr} {v : Lex.Value}

private abbrev Scan := Option Lex.Value × Lex.Env × List Lex.Use

private theorem collect {acc : List Lex.Use} {last : Scan}
    {step : Stmt → Scan → Option (ForInStep Scan)}
    (run : forIn ss (none,env,acc) step = some last)
    (one : ∀ st e us r, step st (none,e,us) = some r →
      ∃ x i j k a u, st = localLet x i j k a ∧ Lex.resolve n e false a = some u ∧
        Lex.extend e.vars ⟨x.text,x.span,u.kind⟩ = some (⟨x.text,x.span,u.kind⟩ :: e.vars) ∧
        r = .yield (none,{e with vars := ⟨x.text,x.span,u.kind⟩ :: e.vars},us ++ u.uses)) :
    ∃ final more, last = (none,final,acc ++ more) ∧
      ∀ b v, Lex.resolve n final false b = some v →
        Reading n env ss b ⟨v.kind,more ++ v.uses⟩ := by
  induction ss generalizing env acc with
  | nil =>
    cases run
    exact ⟨env,[],by simp,fun _ _ tail => .tail tail⟩
  | cons st ss ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,hit,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨x,i,j,k,a,u,rfl,first,step,rfl⟩ := one _ _ _ _ hit
    obtain ⟨final,more,done,later⟩ := ih rest
    refine ⟨final,u.uses ++ more,by rw [done,List.append_assoc],?_⟩
    intro b v tail
    rw [List.append_assoc]
    exact .cons first step (later _ _ tail)

theorem reading {p} (lex : Lex.block (Lex.resolve n) env false (.mk ss b p) = some v) :
    Reading n env ss b v := by
  unfold Lex.block at lex
  dsimp only at lex
  obtain ⟨last,run,done⟩ := Option.bind_eq_some_iff.mp lex
  obtain ⟨final,more,rfl,later⟩ := collect (n := n) run (by
    intro st e us r hit
    dsimp only at hit
    split at hit <;> first | contradiction | skip
    next x p q rhs sp =>
      simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨u,first,bs,ext,rfl⟩ := hit
      cases (step_eq ext).1
      exact ⟨x,p,q,sp,rhs,u,rfl,first,ext,rfl⟩)
  dsimp only at done
  obtain ⟨u,read,eq⟩ := Option.bind_eq_some_iff.mp done
  cases eq
  exact later _ _ read

end B1.V1.Receiver.Locals
