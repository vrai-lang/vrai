import ActionDispatch

namespace B1.V1.Actions
open Surface F0029 Receiver Strict



-- Invert the actual action loop. Declaration and use spans stay in the original
-- syntax and in each successful child reading.
inductive Reading (n : Nat) : Lex.Env → List Stmt → Expr → Prop
  | tail {v : Lex.Value} : Lex.resolve n env true e = some v → Reading n env [] e
  | bind {x : Ident} {u : Lex.Value} :
      Lex.resolve n env false a = some u →
      Lex.extend env.vars ⟨x.text,x.span,u.kind⟩ = some (⟨x.text,x.span,u.kind⟩ :: env.vars) →
      Reading n {env with vars := ⟨x.text,x.span,u.kind⟩ :: env.vars} ss b →
      Reading n env (localLet x i j k a :: ss) b
  | guard {u : Lex.Value} : Lex.resolve n env false a = some u → u.kind = .flag →
      Reading n env ss b → Reading n env (.require a sp :: ss) b

private abbrev Scan := Option Lex.Value × Lex.Env × List Lex.Use

variable {n : Nat} {env : Lex.Env} {v : Lex.Value} {ss : List Stmt} {b : Expr}

private theorem collect {acc : List Lex.Use} {last : Scan}
    {step : Stmt → Scan → Option (ForInStep Scan)}
    (run : forIn ss (none,env,acc) step = some last)
    (one : ∀ st e us r, step st (none,e,us) = some r →
      ∃ e' more, r = .yield (none,e',more) ∧
        ∀ xs t, Reading n e' xs t → Reading n e (st :: xs) t) :
    ∃ final more, last = (none,final,more) ∧
      ∀ t v, Lex.resolve n final true t = some v → Reading n env ss t := by
  induction ss generalizing env acc with
  | nil =>
    cases run
    exact ⟨_,_,rfl,fun _ _ read => .tail read⟩
  | cons st ss ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,hit,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,_,rfl,first⟩ := one _ _ _ _ hit
    obtain ⟨_,_,eq,later⟩ := ih rest
    exact ⟨_,_,eq,fun _ _ read => first _ _ (later _ _ read)⟩

theorem reading {p} (lex : Lex.block (Lex.resolve n) env true (.mk ss b p) = some v) :
    Reading n env ss b := by
  unfold Lex.block at lex
  dsimp only at lex
  obtain ⟨last,run,done⟩ := Option.bind_eq_some_iff.mp lex
  obtain ⟨final,more,rfl,later⟩ := collect (n := n) run (by
    intro st e us r hit
    dsimp only at hit
    split at hit <;> first | contradiction | skip
    · simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨u,first,bs,ext,rfl⟩ := hit
      cases (step_eq ext).1
      exact ⟨_,_,rfl,fun _ _ rest => .bind first ext rest⟩
    · simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨_,_,u,first,_,flag,rfl⟩ := hit
      exact ⟨_,_,rfl,fun _ _ rest => .guard first (eq_of_beq flag) rest⟩)
  dsimp only at done
  obtain ⟨u,read,_⟩ := Option.bind_eq_some_iff.mp done
  exact later _ _ read

end B1.V1.Actions
