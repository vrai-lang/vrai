import ScalarAdmission
import SemEval
import ModelSource

namespace B1.V1
open Surface Lex F0029

inductive Same : Lex.Kind → SourceSem.Val → TypedTLA.Val → Prop where
  | int (i : Int) : Same .int (.int i) (.int i)
  | flag (b : Bool) : Same .flag (.bool b) (.bool b)

def temp (x : String) := "#actual." ++ x

theorem fresh {x : String} (a : allowed x = true) (y : String) : x ≠ temp y := by
  intro eq
  subst x
  have legal := (Bool.and_eq_true_iff.mp a).1
  simp only [B0.identifier,temp,String.toList_append] at legal
  have := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp legal).1).1
  change false = true at this
  contradiction

theorem temp_inj {x y} : temp x = temp y ↔ x = y := by simp [temp]

/-- Pointwise on visible binders, including the latest shadow. Extra
    machine bindings may exist but cannot supply a missing lexical use. -/
def Aligned (bs : Names) (s : SourceSem.Env) (ρ : TypedTLA.ValEnv) : Prop :=
  ∀ ⦃x b⦄, lookup bs x = some b → allowed x = true ∧
    ∃ u v, Same b.kind u v ∧ SourceSem.Ident.lookup x s.locals = some u ∧ ρ x = some v

variable {bs bs' : Names} {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}

theorem Aligned.empty : Aligned [] s ρ := by simp [Aligned,lookup]

theorem Aligned.cons {b : Lex.Binder} {u v} (h : Aligned bs s ρ)
    (a : allowed b.name = true) (same : Same b.kind u v) (t) :
    Aligned (b :: bs) (s.bind b.name u t) (ρ.extend b.name v) := by
  intro x d pick
  by_cases hit : b.name = x
  · subst x
    have eq : b = d := by simpa [lookup] using pick
    subst d
    exact ⟨a,u,v,same,by simp [SourceSem.Env.bind,SourceSem.Ident.lookup],
      by simp [TypedTLA.ValEnv.extend]⟩
  · obtain ⟨ok,u',v',kind,val,key⟩ := h (x := x) (b := d) (by simpa [lookup,hit] using pick)
    exact ⟨ok,u',v',kind,by simp [SourceSem.Env.bind,SourceSem.Ident.lookup,Ne.symm hit,val],
      by simp [TypedTLA.ValEnv.extend,Ne.symm hit,key]⟩

theorem Aligned.extend {b : Lex.Binder} {u v} (h : Aligned bs s ρ)
    (step : Lex.extend bs b = some bs') (same : Same b.kind u v) (t) :
    Aligned bs' (s.bind b.name u t) (ρ.extend b.name v) := by
  unfold Lex.extend at step
  split at step
  · next ok =>
    cases step
    exact h.cons (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 same t
  · contradiction

def stage (ρ : TypedTLA.ValEnv) (xs : List (String × TypedTLA.Val)) : TypedTLA.ValEnv :=
  xs.foldl (fun r p => r.extend (temp p.1) p.2) ρ

theorem untouched {x} (a : allowed x = true) (xs) : stage ρ xs x = ρ x := by
  induction xs generalizing ρ with
  | nil => rfl
  | cons p ps ih =>
    change stage (ρ.extend (temp p.1) p.2) ps x = _
    rw [ih]
    simp [TypedTLA.ValEnv.extend,fresh a]

theorem Aligned.staged (h : Aligned bs s ρ) (xs) : Aligned bs s (stage ρ xs) := by
  intro x b hit
  obtain ⟨a,u,v,k,left,right⟩ := h hit
  exact ⟨a,u,v,k,left,(untouched a xs).trans right⟩

theorem machine_name {x v} (atKey : ρ x = some v) (n δ) :
    (Machine.Term.name x).evalIn n δ ρ = .ok v := by
  simp [Machine.Term.name,Machine.Term.evalIn,Machine.Site.eval,Raw.path,Raw.observeRaw,atKey]

theorem Aligned.path {x : Ident} {b} (h : Aligned bs s ρ)
    (pick : lookup bs x.text = some b) (p sp n ctx δ) :
    ∃ u v, Same b.kind u v ∧
      SourceSem.eval (n+1) ctx s (Raw.path x p sp) = .ok u ∧
      (Machine.Term.name x.text).evalIn n δ ρ = .ok v := by
  obtain ⟨_,u,v,k,left,right⟩ := h pick
  refine ⟨u,v,k,?_,machine_name right n δ⟩
  rw [Raw.path,SourceSem.eval]
  simp only [SourceSem.support,SourceSem.resolveName,left]

end B1.V1
