import B1RecordSource

namespace B1.V1.Assembly
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {n m : Nat} {t : Table} {init flat : Bool} {q : Size} {r : Literal}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}
  {ts : Fin cs.length → Machine.Term}

-- This quantifies over *all* written children, including any skipped
-- after an earlier fault. A gap in either order invalidates the proof.
def Total (fuel : Nat) (ctx : SourceSem.Ctx) (s : SourceSem.Env) (fs : List Write) : Prop :=
  ∀ w ∈ fs, rhs fuel ctx s w = .fault ∨ ∃ v, rhs fuel ctx s w = .ok v

variable {fuel : Nat} {fs : List Write} {ws : Writes}

private theorem defined {k x y} (r : Related k x y) :
    x = .fault ∨ ∃ v, x = .ok v := by
  cases r
  · exact .inr ⟨_,rfl⟩
  · exact .inl rfl

theorem Plan.total (p : Plan cs ctx l env q r s ρ ts) (part : Partition cs r)
    (enough : 2*q.expanded ≤ fuel+1) : Total fuel ctx s r.fs := by
  intro w m
  obtain ⟨i,pick⟩ := part.active m
  have run := (p.per i).runs fuel enough 0 (fun _ => none)
  rw [readAt,pick] at run
  exact defined run

def Found (fuel : Nat) (ctx : SourceSem.Ctx) (s : SourceSem.Env) (fs : List Write)
    (ws : Writes) : Prop := ∀ k,
  match find fs k with
  | some w => ∃ v, rhs fuel ctx s w = .ok v ∧ SourceSem.Ident.lookup k ws = some v
  | none => SourceSem.Ident.lookup k ws = none

private theorem extend {w u} (head : rhs fuel ctx s w = .ok u)
    (tail : Found fuel ctx s fs ws) :
    Found fuel ctx s (w::fs) ((key w,u)::ws) := by
  intro k
  by_cases h : k = key w
  · subst k
    simp [find,key,SourceSem.Ident.lookup,head]
  · have ne : w.1.text ≠ k := Ne.symm h
    simp only [find,List.find?_cons,beq_eq_false_iff_ne.mpr ne,SourceSem.Ident.lookup,
      ite_eq_right h]
    exact tail k

private theorem bind_rhs (w : Write) :
    written fuel ctx s w = (do return (key w, ← rhs fuel ctx s w)) := by
  rcases w with ⟨x,_|e⟩ <;> rfl

theorem sweep (all : Total fuel ctx s fs) :
    (SourceSem.mapM' (written fuel ctx s) fs = .fault ∧ ∃ w ∈ fs, rhs fuel ctx s w = .fault) ∨
    (∃ ws, SourceSem.mapM' (written fuel ctx s) fs = .ok ws ∧ Found fuel ctx s fs ws) := by
  induction fs with
  | nil => exact .inr ⟨[],rfl,fun _ => rfl⟩
  | cons w fs ih =>
    rw [SourceSem.mapM',bind_rhs]
    rcases all w (by simp) with bad | ⟨u,good⟩
    · rw [bad]
      exact .inl ⟨rfl,w,by simp,bad⟩
    · rw [good]
      rcases ih (fun y m => all y (List.mem_cons_of_mem _ m)) with
        ⟨bad,y,m,fail⟩ | ⟨tail,hit,found⟩
      · rw [bad]
        exact .inl ⟨rfl,y,List.mem_cons_of_mem _ m,fail⟩
      · rw [hit]
        exact .inr ⟨_,rfl,extend good found⟩

end B1.V1.Assembly
