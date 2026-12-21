import B1PreInit

namespace B1.V1.PreLoad
open Surface F0029 Receiver SetupProof Assembly

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {f : FnItem} {env : Lex.Env}

def empty : SourceSem.Env := ⟨[],none,[]⟩
def vacant : TypedTLA.ValEnv := fun _ => none

-- The source wrapper consumes one unit, and run on the literal consumes
-- another, before eval sees the struct. Its children have 509 units.
private theorem atBudget {r : Literal} {sp} (tail : fr.init.body = .mk [] r.expr sp) :
    SourceSem.runBody (ctx fr) none fr.init =
      SourceSem.Run.ofRes (SourceSem.eval 510 (ctx fr) empty r.expr) := by
  rw [SourceSem.runBody,tail]
  rfl

private theorem literal {e t z}
    (basic : ((e matches .mk (.bool _) _) || (Lex.number e).isSome) = true)
    (size : measure t 240 false true e = some z) :
    ∃ v, SourceSem.eval 509 (ctx fr) empty e = .ok v := by
  rcases Bool.or_eq_true_iff.mp basic with flag | num
  · split at flag <;> first | exact ⟨_,rfl⟩ | contradiction
  · unfold Lex.number at num
    split at num
    · next x sp =>
      split at num <;> try contradiction
      next fit =>
        have bounds := of_decide_eq_true fit
        have valid : SourceSem.inRange x = true := by
          simp [SourceSem.inRange,SourceSem.minI64,SourceSem.maxI64,bounds]
        refine ⟨.int x,?_⟩
        rw [SourceSem.eval]
        simp only [SourceSem.support,valid,ite_true]
    · contradiction
    · contradiction

-- Load has not been called. In particular no stored value was assumed
-- to lie in its declared interval.
theorem literals {r t z} (ok : Assembly.Syntax 127 env true t 240 true z r) :
    ∀ w ∈ r.fs, ∃ v, rhs 509 (ctx fr) empty w = .ok v := by
  intro w m
  obtain ⟨b,_,child⟩ := ok.children w m
  rcases w with ⟨x,_|e⟩
  · simp at child
  · obtain ⟨_,_,_,_,size,_,_,basic⟩ := child
    exact literal (basic rfl) size

private theorem row {cs owner x y} (out : Outcome cs owner x y) (ok : ∃ v, x = .ok v) :
    ∃ σ : State cs, Receiver.Matches σ ∧ x = .ok (Receiver.record owner σ) ∧
      y = ([value σ],false) := by
  cases out with
  | ok σ same => exact ⟨σ,same,rfl,rfl⟩
  | fault => simp at ok

def start {h : Header} (fr : SourceSem.Frame) (σ : State (columns h.state)) :=
  Receiver.record fr.state.name.text σ

theorem initial {r t z} (s : Formed g c h q) (room : Within q.cost)
    (state : fr.state = h.state) (i : Initial h fr r env t z) :
    ∃ σ : State (columns h.state), Receiver.Matches σ ∧
      SourceSem.runBody (ctx fr) none fr.init = .done [start (h := h) fr σ] false ∧
      ∃ ts, Plan (columns h.state) (ctx fr) (base h.state) env z r empty vacant ts ∧
        (Machine.Step.give (bundle ts)).run 0 vacant = ([value σ],false) := by
  have a : Input (columns h.state) (ctx fr) (base h.state) env true empty vacant :=
    ⟨layout s room state i.fixed,i.fixed.off,by rw [i.fixed.empty]; exact Typed.empty rfl rfl,
      fun _ => ⟨i.fixed.empty,rfl⟩,by simp⟩
  obtain ⟨v,hit⟩ := i.writes
  have ok := derive hit i.size
  obtain ⟨ts,p,run⟩ := agreement a hit i.size i.height (by simp [Children])
  have each := literals (fr := fr) ok
  have good : ∃ v, SourceSem.eval 510 (ctx fr) empty r.expr = .ok v := by
    rw [source a ok (fuel := 509) (by decide)]
    rcases sweep (fun w m => Or.inr (each w m)) with ⟨_,w,m,bad⟩ | ⟨ws,writes,found⟩
    · obtain ⟨_,hv⟩ := each w m
      rw [bad] at hv
      contradiction
    · obtain ⟨σ,_,assembled,_⟩ := gathered a.schema p i.budget found 0 (fun _ => none)
      rw [writes]
      exact ⟨_,assembled⟩
  obtain ⟨σ,same,eval,ret⟩ := row (run 510 i.budget 0) good
  obtain ⟨sp,tail⟩ := i.tail
  refine ⟨σ,same,?_,ts,p,ret⟩
  rw [atBudget tail,eval]
  rfl

theorem beforeLoad {u} (s : Formed g c h q) (room : Within q.cost)
    (sel : Selection g c h fr u) :
    SourceSem.evalConsts fr [] (SourceSem.constOrder fr.consts) = .inr (ctx fr) ∧
    ∃ σ : State (columns h.state), Receiver.Matches σ ∧
      SourceSem.runBody (ctx fr) none fr.init = .done [start (h := h) fr σ] false := by
  obtain ⟨_,_,_,_,i⟩ := initialRead s room sel
  obtain ⟨σ,same,run,_⟩ := initial s room sel.state i
  exact ⟨by rw [sel.constants]; rfl,σ,same,run⟩

#print axioms schema
#print axioms methodRead
#print axioms initialRead
#print axioms literals
#print axioms initial
#print axioms beforeLoad
end B1.V1.PreLoad
