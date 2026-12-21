import FreePass
import FieldGraphs

namespace B1.V1.Receiver.Tally
open Surface F0029 Strict Tests

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 80

def graph := receiverGraph% "tally"
def cmd := invocation "tally"
def d := (inputs graph cmd.model).get (by decide +kernel)
def q := (classify graph cmd).get (by decide +kernel)
def adjust := (globals d.h.items).head (by decide +kernel)
def ps : Lex.Names := [⟨"amount",⟨331,337⟩,.int⟩,⟨"trip",⟨344,348⟩,.flag⟩]

theorem original :
    Formed graph cmd d.h q ∧ Within q.cost ∧
    (∃ vs, SourceSem.load graph cmd.model = .ready d.ctx vs) ∧
    cross graph cmd q.reading.layout = true ∧ Agreement graph cmd.model q.reading.layout ∧
    accepts graph cmd q.reading.layout = false ∧ globals d.h.items = [adjust] := by
  have spec := classify_iff.mp (show classify graph cmd = some q by rfl')
  obtain ⟨cr,ag⟩ := crossing spec (by rfl')
  obtain ⟨⟨h,formed⟩,bound⟩ := spec
  cases Option.some.inj (formed.original.symm.trans (show header graph cmd = some d.h by rfl'))
  exact ⟨formed,bound,⟨_,by rfl'⟩,cr,ag,by rfl',by rfl'⟩

-- The graph supplies only the declaration and its signature. The original
-- schedule and the charge for the entire body come from Pass.source.
theorem compiled :
    ∃ code, Machine.scopedValue d.l false adjust =
          some ⟨"adjust",formalHints ps,.int,code⟩ ∧
      (∀ {Γ}, InScope ps Γ → ∀ Φ, ∃ ev : Machine.ValueIn Φ Γ code .int,
        Machine.inferIn Φ Γ code = some ⟨_,ev⟩) ∧
      ∀ {us vs}, Parameters adjust.params us vs → ∀ ρ : TypedTLA.ValEnv,
        ∃ s, SourceSem.bindParams d.ctx ⟨[],none,[]⟩ adjust.params us = .ok s ∧ s.self = none ∧
          ∀ depth δ, Related .int (SourceSem.evalBlock SourceSem.budget d.ctx s adjust.body)
            (code.evalIn depth δ (enter ρ vs)) := by
  obtain ⟨formed,bound,⟨_,ready⟩,_,_,_,only⟩ := original
  obtain ⟨xs,last,src,done,all⟩ := Free.finish formed bound ready (base := d.l) ⟨rfl,rfl,rfl⟩ rfl
  have eq := src.original.trans only
  cases xs with
  | nil => contradiction
  | cons a rest =>
    have fn := (List.cons.inj eq).1
    obtain ⟨code,c⟩ := all [] a rest d.l rfl (.empty ⟨rfl,rfl,rfl⟩ rfl)
    have room := (src.room bound (a := a) (by simp)).2
    have r := src.ordered.mem (a := a) (by simp)
    have ret := r.ret
    have params := r.params
    rw [fn] at ret params
    have kind := Option.some.inj (ret.symm.trans (show Lex.scalar adjust.ret = some .int by rfl'))
    have bs := Option.some.inj (params.symm.trans
      (show adjust.params.mapM Pass.formal = some ps by rfl'))
    have hit := c.hit
    rw [Pass.Entry.code,Pass.Entry.key,Pass.Entry.result,fn,kind,bs] at hit
    refine ⟨code,hit,?_,?_⟩
    · intro Γ scope Φ
      rw [← bs] at scope
      have inf := c.infer scope Φ
      rw [Pass.Entry.result,kind] at inf
      exact inf
    · intro us vs args ρ
      rw [← fn] at args
      obtain ⟨s,ok,absent,run⟩ := c.run args ρ
      rw [← fn,← kind]
      exact ⟨s,ok,absent,run SourceSem.budget (by omega)⟩

end B1.V1.Receiver.Tally
