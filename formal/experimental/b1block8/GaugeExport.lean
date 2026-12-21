import ExportWalk

namespace B1.V1.Receiver.Gauge
open Surface F0029 Strict Tests Batch

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 80

def graph := receiverGraph% "gauge"
def cmd := invocation "gauge"
def d := (inputs graph cmd.model).get (by decide +kernel)
def q := (classify graph cmd).get (by decide +kernel)

theorem input : Inputs graph cmd d q := by
  obtain ⟨⟨h,formed⟩,bound⟩ := classify_iff.mp (show classify graph cmd = some q by rfl')
  cases Option.some.inj (formed.original.symm.trans (show header graph cmd = some d.h by rfl'))
  refine ⟨formed,bound,⟨_,by rfl'⟩,by rfl',?_,⟨rfl,rfl,rfl⟩,rfl,by decide +kernel⟩
  refine ⟨by decide +kernel,by decide +kernel,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro c mem
  rcases List.mem_cons.mp mem with rfl | last
  · exact ⟨rfl,.int⟩
  cases List.mem_singleton.mp last
  exact ⟨rfl,.flag⟩

def request := (predicates d).head (by decide +kernel)

private def asCall : Expr → Option Leaf.Site
  | .mk (.call (.mk (.path ⟨[id],p⟩) h) args) sp => some ⟨id,p,h,sp,args⟩
  | _ => none

def u := (asCall request.2.e).get (by decide +kernel)
def site : Batch.Site := ⟨u.expr,.flag,127,241,1⟩

theorem original :
    predicates d = [(request.1,site)] ∧
    cross graph cmd q.reading.layout = true ∧ Agreement graph cmd.model q.reading.layout ∧
    accepts graph cmd q.reading.layout = false := by
  obtain ⟨cr,ag,_⟩ := walk input
  exact ⟨by rfl',cr,ag,by rfl'⟩

-- Keep the call result stronger than just reading the predicate. In
-- particular the successful lookup, scoped body and applyFn share a
-- function, and all related states use the same term.
theorem call :
    ∃ xs last, Pass.Source graph cmd d.h q xs ∧
      Pass.Finished d.l xs (globals d.h.items) last ∧
      ∀ methods, let l := actionLayout last methods
        ∃ a prior t, a ∈ xs ∧ Linked a u d.ctx (globalsEnv d.h d.cs) (prices d.h) prior l ∧
          Invocation (.method d.cs) [] d.ctx prior l a u 255 (some .bool) .flag (site.cost d) t ∧
          (∀ Φ, ∃ ev : Machine.ValueIn Φ (Machine.Context.receiver (packed d.cs)) t .bool,
            Machine.inferIn Φ (Machine.Context.receiver (packed d.cs)) t = some ⟨_,ev⟩) ∧
          ∀ σ : State d.cs, Matches σ → ∀ ys depth δ,
            Related .flag (SourceSem.eval 511 d.ctx (initial d.ctx σ) u.expr)
              (t.evalIn depth δ (stage (ambient σ) ys)) := by
  obtain ⟨_,_,checks,xs,last,src,done,projected⟩ := walk input
  obtain ⟨totalFee,_,_,_,ps,_⟩ := checks
  rw [original.1] at ps
  have checked := List.all_eq_true.mp ps (request.1,site) (List.mem_singleton_self _)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨rd,ev⟩ := root_room (fields := d.cs.length) (ranges := q.cost.ranges)
    (totalFee ▸ input.bound) checked.1.2
  obtain ⟨lex,fee,_,hd,run⟩ := checked.2
  unfold SourceSem.budget at ev
  obtain ⟨_,load⟩ := input.ready
  have all := Free.entries src input.bound load d.l
  refine ⟨xs,last,src,done,?_⟩
  intro methods
  obtain ⟨fields,clean,_⟩ := projected methods
  obtain ⟨_,valid⟩ := fields.inhabited
  have lib := Prefix.full src input.bound load done.built
    (l := actionLayout last methods) rfl all d.cs []
  obtain ⟨a,prior,t,mem,link,r⟩ := Free.invoke (u := u) (n := 126) (m := 240)
    (v := ⟨.flag,site.refs d []⟩) (flat := true) (d := 255) (w := some .bool)
    (fee := site.cost d) lib (by rfl) lex fee
    (fields.start clean.tags clean.constants valid).runtime (by omega) (by decide)
  refine ⟨a,prior,t,mem,link,r,?_,?_⟩
  · intro Φ
    obtain ⟨_,shape,ok⟩ := r.infer (Scope.initial _) Φ
    cases Option.some.inj shape
    exact ok
  · intro σ good ys depth δ
    exact (r.uniform (fields.start clean.tags clean.constants good).runtime).run ys 511
      (by omega) depth δ

end B1.V1.Receiver.Gauge
