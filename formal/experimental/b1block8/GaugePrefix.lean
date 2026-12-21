import GaugeControls

namespace B1.V1.Receiver.Gauge
open Surface F0029 Strict Batch

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 80

-- The counterfactual caller can still find in_band. Dropping just
-- the later declarations makes its actuals unreadable.
def limited := {globalsEnv d.h d.cs with helpers := (globalsEnv d.h d.cs).helpers.drop 2}

def truncated := do
  let (l,_) ← (Pass.first d.l (globals d.h.items)).toOption
  let p := {l with functions := l.functions.take 2}
  return (p.functions.map Machine.Function.key,Machine.expression p true [] (some .bool) u.expr)

theorem wrongPrefix :
    limited.helpers.map (·.1.name) = ["in_band","early"] ∧
    Lex.resolve 127 limited false u.expr = none ∧
    truncated = some (["early","in_band"],none) :=
  ⟨by rfl',by rfl',by rfl'⟩

private theorem earlier {xs left right : List Pass.Entry} {a : Pass.Entry}
    (src : Pass.Source graph cmd d.h q xs) (split : xs = left ++ a :: right)
    (key : a.key = "in_band") :
    left.map Pass.Entry.key = ["early"] := by
  have names : xs.map Pass.Entry.key = ["early","in_band","later","copy"] := by
    rw [show xs.map Pass.Entry.key = (xs.map Pass.Entry.fn).map (·.name.text) by
      rw [List.map_map]; rfl,src.original]
    rfl'
  rw [split,List.map_append,List.map_cons,key] at names
  generalize left.map Pass.Entry.key = ks at names ⊢
  cases ks with
  | nil => exact False.elim ((by decide : "in_band" ≠ "early") (List.cons.inj names).1)
  | cons k ks =>
    obtain ⟨rfl,rest⟩ := List.cons.inj names
    cases ks with
    | nil => rfl
    | cons k ks =>
      have mem : "in_band" ∈ ["later","copy"] := by
        rw [← (List.cons.inj rest).2]; simp
      exact False.elim ((by decide : "in_band" ∉ ["later","copy"]) mem)

-- Select via the call, then recover the body from that exact cut. Both
-- successful table lookups must contain the same code, including its body.
theorem declaration :
    ∃ xs last a prior code,
      Pass.Finished d.l xs (globals d.h.items) last ∧
      prior.functions.map Machine.Function.key = ["early"] ∧
      a.fn = band ∧ 2 * a.size.expanded ≤ 511 ∧ Free.Compiled d.ctx prior a code ∧
      Pass.Listed d.ctx xs last a prior (a.code code) ∧
      ∃ t, Invocation (.method d.cs) [] d.ctx prior (actionLayout last []) a u
        255 (some .bool) .flag (site.cost d) t := by
  obtain ⟨xs,last,src,done,all⟩ := call
  obtain ⟨a,prior,t,mem,link,inv,_⟩ := all []
  obtain ⟨_,load⟩ := input.ready
  obtain ⟨left,right,l,code,split,built,c,row⟩ :=
    Free.listed src load done (Free.entries src input.bound load d.l) mem
  have key : a.key = "in_band" := link.name.symm.trans (by rfl')
  have fn := Option.some.inj (link.source.symm.trans
    (show SourceSem.function? d.ctx u.id.text = some band by rfl'))
  have names := built.keys.trans (earlier src split key)
  obtain ⟨f,_,seen,app⟩ := inv.application
  change last.functions.find? (·.key == u.id.text) = some f at seen
  rw [link.name] at seen
  cases Option.some.inj (seen.symm.trans row.found)
  have room := (src.room input.bound mem).2
  unfold SourceSem.budget at room
  exact ⟨xs,last,a,l,code,done,names,fn,by omega,c,row,t,
    ⟨⟨_,c.hit,by rw [← link.name] at seen; exact seen,app⟩,inv.visit,inv.infer,inv.uniform⟩⟩

def actuals : Values :=
  [(⟨"amount",⟨480,486⟩,.int⟩,.int 5),(⟨"unused",⟨493,499⟩,.int⟩,.int 7)]

-- Project the body proof, independently of evaluating the caller. It
-- must still work in an ambient target environment containing self.
theorem isolation :
    ∃ prior f s,
      Machine.scopedValue prior false band = some f ∧
      SourceSem.bindParams d.ctx ⟨[],none,[]⟩ band.params [.int 5,.int 7] = .ok s ∧
      s.self = none ∧ SourceSem.evalBlock 511 d.ctx s band.body = .ok (.bool true) ∧
      ∀ ys depth δ, f.body.evalIn depth δ
        (enter (stage (ambient (state 7 false)) ys) actuals) = .ok (.bool true) := by
  obtain ⟨_,_,a,prior,code,_,_,fn,room,c,_⟩ := declaration
  have args : Parameters band.params [.int 5,.int 7] actuals :=
    .cons rfl rfl (.int 5) (.cons rfl rfl (.int 7) .nil)
  have hit := c.hit
  rw [fn] at hit
  rw [← fn] at args
  let bound := SourceSem.bindParams d.ctx ⟨[],none,[]⟩ band.params [.int 5,.int 7]
  have value : (do
      let e ← bound
      SourceSem.evalBlock 511 d.ctx e band.body) = .ok (.bool true) := by rfl'
  obtain ⟨s,ok,absent,_⟩ := c.run args (ambient (state 7 false))
  rw [fn] at ok
  unfold bound at value
  rw [ok] at value
  change SourceSem.evalBlock 511 d.ctx s band.body = _ at value
  refine ⟨prior,_,s,hit,ok,absent,value,?_⟩
  intro ys depth δ
  obtain ⟨_,ok',_,go⟩ := c.run args (stage (ambient (state 7 false)) ys)
  rw [fn] at ok'
  cases SourceSem.Res.ok.inj (ok.symm.trans ok')
  have seen := go 511 room depth δ
  rw [fn,value] at seen
  change code.evalIn depth δ _ = _
  generalize code.evalIn depth δ _ = v at seen ⊢
  generalize a.kind = k at seen
  cases seen with | ok same => cases same; rfl

end B1.V1.Receiver.Gauge
