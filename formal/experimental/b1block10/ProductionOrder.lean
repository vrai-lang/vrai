import ProductionRequests

namespace B1.V1.Production
open Surface F0029 Receiver SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {u : Frame.Input} {fr : SourceSem.Frame} {σ : State (columns h.state)}
  {p : Machine.Program} {last : Machine.Layout} {ts : List Machine.Term}

structure Order (h : Header) (q : Candidate) (u : Frame.Input) (fr : SourceSem.Frame)
    (p : Machine.Program) (ts : List Machine.Term) : Prop where
  origins : p.requests u.invs = some ts
  closed : p.assumptions u.assumptions.refs = some []
  length : ts.length = fr.requests.length
  offset : p.generated.toList.length = q.reading.layout.delta
  position : ∀ {i : Nat} {o f}, fr.requests[i]? = some (o,f) →
    h.inv.invariants[i]? = some o ∧ o.index = i ∧
    q.reading.layout.binding.reads (.predicateFalse (q.reading.layout.delta + i)) =
      some (.invariant (_root_.Scope.OccId.of o)) ∧
    ∃ r t, u.invs[i]? = some r ∧ LoadProof.Resolved h o r f ∧ p.lookup r = some t ∧
      ts[i]? = some t ∧ (p.generated.toList ++ ts)[q.reading.layout.delta + i]? = some t ∧
      Methods.Meaning (columns h.state) (PreLoad.ctx fr) f t

theorem ordered (s : Formed g c h q) (d : LoadProof.Loaded g c h q u fr σ)
    (prep : Prepared h (PreLoad.ctx fr) u)
    (done : Methods.Resolved h (PreLoad.ctx fr) u last p) :
    ∃ ts, Order h q u fr p ts := by
  obtain ⟨ts,read,len⟩ := origins s d done
  have aligned := SetupProof.link s prep d.matchesFrame d.same
  have off : p.generated.toList.length = q.reading.layout.delta := by
    have eq : p.generated = generated h.state := congrArg Machine.Program.generated done.exactPlan
    rw [eq]
    rcases aligned.inventory.offset with ⟨_,no,zero⟩ | ⟨_,⟨t,yes⟩,one,_⟩
    · rw [no,zero]; rfl
    · rw [yes,one]; rfl
  refine ⟨ts,read,by rw [(inputs s d).1]; rfl,len,off,?_⟩
  intro i o f hit
  obtain ⟨occ,r,t,atR,res,get,meaning⟩ := requested s d done hit
  have pos := (Machine.Program.position read i).1
  rw [atR,Option.bind_some,get] at pos
  obtain ⟨index,slot⟩ := aligned.named hit
  refine ⟨occ,index,slot,r,t,atR,res,get,pos,?_,meaning⟩
  rw [← off,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,pos]

-- A source gap has no encoding. It cannot compare equal to a machine error.
def observe : SourceSem.Pred → Option TypedTLA.EvalRes
  | .verdict .holds => some (.ok (.bool true))
  | .verdict .fails => some (.ok (.bool false))
  | .verdict .faults => some .err
  | .gap _ => none

theorem observed {a b} (rel : Strict.Related .flag a b) :
    observe (SourceSem.predOf a) = some b := by
  cases rel with
  | fault => rfl
  | ok vals => cases vals with | flag b => cases b <;> rfl

theorem named (order : Order h q u fr p ts) (same : Receiver.Matches σ)
    (depth δ) :
    (fr.requests.map fun entry => observe (SourceSem.predOf
      (SourceSem.evalBlock SourceSem.budget (PreLoad.ctx fr)
        (initial (PreLoad.ctx fr) σ) entry.2.body))) =
    ts.map fun t => some (t.evalIn depth δ (ambient σ)) := by
  apply List.ext_getElem (by simp [order.length])
  intro i hi hj
  have lt : i < fr.requests.length := by simpa using hi
  obtain ⟨o,f,hit⟩ : ∃ o f, fr.requests[i]? = some (o,f) := ⟨_,_,List.getElem?_eq_getElem lt⟩
  obtain ⟨_,_,_,_,_,_,_,_,atT,_,meaning⟩ := order.position hit
  have rel := meaning.run σ same depth δ
  simp only [List.getElem_map,(List.getElem?_eq_some_iff.mp hit).choose_spec,
    (List.getElem?_eq_some_iff.mp atT).choose_spec]
  exact observed rel

theorem observations (s : Formed g c h q) (d : LoadProof.Loaded g c h q u fr σ)
    (prep : Prepared h (PreLoad.ctx fr) u)
    (done : Methods.Resolved h (PreLoad.ctx fr) u last p) (order : Order h q u fr p ts)
    (row : State (columns h.state)) (same : Receiver.Matches row) (depth δ) :
    (SourceSem.preds (PreLoad.ctx fr) (record fr.state.name.text row)).map observe =
    (p.generated.toList ++ ts).map fun t => some (t.evalIn depth δ (ambient row)) := by
  have aligned := SetupProof.link s prep d.matchesFrame same
  have machine := aligned.machine depth δ
  rw [(bounds prep).1,Option.map_some] at machine
  have eq : p.generated = generated h.state := congrArg Machine.Program.generated done.exactPlan
  unfold SourceSem.preds
  rw [List.map_append,List.map_append,List.map_map,eq]
  refine congr (congrArg List.append ?_) (named order same depth δ)
  have src : SourceSem.generated (PreLoad.ctx fr).frame (record fr.state.name.text row) = _ :=
    aligned.source
  rw [src]
  have m := Option.some.inj machine
  cases et : generated h.state <;> cases er : result row <;> rw [et,er] at m <;> try contradiction
  · rfl
  · next t b =>
      have mt := Option.some.inj m
      cases b <;> simp [verdict,observe,mt]

end B1.V1.Production
