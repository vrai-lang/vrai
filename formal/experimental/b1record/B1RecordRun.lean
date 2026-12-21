import B1RecordAssemble

namespace B1.V1.Assembly
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {n m : Nat} {t : Table} {init flat : Bool} {q : Size} {r : Literal}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}
  {ts : Fin cs.length → Machine.Term}

variable {depth : Nat} {δ : Machine.Calls}

private theorem packedValue {σ : State cs} (ne : cs ≠ [])
    (all : ∀ i, (ts i).evalIn depth δ ρ = .ok (σ i).2) :
    (bundle ts).evalIn depth δ ρ = .ok (value σ) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    unfold bundle value
    simp only [List.length_cons,List.ofFn_succ]
    cases cs with
    | nil => exact all 0
    | cons d ds =>
      have tail := ih (ts := fun i => ts i.succ) (σ := fun i => σ i.succ) (by simp)
        (fun i => all i.succ)
      unfold bundle value at tail
      simp only [List.length_cons,List.ofFn_succ] at tail ⊢
      rw [tuple,Machine.Term.evalIn,all,tail]
      rfl

private theorem packedFault {k} {terms : Fin k → Machine.Term} (i : Fin k)
    (bad : (terms i).evalIn depth δ ρ = .err) : (bundle terms).evalIn depth δ ρ = .err := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    unfold bundle
    rw [List.ofFn_succ]
    cases k with
    | zero => rw [show i = 0 from Fin.ext (by omega)] at bad; exact bad
    | succ k =>
      rw [List.ofFn_succ,tuple,Machine.Term.evalIn]
      cases i using Fin.cases with
      | zero => rw [bad]
      | succ i =>
        have tail := ih (terms := fun i => terms i.succ) i bad
        unfold bundle at tail
        rw [List.ofFn_succ] at tail
        rw [tail]
        cases (terms 0).evalIn depth δ ρ <;> rfl

-- The observations include the emitted row or a fault bit. Neither
-- observation names the first failing child.
inductive Outcome (cs : Columns) (owner : String) :
    SourceSem.Res SourceSem.Val → Machine.Outcomes → Prop
  | ok (σ : State cs) (aligned : Receiver.Matches σ) :
      Outcome cs owner (.ok (Receiver.record owner σ)) ([value σ],false)
  | fault : Outcome cs owner .fault ([],true)

private theorem fails {k y} (h : Related k .fault y) : y = .err := by cases h; rfl

theorem execute (a : Input cs ctx l env init s ρ) (ok : Syntax n env init t m flat q r)
    (p : Plan cs ctx l env q r s ρ ts) (fuel : Nat) (budget : 2*q.expanded ≤ fuel) (depth : Nat) :
    Outcome cs ctx.frame.state.name.text (SourceSem.eval fuel ctx s r.expr)
      ((Machine.Step.give (bundle ts)).run depth ρ) := by
  have pos := ok.positive
  cases fuel with
  | zero => omega
  | succ k =>
    have part := partition a.toLayout ok
    have all := p.total part budget
    rw [source a ok (by omega),Machine.Step.run]
    rcases sweep all with ⟨bad,w,mem,fail⟩ | ⟨ws,good,found⟩
    · obtain ⟨i,pick⟩ := part.active mem
      have run := (p.per i).runs k budget depth (fun _ => none)
      simp only [readAt,pick,fail] at run
      rw [bad,Machine.Term.eval,packedFault (terms := ts) i (fails run)]
      exact .fault
    · obtain ⟨σ,same,assembled,each⟩ := gathered a.schema p budget found depth (fun _ => none)
      rw [good,Machine.Term.eval,packedValue a.schema.nonempty each]
      change Outcome _ _ (assemble ctx s r ws) _
      rw [assembled]
      exact .ok σ same

theorem agreement {v} (a : Input cs ctx l env init s ρ)
    (read : Lex.writes (Lex.resolve n) env init r.expr = some v)
    (measured : measure t (m+1) true flat r.expr = some q) (room : q.height ≤ 256)
    (ih : Children cs ctx l env init t n m flat r) :
    ∃ ts, Plan cs ctx l env q r s ρ ts ∧
      ∀ fuel, 2*q.expanded ≤ fuel → ∀ depth,
        Outcome cs ctx.frame.state.name.text (SourceSem.eval fuel ctx s r.expr)
          ((Machine.Step.give (bundle ts)).run depth ρ) := by
  obtain ⟨ts,p⟩ := produce a read measured room ih
  exact ⟨ts,p,execute a (derive read measured) p⟩

#print axioms Plan.total
#print axioms sweep
#print axioms store
#print axioms gathered
#print axioms agreement

end B1.V1.Assembly
