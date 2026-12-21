import B1GapWrites

namespace B1.V1.PreLoad
open Surface F0029 Receiver SetupProof Assembly

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {f : FnItem} {env : Lex.Env}
open SourceSem (recordGap children blockExprs stmtExprs)

variable {t : Table} {m fuel : Nat} {z : Size} {e : Expr} {st : StructItem}
  {act flat outer : Bool} {ss : List Stmt} {sp : Span}

private abbrev Scan := Option Lex.Value × Lex.Env × List Lex.Use

private theorem finalEnv {acc : List Lex.Use} {last : Scan}
    {step : Stmt → Scan → Option (ForInStep Scan)}
    (fields : Fields st env)
    (run : forIn ss (none,env,acc) step = some last)
    (one : ∀ x a us r, Fields st a → step x (none,a,us) = some r →
        ∃ b more, r = .yield (none,b,more) ∧ Fields st b) :
    ∃ b more, last = (none,b,more) ∧ Fields st b := by
  induction ss generalizing env acc with
  | nil => cases run; exact ⟨_,_,rfl,fields⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨a,hit,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,_,rfl,after⟩ := one _ _ _ _ fields hit
    exact ih after rest

theorem tailRead {n v} (fields : Fields st env)
    (lex : Lex.block (Lex.resolve n) env true (.mk ss e sp) = some v) :
    ∃ b u, Fields st b ∧ Lex.resolve n b true e = some u := by
  unfold Lex.block at lex
  dsimp only at lex
  obtain ⟨last,run,done⟩ := Option.bind_eq_some_iff.mp lex
  obtain ⟨b,_,rfl,after⟩ := finalEnv fields run (by
    intro x a us r keep hit
    dsimp only at hit
    split at hit <;> try contradiction
    all_goals
      simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      first
      | obtain ⟨_,_,_,_,rfl⟩ := hit
        exact ⟨_,_,rfl,keep.owner,keep.names,keep.legal⟩
      | obtain ⟨_,_,_,_,_,_,rfl⟩ := hit
        exact ⟨_,_,rfl,keep⟩)
  dsimp only at done
  obtain ⟨u,hit,_⟩ := Option.bind_eq_some_iff.mp done
  exact ⟨_,_,after,hit⟩

theorem actionScan {n v} (fields : Fields st env)
    (lex : Lex.resolve n env true e = some v)
    (hit : measure t m true flat e = some z) (paid : z.height ≤ fuel) :
    recordGap st fuel e = none := by
  induction m generalizing n fuel env v e z with
  | zero => contradiction
  | succ m ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [measure.eq_def] at hit
      dsimp only at hit
      split at hit <;> try contradiction
      all_goals rw [Lex.resolve.eq_def] at lex; dsimp only at lex

      · rename_i b pos
        cases b
        obtain ⟨_,_,same,last⟩ := tailRead fields lex
        exact wrapped hit paid (fun _ _ a _ => scalarScan a)
          (fun _ a _ => ih same last a) _
      · rename_i xs pos _
        simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at lex hit
        obtain ⟨_,_,_,writes,_⟩ := lex
        obtain ⟨_,_,sizes,measured,rfl⟩ := hit
        change 1 + maxOf sizes Size.height ≤ fuel at paid
        cases fuel with
        | zero => omega
        | succ k =>
          change xs.findSome? (recordGap st k) = none
          apply noHit
          intro a mem
          obtain ⟨_,_,read⟩ := mapped writes mem
          obtain ⟨u,inside,size⟩ := mapped measured mem
          have := below inside
          exact ih fields read size (by omega)
      · obtain ⟨r,eq⟩ := shape lex
        rw [eq] at lex ⊢
        apply recordScan (t := t) (m := m) (flat := flat) fields lex _ paid
        rw [← eq]
        exact hit

theorem outerScan {b : Block} {n v}
    (fields : Fields st env) (lex : Lex.block (Lex.resolve n) env act b = some v)
    (hit : block (measure t m) act flat true b = some z) (paid : z.height ≤ fuel)
    (pos : Span) : recordGap st fuel (.mk (.block b) pos) = none := by
  cases b
  refine wrapped hit paid (fun _ _ a _ => scalarScan a) ?_ _
  cases act with
  | false => exact fun _ a _ => scalarScan a
  | true =>
    obtain ⟨_,_,same,last⟩ := tailRead fields lex
    exact fun _ a _ => actionScan same last a

#print axioms scalarScan
#print axioms recordScan
#print axioms actionScan

end B1.V1.PreLoad
