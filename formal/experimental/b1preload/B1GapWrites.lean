import B1GapScalar

namespace B1.V1.PreLoad
open Surface F0029 Receiver SetupProof Assembly

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {f : FnItem} {env : Lex.Env}
open SourceSem (recordGap children blockExprs stmtExprs)

variable {t : Table} {m fuel : Nat} {z : Size} {e : Expr} {st : StructItem}
  {act flat outer : Bool} {ss : List Stmt} {sp : Span}

-- A record scan precedes readFrame, so it has neither a source context
-- nor a receiver value. Only field names and owner survive local scope.
structure Fields (st : StructItem) (env : Lex.Env) : Prop where
  owner : env.record = st.name.text
  names : env.fields.map Lex.Binder.name = st.fields.map (·.name.text)
  legal : (env.fields.map Lex.Binder.name).all B0.identifier = true

theorem Fixed.names (s : Formed g c h q) (fixed : Fixed h env) : Fields h.state env := by
  refine ⟨fixed.owner,?_,?_⟩
  · rw [fixed.fields,columns,List.map_map,List.map_map]; rfl
  · rw [fixed.fields,List.map_map]
    exact Assembly.legal s

variable {n : Nat} {init : Bool} {r : Literal}

private theorem noUnknown {xs ys : List String} (h : xs ⊆ ys) :
    xs.any (· ∉ ys) = false := by
  apply List.any_eq_false.mpr
  intro k mem
  simp [h mem]

theorem issue (fields : Fields st env) (ok : Assembly.Syntax n env init t m flat z r) :
    SourceSem.recordIssue st ⟨[r.id],r.path⟩ r.fs r.spread = none := by
  have sub : r.fs.map key ⊆ env.fields.map Lex.Binder.name := by
    intro x mem
    obtain ⟨w,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨b,pick,_⟩ := ok.children w inside
    exact List.mem_map.mpr ⟨b,List.mem_of_find?_eq_some pick,
      eq_of_beq (List.find?_some (p := fun y : Lex.Binder => y.name == key w) pick)⟩
  have all := List.all_eq_true.mpr (fun k m => List.all_eq_true.mp fields.legal k (sub m))
  have nd := distinct_keys (xs := r.fs.map key) (Bool.and_eq_true_iff.mpr ⟨all,ok.unique⟩)
  have complete : r.spread.isNone = true →
      (env.fields.map Lex.Binder.name).any (· ∉ r.fs.map key) = false := by
    intro absent
    apply noUnknown
    intro k mem
    have len := ok.spread
    simp only [Spread,Option.isNone_iff_eq_none.mp absent] at len
    apply Classical.byContradiction
    intro miss
    have more := List.cons_subset.mpr ⟨mem,sub⟩
    have bad := (List.nodup_cons.mpr ⟨miss,nd⟩).length_le_of_subset more
    simp [len] at bad
    omega
  have name := ok.owner
  rw [fields.owner,Bool.or_comm] at name
  have unique := eq_of_beq ok.unique
  have included := noUnknown sub
  unfold key at unique included complete
  simp only [SourceSem.recordIssue,name,unique,← fields.names,included]
  by_cases h : r.spread.isNone = true
  · simp only [complete h]; simp
  · simp [h]

private theorem baseRoom {v} (lex : Lex.writes (Lex.resolve n) env init r.expr = some v)
    (hit : measure t (m+1) true flat r.expr = some z)
    (base : r.spread.isSome = true) : 2 ≤ z.height := by
  have given := (derive lex hit).spread
  unfold Spread at given
  split at given
  · next e => rw [e] at base; contradiction
  · next e eq =>
    rw [Literal.expr,measure] at hit
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨xs,_,rfl⟩ := hit
    rw [eq]
    have h := below (List.mem_append_right xs (List.mem_singleton_self leaf))
    change 1 ≤ _ at h
    change 2 ≤ 1 + maxOf (xs ++ [leaf]) Size.height
    omega

theorem recordScan {v} (fields : Fields st env)
    (lex : Lex.writes (Lex.resolve n) env init r.expr = some v)
    (hit : measure t (m+1) true flat r.expr = some z) (paid : z.height ≤ fuel) :
    recordGap st fuel r.expr = none := by
  have ok := derive lex hit
  have pos : 0 < z.height := by
    rw [Literal.expr,measure] at hit
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp hit
    cases Option.some.inj last
    simp only [node]; omega
  cases fuel with
  | zero => omega
  | succ k =>
    rw [Literal.expr,recordGap,issue fields ok]
    apply noHit
    intro a mem
    rcases List.mem_append.mp mem with rhs | base
    · obtain ⟨w,inside,write⟩ := List.mem_filterMap.mp rhs
      obtain ⟨_,_,child⟩ := ok.children w inside
      rw [write] at child
      obtain ⟨_,_,_,_,size,lower,_⟩ := child
      exact scalarScan size (by omega)
    · have spread := ok.spread
      unfold Spread at spread
      split at spread
      · next eq => rw [eq] at base; contradiction
      · next b eq =>
        obtain ⟨_,_,sp,rfl⟩ := spread
        rw [eq] at base
        cases List.mem_singleton.mp base
        have := baseRoom lex hit (by rw [eq]; rfl)
        cases k <;> first | rfl | omega

end B1.V1.PreLoad
