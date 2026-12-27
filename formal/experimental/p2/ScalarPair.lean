import ScalarExtension

namespace B1.V1.Receiver.Extension
open Surface F0029 Strict

def pair (i j : Int) (p q r : Span) : Expr :=
  .mk (.set [.mk (.int i) p,.mk (.int j) q]) r

def pairTerm (i j : Int) (p q : Span) : Machine.Term :=
  .insert (Flat.raw (.mk (.int i) p)) (.singleton (Flat.raw (.mk (.int j) q)))

private theorem canon (i j : Int) :
    ∃ vs, SourceSem.canon [.int i,.int j] = some vs ∧
      ∀ z : Int, (SourceSem.Val.int z ∈ vs ↔ z = i ∨ z = j) := by
  by_cases eq : i = j
  · subst j
    exact ⟨[.int i],by simp [SourceSem.canon,SourceSem.insert],by simp⟩
  by_cases lt : i < j
  · exact ⟨[.int i,.int j],by
      simp [SourceSem.canon,SourceSem.insert,SourceSem.before,SourceSem.scalarKey,eq,lt],
      by simp⟩
  · exact ⟨[.int j,.int i],by
      simp [SourceSem.canon,SourceSem.insert,SourceSem.before,SourceSem.scalarKey,eq,lt],
      by simp [or_comm]⟩

private theorem literal {i} (hi : Lex.fits i = true) (ctx s n p) :
    SourceSem.eval (n+1) ctx s (.mk (.int i) p) = .ok (.int i) := by
  have ok : SourceSem.inRange i = true := by
    have bounds := of_decide_eq_true hi
    simp [SourceSem.inRange,SourceSem.minI64,SourceSem.maxI64,bounds]
  rw [SourceSem.eval]
  simp only [SourceSem.support,ok,ite_true]

theorem sourcePair {i j vs} (hi : Lex.fits i = true) (hj : Lex.fits j = true)
    (hc : SourceSem.canon [.int i,.int j] = some vs) (ctx s n p q r) :
    SourceSem.eval (n+2) ctx s (pair i j p q r) =
      .ok (.set (.ofList vs)) := by
  rw [pair,SourceSem.eval]
  simp only [SourceSem.support,SourceSem.mapM',literal hi,literal hj]
  change (match SourceSem.canon [.int i,.int j] with
    | some c => SourceSem.Res.ok (SourceSem.Val.set (.ofList c))
    | none => .gap (.construct "set element" r)) = _
  rw [hc]

private theorem machineLiteral {i} (hi : Lex.fits i = true) (p depth δ ρ) :
    (Flat.raw (.mk (.int i) p)).evalIn depth δ ρ = .ok (.int i) := by
  have bounds := of_decide_eq_true hi
  simp only [Flat.raw,Machine.Term.evalIn,Machine.Site.eval,Raw.observeRaw,
    Raw.literal,bounds] <;> rfl

theorem machinePair {i j} (hi : Lex.fits i = true) (hj : Lex.fits j = true)
    (p q depth δ ρ) :
    (pairTerm i j p q).evalIn depth δ ρ =
      .ok (.set (TypedTLA.canonSet [.int i,.int j])) := by
  rw [pairTerm,Machine.Term.evalIn,machineLiteral hi,Machine.Term.evalIn,machineLiteral hj]

theorem pairEvidence (i j p q) {Φ Γ} :
    Nonempty (Machine.ValueIn Φ Γ (pairTerm i j p q) (.set .int)) := by
  have lit (z : Int) (sp : Span) :
      Machine.ValueIn Φ Γ (Flat.raw (.mk (.int z) sp)) .int :=
    .piece (.raw (t := .scalar .int) rfl rfl (.int z (.inl rfl)))
  exact ⟨.insert (lit i p) (.singleton (lit j q))⟩

private theorem restored (xs : List SourceSem.Val) :
    (SourceSem.Vals.ofList xs).toList = xs := by
  induction xs <;> simp_all [SourceSem.Vals.ofList,SourceSem.Vals.toList]

private theorem literalSetResult {kind shape mode bs ctx l s ρ a u ta sp rhs term costs vs ws}
    (x : Result mode bs ctx l s ρ a kind u ta)
    (scalar : shapeOf kind = some shape)
    (supported : ∀ n, SourceSem.support ctx s (n+2) (.mk (.binary .in_ a rhs) sp) = none)
    (evidence : ∀ {Φ Γ}, Nonempty (Machine.ValueIn Φ Γ term (.set shape)))
    (source : ∀ n, SourceSem.eval (n+2) ctx s rhs = .ok (.set (.ofList vs)))
    (machine : ∀ depth δ env, Machine.Term.evalIn depth δ env term = .ok (.set ws))
    (mem : ∀ {z w}, Same kind z w → (z ∈ vs ↔ w ∈ ws)) :
    Result mode bs ctx l s ρ (.mk (.binary .in_ a rhs) sp)
      .flag (node [u,node costs]) (.member ta term) := by
  have fuel {n} (h : 2 * (node [u,node costs]).expanded ≤ n+1) :
      2 * u.expanded ≤ n ∧ 2 ≤ n := by
    simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,
      List.foldr_nil] at h
    omega
  constructor
  · intro n hn
    cases n with
    | zero => change 2 * (1 + _) ≤ 0 at hn; omega
    | succ => exact .flag
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by have := (fuel hn).2; omega⟩
    exact supported k
  · exact .inl rfl
  · intro Γ scope Φ
    obtain ⟨_,ht,⟨ev⟩⟩ := x.proof scope Φ
    cases Option.some.inj (ht.symm.trans scalar)
    obtain ⟨ys⟩ := evidence (Γ := Γ) (Φ := Φ)
    exact ⟨.bool,rfl,⟨.member ev ys⟩⟩
  · intro xs n hn depth δ
    obtain ⟨n,rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by
      change 2 * (1 + _) ≤ n at hn; omega⟩
    obtain ⟨room,depthOK⟩ := fuel hn
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    have run := x.run xs _ room depth δ
    rw [SourceSem.eval,supported,Machine.Term.evalIn,machine]
    simp only [source]
    generalize SourceSem.eval (k+2) ctx s a = sa, ta.evalIn depth δ (stage ρ xs) = va at run ⊢
    cases run with
    | fault => exact .fault
    | @ok z w same =>
      have agree : decide (z ∈ (SourceSem.Vals.ofList vs).toList) = decide (w ∈ ws) := by
        simp [restored,mem same]
      change Related .flag (.ok (.bool (decide (z ∈ (SourceSem.Vals.ofList vs).toList))))
        (.ok (.bool (decide (w ∈ ws))))
      rw [agree]
      exact .ok (.flag _)

theorem memberResult {mode bs ctx l s ρ a u ta i j p q r sp}
    (x : Result mode bs ctx l s ρ a .int u ta)
    (hi : Lex.fits i = true) (hj : Lex.fits j = true) :
    Result mode bs ctx l s ρ (.mk (.binary .in_ a (pair i j p q r)) sp)
      .flag (node [u,pairSize]) (.member ta (pairTerm i j p q)) := by
  obtain ⟨vs,hc,mem⟩ := canon i j
  exact literalSetResult x (shape := .int) rfl (fun _ => rfl) (pairEvidence i j p q)
    (fun n => sourcePair hi hj hc ctx s n p q r) (machinePair hi hj p q)
    (by intro z w same; cases same; simp [mem,TypedTLA.mem_canonSet])

def flagPairTerm (i j : Bool) (p q : Span) : Machine.Term :=
  .insert (Flat.raw (.mk (.bool i) p)) (.singleton (Flat.raw (.mk (.bool j) q)))

theorem flagMemberResult {mode bs ctx l s ρ a u ta b v tb c w tc r sp}
    (x : Result mode bs ctx l s ρ a .flag u ta)
    (y : Result mode bs ctx l s ρ b .flag v tb)
    (z : Result mode bs ctx l s ρ c .flag w tc) :
    Result mode bs ctx l s ρ (.mk (.binary .in_ a (.mk (.set [b,c]) r)) sp)
      .flag (node [u,node [v,w]]) (.member ta (.insert tb (.singleton tc))) := by
  have room {n} (h : 2 * (node [u,node [v,w]]).expanded ≤ n+1) :
      ∃ j, n = j+1 ∧ 2*u.expanded ≤ j+1 ∧ 2*v.expanded ≤ j ∧ 2*w.expanded ≤ j := by
    simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at h
    exact ⟨n-1,by omega,by omega,by omega,by omega⟩
  have supported (n) (hb : 2*v.expanded ≤ n) (hc : 2*w.expanded ≤ n) :
      SourceSem.support ctx s (n+1) (.mk (.binary .in_ a (.mk (.set [b,c]) r)) sp) = none := by
    have first := y.known n hb
    have second := z.known n hc
    simp only [SourceSem.support,SourceSem.tyOf,List.map_cons,List.map_nil]
    generalize SourceSem.tyOf ctx n s.tys b = t at first ⊢
    generalize SourceSem.tyOf ctx n s.tys c = t' at second ⊢
    cases first; cases second; rfl
  constructor
  · intro n hn
    cases n with
    | zero => change 2 * (1 + _) ≤ 0 at hn; omega
    | succ => exact .flag
  · intro n hn
    obtain ⟨j,rfl,_,hb,hc⟩ := room hn
    exact supported j hb hc
  · exact .inl rfl
  · intro Γ scope Φ
    obtain ⟨_,ht,⟨ev⟩⟩ := x.proof scope Φ
    obtain ⟨_,hu,⟨first⟩⟩ := y.proof scope Φ
    obtain ⟨_,hv,⟨second⟩⟩ := z.proof scope Φ
    cases Option.some.inj (ht.symm.trans hu)
    cases Option.some.inj (ht.symm.trans hv)
    exact ⟨.bool,rfl,⟨.member ev (.insert first (.singleton second))⟩⟩
  · intro xs n hn depth δ
    obtain ⟨n,rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by
      change 2 * (1 + _) ≤ n at hn; omega⟩
    obtain ⟨j,rfl,ha,hb,hc⟩ := room hn
    have ca := x.run xs (j+1) ha depth δ
    have cb := y.run xs j hb depth δ
    have cc := z.run xs j hc depth δ
    rw [SourceSem.eval,supported j hb hc,Machine.Term.evalIn]
    simp only [SourceSem.eval,SourceSem.support,SourceSem.mapM',Machine.Term.evalIn]
    generalize SourceSem.eval (j+1) ctx s a = sa, ta.evalIn depth δ (stage ρ xs) = va at ca ⊢
    generalize SourceSem.eval j ctx s b = sb, tb.evalIn depth δ (stage ρ xs) = vb at cb ⊢
    generalize SourceSem.eval j ctx s c = sc, tc.evalIn depth δ (stage ρ xs) = vc at cc ⊢
    cases ca with
    | fault => exact .fault
    | ok lhs =>
      cases cb with
      | fault => exact .fault
      | ok first =>
        cases cc with
        | fault => exact .fault
        | ok second =>
          cases lhs with
          | flag i =>
            cases first with
            | flag j =>
              cases second with
              | flag k => cases i <;> cases j <;> cases k <;> exact .ok (.flag _)

theorem singleResult {knd mode bs ctx l s ρ a u ta b v tb r sp}
    (x : Result mode bs ctx l s ρ a knd u ta)
    (y : Result mode bs ctx l s ρ b knd v tb) :
    Result mode bs ctx l s ρ (.mk (.binary .in_ a (.mk (.set [b]) r)) sp)
      .flag (node [u,node [v]]) (.member ta (.singleton tb)) := by
  have room {n} (h : 2 * (node [u,node [v]]).expanded ≤ n+1) :
      ∃ j, n = j+1 ∧ 2 * u.expanded ≤ j+1 ∧ 2 * v.expanded ≤ j := by
    simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at h
    exact ⟨n-1,by omega,by omega,by omega⟩
  have supported (n) (hn : 2 * v.expanded ≤ n) : SourceSem.support ctx s (n+1)
      (.mk (.binary .in_ a (.mk (.set [b]) r)) sp) = none := by
    have ty := y.known n hn
    simp only [SourceSem.support,SourceSem.tyOf,List.map_cons,List.map_nil]
    generalize SourceSem.tyOf ctx n s.tys b = t at ty ⊢
    cases ty <;> rfl
  constructor
  · intro n hn
    cases n with
    | zero => change 2 * (1 + _) ≤ 0 at hn; omega
    | succ => exact .flag
  · intro n hn
    obtain ⟨j,rfl,_,hb⟩ := room hn
    exact supported j hb
  · exact .inl rfl
  · intro Γ scope Φ
    obtain ⟨_,ht,⟨ev⟩⟩ := x.proof scope Φ
    obtain ⟨_,hu,⟨element⟩⟩ := y.proof scope Φ
    cases Option.some.inj (ht.symm.trans hu)
    exact ⟨.bool,rfl,⟨.member ev (.singleton element)⟩⟩
  · intro xs n hn depth δ
    obtain ⟨n,rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by
      change 2 * (1 + _) ≤ n at hn; omega⟩
    obtain ⟨j,rfl,ha,hb⟩ := room hn
    have ca := x.run xs (j+1) ha depth δ
    have cb := y.run xs j hb depth δ
    rw [SourceSem.eval,supported j hb,Machine.Term.evalIn,Machine.Term.evalIn]
    simp only [SourceSem.eval,SourceSem.support,SourceSem.mapM']
    generalize SourceSem.eval (j+1) ctx s a = sa, ta.evalIn depth δ (stage ρ xs) = va at ca ⊢
    generalize SourceSem.eval j ctx s b = sb, tb.evalIn depth δ (stage ρ xs) = vb at cb ⊢
    cases ca with
    | fault => exact .fault
    | ok left =>
      cases cb with
      | fault => exact .fault
      | ok right =>
        cases left with
        | int i =>
          cases right with
          | int k =>
            change Related .flag (.ok (.bool (decide (SourceSem.Val.int i ∈ [.int k]))))
              (.ok (.bool (decide (TypedTLA.Val.int i ∈ [.int k]))))
            simp only [List.mem_singleton,SourceSem.Val.int.injEq,TypedTLA.Val.int.injEq]
            exact .ok (.flag _)
        | flag i =>
          cases right with
          | flag k =>
            change Related .flag (.ok (.bool (decide (SourceSem.Val.bool i ∈ [.bool k]))))
              (.ok (.bool (decide (TypedTLA.Val.bool i ∈ [.bool k]))))
            simp only [List.mem_singleton,SourceSem.Val.bool.injEq,TypedTLA.Val.bool.injEq]
            exact .ok (.flag _)

end B1.V1.Receiver.Extension
