import FlatLeaf

namespace B1.V1.Flat
open Surface F0029 Strict
open Machine (visit shared sharedResult Shape Term)

def branch (g a b : Expr) (p q r sp : Span) : Expr :=
  .mk (.if_ g (.mk [] a p) (some (.mk (.block (.mk [] b q)) r))) sp

def price (c u v : Size) := node [c,node [u],node [v]]

variable {bs : Lex.Names} {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {l : Machine.Layout}
    {ctx : SourceSem.Ctx} {k : Lex.Kind} {g a b : Expr} {c u v : Size}
    {p q r sp : Span}

private theorem room {n} (hn : 2 * (price c u v).expanded ≤ n) :
    4 ≤ n ∧ 2 * c.expanded + 1 ≤ n ∧ 2 * u.expanded + 2 ≤ n ∧ 2 * v.expanded + 3 ≤ n := by
  simp only [price,node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hn
  omega

private theorem visits {d} (hd : (price c u v).height ≤ d) :
    1 ≤ d ∧ c.height + 1 ≤ d ∧ u.height + 1 ≤ d ∧ v.height + 1 ≤ d := by
  simp only [price,node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hd
  omega

private theorem joined {x y} (left : HasType k x) (right : HasType k y) :
    HasType k (match (generalizing := false) x with
      | some t => if !t.intLike then x else if y == x then x
        else if (y.map SourceSem.VTy.intLike).getD false then some .int else none
      | none => none) := by
  cases left <;> cases right <;> simp only [SourceSem.VTy.intLike,Option.map_some,
    Option.getD_some,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false]
  all_goals first | constructor | split <;> constructor

theorem branch_type (yes : Derived bs s ρ l ctx a k u) (no : Derived bs s ρ l ctx b k v)
    (n) (hn : 2 * (price c u v).expanded ≤ n) :
    HasType k (SourceSem.tyOf ctx n s.tys (branch g a b p q r sp)) := by
  obtain ⟨_,_,ha,hb⟩ := room hn
  obtain ⟨n,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  rw [branch,SourceSem.tyOf]
  simp only [yes.closed,Bool.false_eq_true,ite_false,List.foldl_nil]
  have same := joined (yes.known (n+1) (by omega)) (no.known n (by omega))
  have block : SourceSem.tyOf ctx (n+1) s.tys (.mk (.block (.mk [] b q)) r) =
      SourceSem.tyOf ctx n s.tys b := rfl
  rw [block]
  exact same

-- The else block has one additional expression wrapper in SourceSem.
-- The production reader visits the two tails directly.
theorem select_runs {tg ta tb}
    (guarded : Runs ctx s ρ g .flag c tg)
    (yes : Runs ctx s ρ a k u ta) (no : Runs ctx s ρ b k v tb) :
    Runs ctx s ρ (branch g a b p q r sp) k (price c u v) (.select tg ta tb) := by
  intro n hn d δ
  obtain ⟨_,hg,ha,hb⟩ := room hn
  obtain ⟨n,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  have guardOK := guarded (n+2) (by omega) d δ
  rw [branch,SourceSem.eval,Machine.Term.evalIn]
  simp only [SourceSem.support]
  generalize SourceSem.eval (n+2) ctx s g = x, tg.evalIn d δ ρ = y at guardOK ⊢
  cases guardOK with
  | fault => exact .fault
  | ok same =>
    cases same with
    | flag bit =>
      cases bit
      · exact no n (by omega) d δ
      · exact yes (n+1) (by omega) d δ

private theorem embed_eq (d δ) :
    (raw (branch g a b p q r sp)).evalIn d δ ρ =
    (Machine.Term.select (raw g) (raw a) (raw b)).evalIn d δ ρ := by
  simp only [raw,branch,Machine.Term.evalIn,Machine.Site.eval,Raw.observeRaw]
  cases Raw.observeRaw (fun _ => false) false ρ g with
  | err => rfl
  | ok v => cases v <;> first | rfl | rename_i f; cases f <;> rfl

def useInline (l : Machine.Layout) (xs : List String) (w : Option Shape) (e : Expr) :=
  shared l xs e && ((w.bind Shape.scalar?).isSome || sharedResult l.scalarNames e)

theorem branch_read {d recv xs w tg ta tb} (nw : w ≠ some Shape.nat)
    (guarded : visit d l recv xs none g = some tg)
    (yes : visit d l recv xs w a = some ta) (no : visit d l recv xs w b = some tb) :
    let e := branch g a b p q r sp
    visit (d+1) l recv xs w e =
      some (if useInline l xs w e then raw e else .select tg ta tb) := by
  dsimp only
  split <;> rename_i test <;> unfold useInline branch at test <;> rw [branch,visit]
  · simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,test,ite_true] <;> rfl
  · simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,test,guarded,yes,no] <;> rfl

theorem conditional (guarded : Derived bs s ρ l ctx g .flag c)
    (yes : Derived bs s ρ l ctx a k u) (no : Derived bs s ρ l ctx b k v) :
    Derived bs s ρ l ctx (branch g a b p q r sp) k (price c u v) := by
  have inlineOK : shared l (names bs) (branch g a b p q r sp) = true →
      Inline bs k (branch g a b p q r sp) ∧
      Runs ctx s ρ (branch g a b p q r sp) k (price c u v) (raw (branch g a b p q r sp)) := by
    intro h
    simp only [branch,shared,Bool.and_eq_true] at h
    obtain ⟨pg,rg⟩ := guarded.embed h.1.1
    obtain ⟨pa,ra⟩ := yes.embed h.1.2
    obtain ⟨pb,rb⟩ := no.embed h.2
    refine ⟨pg.branch pa pb.block,?_⟩
    intro n hn d δ
    rw [embed_eq]
    exact select_runs rg ra rb n hn d δ
  refine ⟨branch_type yes no,?_,(by intro _ _ h; cases h),.inl rfl,inlineOK,?_⟩
  · intro n
    cases n with
    | zero => rfl
    | succ n => rw [branch,SourceSem.needsContext,yes.closed]; rfl
  · intro d hd recv w nw
    obtain ⟨_,hg,ha,hb⟩ := visits hd
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨tg,rg,pg,eg⟩ := guarded.read d (by omega) recv none (by decide)
      obtain ⟨ta,ra,pa,ea⟩ := yes.read d (by omega) recv w nw
      obtain ⟨tb,rb,pb,eb⟩ := no.read d (by omega) recv w nw
      refine ⟨_,branch_read nw rg ra rb,?_⟩
      split
      · next hit =>
        obtain ⟨ready,go⟩ := inlineOK (Bool.and_eq_true_iff.mp hit).1
        exact ⟨ready.evidence,go⟩
      · exact ⟨pg.select pa pb,select_runs eg ea eb⟩

end B1.V1.Flat
