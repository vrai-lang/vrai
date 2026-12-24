import FamilyEvidence

/- Boolean and set operations. Comparisons use exprInnerAt on the right.
Conjunction and disjunction use the production left-chain traversal. -/

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)

namespace Replay

def direct : Expr → Bool
  | .mk (.field ..) _ | .mk (.index ..) _ => true
  | _ => false

theorem unhinted {e : Expr} (h : direct e = true) (s : St) :
    untypedLiteral e = false ∧ (needsContext e).run s = .ok (false,s) := by
  unfold direct at h
  split at h <;> first | exact ⟨rfl,rfl⟩ | contradiction

def tagExpr : Expr → Bool
  | .mk (.path ⟨[_],_⟩) _ | .mk (.struct ⟨[_],_⟩ _ _ _) _ => true
  | _ => false

theorem hint {e : Expr} (h : tagExpr e = true) (s : St) :
    ∃ b, (needsContext e).run s = .ok (b,s) := by
  unfold tagExpr at h
  split at h <;> first | exact ⟨_,rfl⟩ | contradiction

theorem compared {l u : St} {a b : Expr} {id : Nat} {d : Nat}
    (free : direct a = true) (tag : tagExpr b = true)
    (left : (exprAt (d+3) a none).run l = .ok ({ty := .def_ id},u))
    {v : St} (right : (exprInnerAt (d+2) b (some (.def_ id))).run u = .ok ({ty := .def_ id},v)) :
    (pairAt (d+4) a b).run l = .ok (({ty := .def_ id},{ty := .def_ id}),v) := by
  obtain ⟨no,ctx⟩ := unhinted free l
  rw [pairAt.eq_def]
  dsimp only
  rw [no]
  simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
  obtain ⟨_,h⟩ := hint tag l
  rw [StateT.run_bind,h,ok_bind,StateT.run_bind,ctx,ok_bind,StateT.run_bind,h,ok_bind]
  simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
  rw [StateT.run_bind,left,ok_bind]
  dsimp only
  rw [pairRhsAt]
  dsimp only
  rw [StateT.run_bind,siblingTy.eq_def,right,ok_bind]
  have compat : compatible (.def_ id) (.def_ id) = true := by
    rw [compatible.eq_def,ite_eq_left (beq_self_eq_true _)]
  have noCast : needsCoerce (.def_ id) (.def_ id) = false := by
    rw [needsCoerce.eq_def,ite_eq_left (beq_self_eq_true _)]
  simp [pairCheckedV,expectTy,siblingTy.eq_def,compat,noCast]
  rfl

def equal {s k env d a b sp w id op} (root : Root s) (free : direct a = true) (tag : tagExpr b = true)
    (kind : op = BinaryOp.eq ∨ op = .ne)
    (lhs : Eval s k env (d+3) a none (.def_ id))
    (rhs : Raw s k env d b (some (.def_ id)) (.def_ id)) :
    Raw s k env (d+6) (.mk (.binary op a b) sp) w .bool :=
  lhs.pair (inner root rhs) fun _ _ _ x y => by
    have pair := compared free tag x y
    unfold Returns
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k,Expr.sp]
    rcases kind with rfl | rfl <;> (
      rw [binaryAt.eq_def]
      dsimp only
      rw [defaultBinaryAt.eq_def]
      dsimp only
      simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
      rw [StateT.run_bind,pair,ok_bind]
      dsimp only
      rw [binaryValuesAt.eq_def]
      rfl)

run_cmd Induction.audit ``equal

def memberOf {s k env d a sp w id e} {f : Ident} {q}
    (rhs : Eval s k env d (.mk (.field e f) q) none (.set (.def_ id)))
    (lhs : Eval s k env d a (some (.def_ id)) (.def_ id)) :
    Raw s k env (d+1) (.mk (.binary .in_ a (.mk (.field e f) q)) sp) w .bool :=
  rhs.pair lhs fun l _ _ y x => by
    unfold Returns at *
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k,Expr.sp]
    rw [binaryAt.eq_def]
    dsimp only
    have ctx : (needsContext (.mk (.field e f) q)).run (atEnv s env l) =
        .ok (false,atEnv s env l) := rfl
    simp only [literalSet,Bool.false_eq_true,↓reduceIte,StateT.run_bind,ctx,ok_bind,y,probeTy,x]
    rfl

def singleton {s k env d a sp t}
    (item : Eval s k env d a (some t) t) :
    Raw s k env (d+1) (.mk (.set [a]) sp) (some (.set t)) (.set t) :=
  item.map fun l u x => by
    unfold Returns at *
    have one : (sameTypeAt (d+1) [a] (some t)).run (atEnv s env l) =
        .ok (([{ty := t}],t),atEnv s env u) := by
      rw [sameTypeAt.eq_def]
      dsimp only
      rw [show List.range [a].length = [0] by rfl,List.forIn_cons]
      erw [StateT.run_bind,StateT.run_bind,StateT.run_bind,x]
      rfl
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k]
    erw [StateT.run_bind,one]
    rfl

def union {s k env d e f q b sp t}
    (lhs : Eval s k env (d+1) (.mk (.field e f) q) (some (.set t)) (.set t))
    (rhs : Eval s k env (d+1) b (some (.set t)) (.set t)) :
    Raw s k env (d+3) (.mk (.binary .union (.mk (.field e f) q) b) sp) (some (.set t)) (.set t) :=
  lhs.pair rhs fun _ _ _ x y => by
    unfold Returns at *
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k,Expr.sp]
    rw [binaryAt.eq_def]
    dsimp only [Expr.k]
    erw [defaultBinaryAt.eq_def]
    dsimp only
    erw [StateT.run_bind,x,ok_bind,StateT.run_bind,y,ok_bind,pure_bind]
    dsimp only
    rw [binaryValuesAt.eq_def]
    simp [isBv,isDecimal,isInt]
    rfl

def negate {s k env d a sp w}
    (arg : Eval s k env d a none .bool) :
    Raw s k env d (.mk (.unary .not a) sp) w .bool :=
  arg.map fun _ _ hit => by
    unfold Returns at *
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k]
    erw [StateT.run_bind,hit]
    rfl

run_cmd Induction.audit ``memberOf
run_cmd Induction.audit ``union

def rest (d : Nat) (xs : List (Expr × Span)) : Check.M PUnit :=
  forIn xs PUnit.unit fun (r,_) _ => do
    let _ ← exprAt d r (some .bool)
    pure (.yield .unit)

def stop {s k env d} : Evidence k (Returns s env (rest d []) PUnit.unit) :=
  Evidence.pure fun _ => rfl

def more {s k env d a p xs}
    (item : Eval s k env d a (some .bool) .bool)
    (tail : Evidence k (Returns s env (rest d xs) PUnit.unit)) :
    Evidence k (Returns s env (rest d ((a,p)::xs)) PUnit.unit) :=
  item.pair tail fun _ _ _ h run => by
    unfold Returns rest at *
    rw [List.forIn_cons,StateT.run_bind,StateT.run_bind,h]
    exact run

def logical {s k env d a b sp w op}
    (kind : op = BinaryOp.and ∨ op = .or)
    (head : Eval s k env d (chain op a b sp).1 (some .bool) .bool)
    (tail : Evidence k (Returns s env (rest d (chain op a b sp).2) PUnit.unit)) :
    Raw s k env (d+1) (.mk (.binary op a b) sp) w .bool :=
  head.pair tail fun _ _ _ h run => by
    unfold Returns rest at *
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k,Expr.sp]
    rcases kind with rfl | rfl <;> (
      rw [binaryAt.eq_def]
      dsimp only
      rw [StateT.run_bind,h,ok_bind]
      erw [StateT.run_bind,run]
      rfl)

run_cmd Induction.audit ``logical

end Replay
end F0029.Family.Decl
