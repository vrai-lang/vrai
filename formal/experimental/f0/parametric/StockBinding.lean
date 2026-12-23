import StockDiagnostic

namespace Stock.Family
open Surface SourceSem InductiveFrame Ledger
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- A family of ASTs, not a claim that the file declares symbolic parameters.
-- Only the two literal values of the conserved model vary. Keep their spans.
private def bindValue (n : Int) (credit : Bool) (name : String) (e : Expr) : Expr :=
  if name == "STOCK" then .mk (.int n) (exprSpan e)
  else if name == "RETURN_UNIT" then .mk (.bool credit) (exprSpan e)
  else e

def family (n : Int) (credit : Bool) : Graph :=
  { original with files := original.files.map fun file =>
    { file with ast := {items := file.ast.items.map fun
      | .model m => if m.name.text == "conserved" then
          .model {m with entries := m.entries.map fun
            | .const k e s => .const k (bindValue n credit k.text e) s
            | x => x}
        else .model m
      | x => x} } }

theorem concrete : family 2 true = original := rfl

def seed := (input original).get isolated

def op (n : Int) (b : Bool) :=
  operational (family n b) "conserved" (some seed.metadata)

theorem annotation (n : Int) (b : Bool) :
    InductiveFrame.read (family n b) "conserved" = .ok (some seed.metadata) := rfl

def frame (n : Int) (b : Bool) : Frame :=
  { seed.ctx.frame with consts := seed.ctx.frame.consts.map fun (k,i,e) =>
      (k,i,bindValue n b k e) }

def context (n : Int) (b : Bool) : Ctx :=
  ⟨frame n b,[("STOCK",.int n),("RETURN_UNIT",.bool b)]⟩

theorem framing (n : Int) (b : Bool) :
    readFrame (op n b) "conserved" = .ok (frame n b) := rfl

theorem in_range {n : Int} (lo : 0 ≤ n) (hi : n ≤ maxI64) : inRange n = true := by
  simp only [inRange,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨Int.le_trans (by decide : minI64 ≤ 0) lo, hi⟩

private theorem literal (c : Ctx) (s : Span) {n : Int} (h : inRange n = true) :
    eval budget c ⟨[],none,[]⟩ (.mk (.int n) s) = .ok (.int n) := by
  unfold budget
  rw [eval]
  simp only [support,h,ite_true]

private def stockSite := exprSpan seed.ctx.frame.consts[0].2.2

private theorem constants (n : Int) (b : Bool) (h : inRange n = true) :
    evalConsts (frame n b) [] (constOrder (frame n b).consts) = .inr (context n b) := by
  let fr := frame n b
  change evalConsts fr [] (("STOCK",0,.mk (.int n) stockSite) :: fr.consts.drop 1) = _
  rw [evalConsts]
  simp only [literal _ _ h]
  rfl

private theorem assumptions (n : Int) (b : Bool) (lo : 0 ≤ n) :
    checkAssumptions (context n b) (frame n b).assumptions = none := by
  let a := seed.ctx.frame.assumptions[0]
  have ok : evalBlock budget (context n b) ⟨[],none,[]⟩ a.2.body = .ok (.bool true) := by
    change Res.ok (Val.bool (decide (n ≥ 0))) = _
    rw [decide_eq_true lo]
  change checkAssumptions (context n b) [(a.1,a.2)] = none
  rw [checkAssumptions,ok]
  rfl

theorem binding (n : Int) (b : Bool) (lo : 0 ≤ n) (hi : n ≤ maxI64) :
    load (op n b) "conserved" = .ready (context n b) [row ⟨n,0⟩] := by
  have bounds : checkConstBounds (frame n b) (context n b)
      (constOrder (frame n b).consts) = none := rfl
  have ranges : checkBounds (boundTypes (frame n b)) = none := rfl
  simp only [load,framing,constants n b (in_range lo hi),ranges,Option.orElse,
    bounds,assumptions n b lo]
  rfl

end Stock.Family
