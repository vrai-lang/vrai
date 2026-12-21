import LeafInstances

namespace B1.V1.Leaf.Controls
open Surface F0029 Strict
open Flat.Controls (ref source machine formals ps)
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000
set_option pp.maxSteps 80

def Sample.read (s : Sample) (n : Nat) (es : List Expr) :=
  Machine.visit n (s.layout.scope ps (formalHints formals)) false
    (Flat.names formals) none (s.site es).expr

def Sample.run (s : Sample) (n : Nat) (es : List Expr) (b : Bool) (x y : Int) :=
  SourceSem.eval n s.ctx (source b x y) (s.site es).expr

def expected : Option Int → SourceSem.Res SourceSem.Val
  | some z => .ok (.int z)
  | none => .fault

def compiled : Option Int → TypedTLA.EvalRes
  | some z => .ok (.int z)
  | none => .err

def Observed (s : Sample) (es : List Expr) (b : Bool) (x y : Int) (z : Option Int) :=
  s.run SourceSem.budget es b x y = expected z ∧
  ∀ (ρ : TypedTLA.ValEnv) (depth : Nat) (δ : Machine.Calls),
    ∃ t, s.read 256 es = some t ∧ t.evalIn depth δ (machine ρ b x y) = compiled z

private theorem unique {z v} (rel : Related .int (expected z) v) : v = compiled z := by
  cases z with
  | none => cases rel; rfl
  | some _ => cases rel with | ok same => cases same; rfl

-- Compute only the independent source expectation. Derive the machine
-- outcome from the structural call theorem for any ambient environment.
theorem observe {s es b x y z} (test : Tested s es) (kind : s.decl.kind = .int)
    (value : s.run SourceSem.budget es b x y = expected z) : Observed s es b x y z := by
  refine ⟨value,?_⟩
  intro ρ depth δ
  obtain ⟨_,t,_,_,_,visit,_,_,run⟩ := test b x y ρ depth δ
  change Related s.decl.kind (s.run SourceSem.budget es b x y)
    (t.evalIn depth δ (machine ρ b x y)) at run
  rw [kind,value] at run
  exact ⟨t,visit,unique run⟩

theorem choose (b : Bool) (x y : Int) :
    Observed fan triple b x y (some (if b then x else y)) := by
  apply observe speed (by rfl')
  cases b <;> rfl'

theorem lesser (b : Bool) (x y : Int) :
    Observed die pair b x y (some (if x < y then x else y)) := by
  apply observe minimum (by rfl')
  have eq : die.run SourceSem.budget pair b x y =
      ((if decide (x < y) then SourceSem.Res.ok (.int x) else .ok (.int y)) >>=
        SourceSem.narrow die.ctx die.decl.fn.ret) := by rfl'
  rw [eq]
  by_cases h : x < y <;> simp only [h,decide_true,decide_false,ite_true,ite_false,
    Bool.false_eq_true] <;> rfl'

theorem callerX (x : Int) :
    Observed secondArg [zero,ref "x"] true x 0 (some x) :=
  observe shadow (by rfl') (by rfl')

theorem alwaysFault (b : Bool) (x y : Int) :
    Observed firstArg [zero,overflow] b x y none :=
  observe unused (by rfl') (by rfl')

theorem branchFault (b : Bool) (x y : Int) :
    Observed firstArg [zero,guarded] b x y (if b then none else some 0) := by
  apply observe masked (by rfl')
  cases b <;> rfl'

theorem shortage :
    secondArg.read 1 [zero,ref "x"] = none ∧
    (secondArg.read 2 [zero,ref "x"]).isSome = true ∧
    secondArg.run 1 [zero,ref "x"] true 7 0 = .gap .fuel ∧
    secondArg.run 2 [zero,ref "x"] true 7 0 = .gap .fuel ∧
    secondArg.run 3 [zero,ref "x"] true 7 0 = .ok (.int 7) ∧
    Observed secondArg [zero,ref "x"] true 7 0 (some 7) := by
  refine ⟨?_,?_,?_,?_,?_,callerX 7⟩ <;> rfl'

def route (s : Sample) : Option Bool := do
  let f ← s.layout.functions.find? (·.key == s.decl.fn.name.text)
  match f.body with
  | .select (.lt ..) _ _ => some false
  | .bind _ (.piece (.inline (.mk (.if_ ..) _))) _ => some true
  | _ => none

theorem routes : route die = some false ∧ route fan = some true := by decide +kernel

end B1.V1.Leaf.Controls
