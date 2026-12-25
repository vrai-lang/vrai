import Pipeline.Surface.Tr.Model

/-! Translator branches that no source model reaches, so the differential can't see them. The
rule mutation suite runs this file; a failing `#guard` kills the mutant. -/

open TypedTLA Pipeline.Surface Pipeline.Surface.Tr

-- The parser only makes signed 64-bit literals, but a supplied graph can hold one past the
-- largest. Negating it must stay an error.
#guard evalM elabCfg .empty (fun _ => none)
    (negIntLit (Φ := .empty) (Γ := fun _ => none) 9223372036854775808).e == .err

-- A range ending before the least Int is empty whatever its lower bound is, including one
-- that doesn't fold to a literal.
#guard
  let low : Tm .empty (fun _ => some .int) .int := ⟨.var "low", .var rfl⟩
  let (l, h) := exclBounds low (Tm.intLit (-9223372036854775808))
  evalM elabCfg .empty (fun _ => some (.int (-5))) (Tm.rangeSet l h).e == .ok (.set [])

-- A lower bound taken from an exclusive upper bound is one less than that entry, also when the
-- entry doesn't fold. From source every such entry is a literal.
#guard evalM elabCfg .empty (fun _ => none)
    (recordedRange (Φ := .empty) (Γ := fun _ => none)
      (Tm.add (Tm.intLit 2) (Tm.intLit 3), true) (Tm.intLit 6, false)).e
  == .ok (.set [.int 4, .int 5, .int 6])

/-! Why ci/rule_survivors.txt calls three mutants equivalent. -/

-- negIntLit's second branch: `0` -> `1` gives the same answer for every operand that reaches it.
theorem neg_zero_one (n : Int) (h : (inI64b n && inI64b (-n)) = false) (env : ValEnv) :
    evalM elabCfg .empty env (.sub (.intLit 1) (.intLit n))
      = evalM elabCfg .empty env (.sub (.intLit 0) (.intLit n)) := by
  by_cases hn : inI64b n = true
  · have hmin : n = -9223372036854775808 := by
      simp [inI64b] at h hn
      omega
    subst hmin
    simp [evalM, elabCfg, IntMode.chk, inI64b]
  · simp [evalM, elabCfg, IntMode.chk, hn]

-- exclBounds' last fallback: any `(a, b)` with `b < a` answers as `(1, 0)` does, whatever `lo` is.
theorem fallback_empty (lo : Expr) (a b : Int) (ha : inI64b a = true) (hb : inI64b b = true)
    (hab : b < a) (env : ValEnv) :
    evalM elabCfg .empty env (.rangeSet (.letIn "_" lo (.intLit a)) (.intLit b))
      = evalM elabCfg .empty env (.rangeSet (.letIn "_" lo (.intLit 1)) (.intLit 0)) := by
  have h1 : inI64b 1 = true := by decide
  have h0 : inI64b 0 = true := by decide
  cases h : evalM elabCfg .empty env lo
  all_goals
    simp only [elabCfg] at h
    simp [evalM, elabCfg, IntMode.chk, makeRangeSet, h, ha, hb, h1, h0, hab]
  all_goals
    intro
    omega
