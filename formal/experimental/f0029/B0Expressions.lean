import B0Catalog

namespace F0029.B0
open Surface

def spanOf : Expr → Span
  | .mk _ s => s

/-- The only recursion is on strict children of the original AST. The
    output includes a derivation, even in an unspecified operand context. -/
def expression (fs : List Ident) (w : Expected) (raw : Expr) :
    Rules {x // Reads fs w raw x} :=
  match raw with
  | .mk (.bool b) _ => .done ⟨.lit b, .lit⟩
  | .mk (.field (.mk .selfValue _) f) _ =>
    match h : position fs f.text with
    | some i => .done ⟨.read i, .field h⟩
    | none => .stop ⟨.unknownField f.text, some f.span⟩
  | .mk (.unary .not a) _ => do
    let x ← expression fs .unspecified a
    return ⟨.neg x.val, .neg x.property⟩
  | .mk (.binary .and a b) _ => do
    let x ← expression fs (sibling b) a
    let y ← expression fs (sibling a) b
    return ⟨.conj x.val y.val, .conj x.property y.property⟩
  | e => .stop ⟨.expression, some (spanOf e)⟩
termination_by structural raw

theorem Reads.accepted {fs w raw x} (h : Reads fs w raw x) :
    (expression fs w raw).Yields ⟨x,h⟩ := by
  induction h with
  | lit => rw [expression]; exact .done
  | field found =>
    rw [expression]
    split
    · rename_i hit
      cases Option.some.inj (hit.symm.trans found)
      exact .done
    · rename_i miss
      simp [miss] at found
  | neg _ ih =>
    rw [expression]
    exact Rules.bind_iff.mpr ⟨_,ih,.done⟩
  | conj _ _ left right =>
    rw [expression]
    exact Rules.bind_iff.mpr ⟨_,left,Rules.bind_iff.mpr ⟨_,right,.done⟩⟩

/-- The resulting source meaning is independent of any contextual hint. -/
theorem Reads.unique {fs w v raw x y} (a : Reads fs w raw x) (b : Reads fs v raw y) :
    x = y := by
  have hx := Rules.ok_iff.mpr a.accepted
  have hy := Rules.ok_iff.mpr (b.changeExpected w).accepted
  exact congrArg Subtype.val (Result.ok.inj (hx.symm.trans hy))

/-- Initialization is closed by construction. No expression rule, including
    negation of a literal, can introduce an initializer. -/
def initialValue : Expr → Rules Bool
  | .mk (.bool b) _ => .done b
  | e => .stop ⟨.literalRequired, some (spanOf e)⟩

end F0029.B0
