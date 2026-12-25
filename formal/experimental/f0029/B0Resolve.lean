import B0Projection

namespace F0029.B0
open Surface Machine

def expected : Expected → Option Shape
  | .boolean => some .bool
  | .unspecified => none

/-- Keep the entire expression tree, with actual literal sites and canonical
    paths for receiver projections. No checker predicate occurs in this relation. -/
inductive Represents : Term n → Machine.Term → Prop where
  | lit (s : Span) : Represents (.lit b) (.piece (.inline (.mk (.bool b) s)))
  | read (i : Fin n) : Represents (.read i) (selectColumn (.name "self") n i.val)
  | neg : Represents x a → Represents (.neg x) (.negate a)
  | conj : Represents x a → Represents y b → Represents (.conj x y) (.conj a b)

theorem Represents.value {x : Term n} (h : Represents x a) :
    Nonempty (Machine.Predicate (shape n) a) := by
  induction h with
  | lit => exact ⟨literalValue _ _ _⟩
  | read i => exact ⟨columnValue i.isLt (receiver n)⟩
  | neg _ ih => exact ih.elim fun v => ⟨.negate v⟩
  | conj _ _ l r => exact l.elim fun a => r.elim fun b => ⟨.conj a b⟩

variable {fs : List Ident} {l : Layout} {w : Expected} {e : Expr} {x : Term fs.length}

theorem Reads.hint (h : Reads fs w e x) (hl : LayoutFor fs l) :
    operandHint l e = expected (sibling e) := by
  cases h with
  | lit | neg | conj => rfl
  | @field i _ _ _ f pos =>
    have key := hl.lookup (List.mem_map_of_mem (f := Ident.text) (fs.get_mem i))
    rw [position_name pos] at key
    simp only [operandHint,Machine.hint,key,sibling,expected]

set_option maxHeartbeats 1600000 in
theorem Reads.resolve (h : Reads fs w e x) (hl : LayoutFor fs l) {k : Nat}
    (room : x.depth 1 ≤ k) :
    ∃ a, visit k l true [] (expected w) e = some a ∧ Represents x a := by
  induction h generalizing k with
  | @lit w b s =>
    cases k with
    | zero => simp [Term.depth] at room
    | succ k => exact ⟨_,by cases w <;> rfl,.lit s⟩
  | @field i w r s f pos =>
    cases k with
    | zero => simp [Term.depth] at room
    | succ k =>
      have key := hl.lookup (List.mem_map_of_mem (f := Ident.text) (fs.get_mem i))
      have p := project_get fs hl.distinct i (.name "self")
      rw [position_name pos] at key p
      refine ⟨_,?_,.read i⟩
      cases w <;> simp [visit,expected,hl.outer,hl.fields,p,key,readStored,guard]
  | @neg a x w s _ ih =>
    cases k with
    | zero => simp [Term.depth] at room
    | succ k =>
      obtain ⟨t,ht,rel⟩ := ih (Nat.le_of_succ_le_succ room)
      refine ⟨_,?_,.neg rel⟩
      cases w <;> simp [visit,expected] at ht ⊢ <;> simp [ht]
  | @conj b a x y w s left right ihl ihr =>
    cases k with
    | zero => simp [Term.depth] at room
    | succ k =>
      have depth : max (x.depth 1) (y.depth 1) ≤ k := Nat.le_of_succ_le_succ room
      obtain ⟨t,ht,rel⟩ := ihl (Nat.max_le.mp depth).1
      obtain ⟨u,hu,rel'⟩ := ihr (Nat.max_le.mp depth).2
      refine ⟨_,?_,.conj rel rel'⟩
      rw [← right.hint hl] at ht
      rw [← left.hint hl] at hu
      cases w <;> simp [visit,expected,ht,hu]

end F0029.B0
