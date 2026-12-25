import B0Admission
import ModelCheck

/-! Independent positions become typed paths through the right-associated
    state. The singleton representation is the Boolean itself. -/
namespace F0029.B0
open Surface Machine

def shape : Nat → Shape
  | 0 | 1 => .bool
  | n+2 => .pair .bool (shape (n+1))

def selectColumn (root : Machine.Term) : Nat → Nat → Machine.Term
  | 0, _ | 1, _ => root
  | _+2, 0 => .left root
  | n+2, i+1 => selectColumn (.right root) (n+1) i

theorem project_get (fs : List Ident) (nd : (fs.map Ident.text).Nodup)
    (i : Fin fs.length) (root : Machine.Term) :
    project (fs.get i).text root (fs.map Ident.text) =
      some (selectColumn root fs.length i.val) := by
  induction fs generalizing root with
  | nil => exact Fin.elim0 i
  | cons a as ih =>
    cases as with
    | nil =>
      simp [project,selectColumn]
    | cons b bs =>
      simp only [List.map_cons,List.nodup_cons] at nd
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [project,selectColumn]
      · have ne : ((b :: bs).get j).text ≠ a.text := by
          intro eq
          apply nd.1
          rw [← eq]
          exact List.mem_map_of_mem (List.get_mem _ _)
        have step := ih (List.nodup_cons.mpr nd.2) j (.right root)
        simp only [List.get_eq_getElem] at ne
        simpa [project,selectColumn,ne] using step

def columnValue {n i} {Γ : Context} {root : Machine.Term} (lt : i < n)
    (v : Machine.Value Γ root (shape n)) : Machine.Value Γ (selectColumn root n i) .bool :=
  match n, i with
  | 0, _ => False.elim (Nat.not_lt_zero _ lt)
  | 1, _ => v
  | _+2, 0 => .left v
  | k+2, j+1 => columnValue (n := k+1) (i := j) (Nat.lt_of_succ_lt_succ lt) (.right v)

def literalValue (Γ : Context) (s : Span) (b : Bool) :
    Machine.Value Γ (.piece (.inline (.mk (.bool b) s))) .bool :=
  .piece (.raw (t := .scalar .bool) rfl rfl (.bool b (.inl rfl)))

def receiver (n : Nat) :
    Machine.Value (Context.receiver (shape n)) (.name "self") (shape n) :=
  match n with
  | 0 | 1 => .piece (.raw (t := .scalar .bool) rfl rfl
      (.localVar ⟨"self",default⟩ .bool rfl (.inl rfl)))
  | _+2 => .piece (.ref "self" rfl)

def columns (fs : List Ident) := fs.map fun f => (f.text,Shape.bool)

structure LayoutFor (fs : List Ident) (l : Layout) : Prop where
  fields : l.fields = fs.map Ident.text
  types : l.columns = columns fs
  outer : l.outer = none
  distinct : (fs.map Ident.text).Nodup

theorem LayoutFor.lookup {fs l} (h : LayoutFor fs l) {x} (mem : x ∈ fs.map Ident.text) :
    l.columns.lookup x = some .bool := by
  rw [h.types]
  clear h
  induction fs with
  | nil => contradiction
  | cons a as ih =>
    by_cases e : x = a.text
    · simp [columns,e]
    · simp only [List.map_cons,List.mem_cons,e,false_or] at mem
      simpa [columns,List.lookup,beq_eq_false_iff_ne.mpr e] using ih mem

end F0029.B0
