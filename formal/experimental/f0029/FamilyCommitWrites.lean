import FamilyCommitDispatch

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

open TypedTLA

abbrev Ready (cx : Cx) (xs : List Ident) :=
  Recorded cx (declared xs) (annotations xs)

variable {cx : Cx} {xs : List Ident} {Γ : TyEnv} {d : Nat}

theorem getMap {x : Ident} {p q} (r : Ready cx xs)
    (ty : (annotations xs).ty (slot p) = some (.def_ stateId))
    (idx : stateFields.findIdx? (·.name == x.text) = some 0)
    (self : cx.self = some "self") (v : Γ "self" = some mapShape) :
    Family.Decl.Term cx (d+3) (.mk (.field (.mk .selfValue p) x) q)
      (variableAt (Φ := .empty) v) := by
  refine field_term (v := variableAt v) r ty (declFields xs) (visibleState xs) (startLayout r) idx ?_ ?_
  · exact (self_term (Φ := .empty) (p := p) (d := d) r self v).expect rfl
  · rfl

theorem prepSelf : prepEnv "self" = some mapShape := by kernel_rfl
theorem prepParam : prepEnv prepVar = some .atom := by kernel_rfl
theorem decideSelf : decideEnv "self" = some mapShape := by kernel_rfl
theorem decideParam : decideEnv decideVar = some .atom := by kernel_rfl

def writeExpr (g : Guarded) : Option (Ident × SExpr) := do
  let .mk (.struct _ _ [(x,some e)] _) _ := g.value | none
  return (x,e)

def prepWrite := (writeExpr prep).get (by kernel_rfl)
def commitWrite := (writeExpr commitArm).get (by kernel_rfl)
def abortWrite := (writeExpr abortArm).get (by kernel_rfl)

def saving {x} (v : Γ "self" = some mapShape) (k : Γ x = some .atom)
    (tag : Tm .empty Γ tagTy) :=
  Tm.mapUpdate (variableAt v) (variableAt k) tag

local macro "translateWrite" r:ident self:ident arg:ident field:ident i:num : tactic => `(tactic| (
  unfold saving
  refine update_single $r (by kernel_rfl) ((layoutAt xs).trans (by kernel_rfl)) (declFields xs)
    (startLayout $r) rfl $self rfl ?_
  refine write_single (f := firstSlot) (i := ($field).1) (l := ($field).2) _
    (by kernel_rfl) (by kernel_rfl) ?_
  refine destination $r (by kernel_rfl) (by kernel_rfl) rfl ?_
  refine write_term (i := cAtom) (j := cTag) $r (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    rfl ?_ ?_ ?_
  · exact getMap $r (by kernel_rfl) (by kernel_rfl) rfl $self
  · exact local_term $r (by kernel_rfl) (by kernel_rfl) $arg
  · exact four_tag (i := $i) $r (by kernel_rfl) (declTags _) (by kernel_rfl) rfl))

theorem prepValue {s} (r : Ready (prepCx s) xs) :
    Family.Decl.Term (prepCx s) 986 prep.value
      (saving prepSelf prepParam prepared) := by
  translateWrite r prepSelf prepParam prepWrite 1

theorem commitValue {s} (r : Ready (decideCx s) xs) :
    Family.Decl.Term (decideCx s) 982 commitArm.value
      (saving decideSelf decideParam committed) := by
  translateWrite r decideSelf decideParam commitWrite 2

theorem abortValue {s} (r : Ready (decideCx s) xs) :
    Family.Decl.Term (decideCx s) 982 abortArm.value
      (saving decideSelf decideParam aborted) := by
  translateWrite r decideSelf decideParam abortWrite 3

#print axioms prepValue
run_cmd audit ``prepValue
#print axioms commitValue
run_cmd audit ``commitValue
#print axioms abortValue
run_cmd audit ``abortValue
end F0029.Induction.Run
