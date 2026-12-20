import FamilyPreparedDispatch
import FamilyLogic
import FamilyWrites

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

open TypedTLA

variable {cx : Cx} {xs : List Ident} {Γ : TyEnv} {d : Nat}

def rmMap (v : Γ "self" = some recordShape) : Tm .empty Γ mapShape :=
  Tm.fst (variableAt v)
def phase (v : Γ "self" = some recordShape) : Tm .empty Γ tmShape :=
  Tm.fst (Tm.snd (variableAt v))
def ballots (v : Γ "self" = some recordShape) : Tm .empty Γ (.set .atom) :=
  Tm.fst (Tm.snd (Tm.snd (variableAt v)))
def messages (v : Γ "self" = some recordShape) : Tm .empty Γ (.set msgShape) :=
  Tm.snd (Tm.snd (Tm.snd (variableAt v)))

theorem readColumn {x : Ident} {p q i τ} {u : Tm .empty Γ τ}
    (r : Ready cx xs) (v : Γ "self" = some recordShape)
    (ty : (annotations xs).ty (slot p) = some (.def_ stateId))
    (idx : stateFields.findIdx? (·.name == x.text) = some i)
    (self : cx.self = some "self")
    (field : Tm.field columns i (variableAt v) = .ok ⟨τ,u⟩) :
    Family.Decl.Term cx (d+3) (.mk (.field (.mk .selfValue p) x) q) u := by
  refine field_term r ty (declFields xs) (visibleState xs) (layoutFields r) idx ?_ field
  exact (self_term (Φ := .empty) (p := p) (d := d) r self v).expect rfl

macro "columnAt " r:ident v:ident i:num : tactic => `(tactic|
  exact readColumn (i := $i) $r $v (by kernel_rfl) (by kernel_rfl) rfl rfl)

/-- The certificate for a composite expression is built from its operator tree.
All lookup, projection and constructor choices are checked against the export. -/
macro "recordExpr " r:ident v:ident : tactic => `(tactic| (
  repeat' first
    | refine and_term $r ?_ ?_ ?_
    | refine or_term $r ?_ ?_ ?_
    | refine not_term $r ?_
    | refine equal_term $r ?_ rfl ?_ ?_
    | refine different_term $r ?_ rfl ?_ ?_
    | refine member_term $r ?_ rfl ?_ ?_
    | refine union_term $r ?_ rfl ?_ ?_
    | refine index_term $r ?_ ?_
    | refine write_term (i := cAtom) (j := cTag) $r (by kernel_rfl) (by kernel_rfl)
        (by kernel_rfl) rfl ?_ ?_ ?_
    | refine singleton_term $r (by kernel_rfl) (voteLayout _) rfl ?_
    | refine singleton_term $r (by kernel_rfl) (messagesLayout _) rfl ?_
    | exact Binary.mk (noBits $r (by kernel_rfl)) (noBits $r (by kernel_rfl))
    | columnAt $r $v 0
    | columnAt $r $v 1
    | columnAt $r $v 2
    | columnAt $r $v 3
    | exact local_term $r (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    | exact voteTerm $r (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    | exact doneTerm $r (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    | exact tag_value (i := 0) $r (by kernel_rfl) (tmTypes ($r).tables) rfl
    | exact tag_value (i := 1) $r (by kernel_rfl) (msgTypes ($r).tables) rfl
    | exact tag_value (i := 2) $r (by kernel_rfl) (msgTypes ($r).tables) rfl
    | exact four_tag (i := 0) $r (by kernel_rfl) (declTags _) (by kernel_rfl) rfl
    | exact four_tag (i := 1) $r (by kernel_rfl) (declTags _) (by kernel_rfl) rfl
    | exact four_tag (i := 2) $r (by kernel_rfl) (declTags _) (by kernel_rfl) rfl
    | exact four_tag (i := 3) $r (by kernel_rfl) (declTags _) (by kernel_rfl) rfl))

#print axioms readColumn
run_cmd audit ``readColumn
end F0029.Induction.Run
