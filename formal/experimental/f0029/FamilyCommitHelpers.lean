import FamilyCommitWrites
import FamilyHelper

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

open TypedTLA

def readAt {Γ : TyEnv} {x} (v : Γ "self" = some mapShape) (k : Γ x = some .atom) :=
  Tm.mapIdx (variableAt (Φ := .empty) v) (variableAt k)

def prepTest := Tm.eq (readAt prepSelf prepParam) working
def prepAction := Ta.req prepTest (Ta.ret ((saving prepSelf prepParam prepared).cast mapState))

local macro "plainBinary" r:ident : tactic => `(tactic|
  exact Binary.mk (noBits $r (by kernel_rfl)) (noBits $r (by kernel_rfl)))

local macro "readStatus" r:ident self:ident arg:ident : tactic => `(tactic| (
  unfold readAt
  refine index_term $r ?_ ?_
  · exact getMap $r (by kernel_rfl) (by kernel_rfl) rfl $self
  · exact local_term $r (by kernel_rfl) (by kernel_rfl) $arg))

local macro "statusTag" r:ident i:num : tactic => `(tactic|
  exact four_tag (i := $i) $r (by kernel_rfl) (declTags _) (by kernel_rfl) rfl)

variable {s : Check.St} {xs : List Ident}

theorem prepareTranslated (r : Ready (prepCx s) xs) :
    BlockAct (prepCx s) 989 prep.body prepAction := by
  refine guarded_return (d := 986) mapState ?_ (prepValue r)
  refine Term.expect rfl ?_
  unfold prepTest
  refine equal_term r ?_ rfl ?_ ?_
  · plainBinary r
  · readStatus r prepSelf prepParam
  · statusTag r 0

def helperName? (g : Guarded) : Option Ident := do
  let .mk (.binary .and _ (.mk (.method _ m []) _)) _ := g.guard | none
  return m

def canRef := {syntaxHeader.next with member := (helperName? commitArm).get (by kernel_rfl)}
def noneRef := {syntaxHeader.next with member := (helperName? abortArm).get (by kernel_rfl)}
def canFn := ((source methods canRef).get (by kernel_rfl)).2
def noneFn := ((source methods noneRef).get (by kernel_rfl)).2

def universal? (f : _root_.Surface.FnItem) : Option (Ident × SExpr × SExpr) := do
  let .mk [] e _ := f.body | none
  let .mk (.quant .all [.mk (.mk (.path ⟨[x],_⟩) _) _ _] (.mk [] b _)) _ := e | none
  return (x,e,b)

def canParts := (universal? canFn).get (by kernel_rfl)
def canCx (s : Check.St) := helperCx (decideCx s) (key canRef) "self"
def canInner (s : Check.St) :=
  ((canCx s).quantVar canParts.1.text).bind canParts.1.text
def canVar := key canRef ++ "." ++ canParts.1.text
def canEnv := decideEnv.extend canVar .atom
theorem canSelf : canEnv "self" = some mapShape := by kernel_rfl
theorem canParam : canEnv canVar = some .atom := by kernel_rfl
def canRead := readAt canSelf canParam
def canBody := Tm.or (Tm.eq canRead prepared) (Tm.eq canRead committed)
def canTest (n : Nat) := Tm.forallIn canVar (actorSet n) canBody

theorem canRow (r : Ready (canInner s) xs) :
    Family.Decl.Term (canInner s) 970 canParts.2.2 canBody := by
  unfold canBody canRead
  refine or_term r ?_ ?_ ?_
  · plainBinary r
  · refine equal_term r ?_ rfl ?_ ?_
    · plainBinary r
    · readStatus r canSelf canParam
    · statusTag r 1
  refine equal_term r ?_ rfl ?_ ?_
  · plainBinary r
  · readStatus r canSelf canParam
  · statusTag r 2

theorem canAll {n} (r : Ready (canCx s) (labels n)) :
    Family.Decl.Term (canCx s) 975 canParts.2.1 (canTest n) := by
  unfold canTest
  refine all_term r (declared_atoms _) (by simp [labels]) (by kernel_rfl) ?_
  exact canRow (s := s) (xs := labels n) ⟨rfl,r.plain,r.book,r.tables⟩

def noneParts := (universal? noneFn).get (by kernel_rfl)
def noneCx (s : Check.St) := helperCx (decideCx s) (key noneRef) "self"
def noneInner (s : Check.St) :=
  ((noneCx s).quantVar noneParts.1.text).bind noneParts.1.text
def noneVar := key noneRef ++ "." ++ noneParts.1.text
def noneEnv := decideEnv.extend noneVar .atom
theorem noneSelf : noneEnv "self" = some mapShape := by kernel_rfl
theorem noneParam : noneEnv noneVar = some .atom := by kernel_rfl
def noneRead := readAt noneSelf noneParam
def noneBody := Tm.not (Tm.eq noneRead committed)
def noneTest (n : Nat) := Tm.forallIn noneVar (actorSet n) noneBody

theorem noneRow (r : Ready (noneInner s) xs) :
    Family.Decl.Term (noneInner s) 970 noneParts.2.2 noneBody := by
  unfold noneBody noneRead
  refine different_term r ?_ rfl ?_ ?_
  · plainBinary r
  · readStatus r noneSelf noneParam
  · statusTag r 2

theorem noneAll {n} (r : Ready (noneCx s) (labels n)) :
    Family.Decl.Term (noneCx s) 975 noneParts.2.1 (noneTest n) := by
  unfold noneTest
  refine all_term r (declared_atoms _) (by simp [labels]) (by kernel_rfl) ?_
  exact noneRow (s := s) (xs := labels n) ⟨rfl,r.plain,r.book,r.tables⟩

#print axioms prepareTranslated
run_cmd audit ``prepareTranslated
#print axioms canAll
run_cmd audit ``canAll
#print axioms noneAll
run_cmd audit ``noneAll
end F0029.Induction.Run
