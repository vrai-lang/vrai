import DerivedGoals
import FamilyPlainRanges

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 580000
set_option Elab.async false


def generatedTm : Option TestTerm := none
def rangeCx (s : Check.St) : Cx := {st := s,unit := 0,fn := "type_ok"}

variable {cx : Cx} {xs : List Ident} {d i : Nat}

theorem visibleType (r : Ready cx xs) (i : Nat) : cx.st.opaqueTys.contains i = false := by
  rw [r.tables.opaqueEq]
  unfold declared
  rw [Methods.frame,(typedAt _).frame]
  rfl

theorem nullaryRange (r : Ready cx xs)
    (hit : (populatedTypes xs).types[i]? = some ⟨(tagsOf i).1,.variant (tagsOf i).2⟩)
    (empty : (tagsOf i).2.all (fun k => k.fields.isEmpty) = true) :
    NoRange cx 0 (d+1) (.def_ i) := by
  refine plain_variant (visibleType r i) (name := (tagsOf i).1) (cs := (tagsOf i).2)
    ?_ (payloadLayout r hit empty) ?_
  · rw [r.tables.types]
    unfold declared
    rw [Methods.frame]
    exact hit
  · intro k mem
    have eq := List.isEmpty_iff.mp (List.all_eq_true.mp empty k mem)
    rw [eq]
    exact ⟨⟨[],rfl⟩,List.forall_mem_nil _⟩

theorem carrierRange (r : Ready cx xs) (eq : i = carrierId) :
    NoRange cx 0 (d+1) (.def_ i) := by
  subst i
  have h := declared_atoms xs
  rw [← r.tables.types] at h
  exact atom_range (visibleType r _) h

elab "fields%" : term => return Lean.toExpr (stateFields.map (·.ty))
def fieldTypes : List Check.Ty := fields%

theorem noRangeAt {s : Check.St} (r : Ready (rangeCx s) xs)
    (unit : s.typeUnits[stateId]? = some 0) :
    NoRange (rangeCx s) 0 400 (.def_ stateId) := by
  have h := declFields xs
  rw [← r.tables.types] at h
  refine plain_record (visibleType r _) h unit (ts := columns) ?_ ?_
  · rw [show (stateFields.map (·.ty)).mapM (rangeCx s).lay =
        stateFields.mapM (fun fd => (rangeCx s).lay fd.ty) by kernel_rfl]
    exact layoutFields r
  · rw [show stateFields.map (·.ty) = fieldTypes by kernel_rfl]
    simp only [fieldTypes,List.forall_mem_cons]
    repeat' first
      | exact List.forall_mem_nil _
      | apply And.intro
      | apply map_range (same_layout r.tables (fieldLayout _ _)) (same_layout r.tables (fieldLayout _ _))
      | apply set_range (same_layout r.tables (fieldLayout _ _))
      | (apply carrierRange r; readLeaf)
      | exact nullaryRange r (by kernel_rfl) (by kernel_rfl)
      | readLeaf

theorem rangeTranslation (xs : List Ident) (last : Log)
    (unit : (resultAt xs last).typeUnits[stateId]? = some 0)
    (book : entriesAt (resultAt xs last) = annotations xs) :
    typeOkOf (resultAt xs last) (.def_ stateId) stateShape 0 = .ok generatedTm := by
  have r : Ready (rangeCx (resultAt xs last)) xs :=
    ⟨rfl,ordinaryAt _ _,book,tablesFor _ _⟩
  have no := noRangeAt r unit (fun _ => Tm.var "self")
  simp only [typeOkOf]
  unfold rangeCx at no
  rw [no]
  rfl

#print axioms rangeTranslation
run_cmd audit ``rangeTranslation
#print axioms noRangeAt
run_cmd audit ``noRangeAt
end F0029.Induction.Run
