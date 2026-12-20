import FamilyBehavior

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check Pipeline.Surface

def entriesAt (s : St) : Notes := ⟨s.tyAt.get?,s.resAt.get?,s.patTy.get?⟩

def refer (a : Notes) (p : Frame.Ref) := a.use p.pathSpan (.fn (key p))

theorem write_ref (s : St) (p : Frame.Ref) :
    entriesAt (recordRef s p) = refer (entriesAt s) p := by
  simp [entriesAt,recordRef,refer,Notes.use,funext_iff,writeAt,slot,site,
    Std.HashMap.getElem?_insert]

theorem write_refs (s : St) (rs : List Frame.Ref) :
    entriesAt (rs.foldl recordRef s) = rs.foldl refer (entriesAt s) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => rw [List.foldl_cons,ih,write_ref,List.foldl_cons]

theorem lowered_notes (t : St) (l : Log) (h : Frame.Header) (id : Nat) :
    entriesAt (clearEffects (lowered id (putLog t l) h.init h.next h.invs)) =
      (refs h).foldl refer (notes l) := by
  change entriesAt (h.invs.foldl recordRef _) = _
  rw [write_refs]
  change h.invs.foldl refer (entriesAt (actions (putLog t l) h.init h.next)) = _
  rw [actions,write_ref,write_ref]
  rfl

structure Ordinary (s : St) : Prop where
  ty : s.monoTy = {}
  res : s.monoRes = {}
  pat : s.monoPat = {}
  want : s.monoWant = {}
  noWant : s.wantAt = {}
  bases : s.atomBases = []

theorem Ordinary.record {s : St} (a : Ordinary s) (r : Frame.Ref) :
    Ordinary (recordRef s r) := ⟨a.ty,a.res,a.pat,a.want,a.noWant,a.bases⟩

theorem Ordinary.lower {s : St} (a : Ordinary s) (l : Log) (i n : Frame.Ref)
    (rs : List Frame.Ref) (id : Nat) :
    Ordinary (clearEffects (lowered id (putLog s l) i n rs)) := by
  have fold (t : St) (b : Ordinary t) : Ordinary (clearEffects (rs.foldl recordRef t)) := by
    induction rs generalizing t with
    | nil => exact ⟨b.ty,b.res,b.pat,b.want,b.noWant,b.bases⟩
    | cons p ps ih => exact ih _ (b.record p)
  have start : Ordinary (putLog s l) := ⟨a.ty,a.res,a.pat,a.want,a.noWant,a.bases⟩
  have b := (start.record i).record n
  exact fold _ ⟨b.ty,b.res,b.pat,b.want,b.noWant,b.bases⟩

theorem ordinary_reads {cx : Tr.Cx} {a : Notes} (plain : Ordinary cx.st)
    (ann : entriesAt cx.st = a) (p : Span) :
    cx.tyAtRec 0 p = a.ty (slot p) ∧ cx.resAtRec 0 p = a.res (slot p) ∧
    cx.patTyRec 0 p = a.pat (slot p) ∧ cx.wantAtRec 0 p = none := by
  subst a
  simp [Tr.Cx.tyAtRec,Tr.Cx.resAtRec,Tr.Cx.patTyRec,Tr.Cx.wantAtRec,plain.ty,
    plain.res,plain.pat,plain.want,plain.noWant,entriesAt,slot]

run_cmd Induction.audit ``lowered_notes
run_cmd Induction.audit ``ordinary_reads
end F0029.Family.Decl
