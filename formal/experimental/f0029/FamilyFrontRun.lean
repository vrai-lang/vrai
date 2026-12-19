import Pipeline.Surface.Tr.Accept
import FamilyReaders

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem front_run {g m s info}
    (run : Check.checkModelInfo g m true false = .ok (info,s)) :
    Front.run g m = .ok s := by
  rw [Front.run,Check.checkModel,run]
  rfl

theorem no_bound {s : Check.St} (empty : s.effects = []) : boundOf s = .ok [] := by
  rw [boundOf,empty]
  rfl

theorem no_handles {s : Check.St} (empty : s.effects = [])
    (file : Pipeline.Surface.E Pipeline.Surface.File) (m : String) :
    disciplineOf s file m = .ok () := by
  rw [disciplineOf,no_bound empty]
  rfl

theorem accept_plain {g : Graph} {m entry info s t}
    (first : g.files.head? = some entry)
    (run : Check.checkModelInfo g m true false = .ok (info,s))
    (full : trFull s = .ok t)
    (empty : s.effects = []) : Tr.accept g m = .ok t :=
  accept_iff.mpr ⟨entry,s,first,front_run run,full,no_handles empty _ _⟩

run_cmd Induction.audit ``accept_plain
end F0029.Family.Decl
