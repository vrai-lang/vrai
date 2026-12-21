import B1Scope
import B1Agreement

namespace B1

def accepts (g : Surface.Graph) (call : Scope.Invocation) (l : Layout) : Bool :=
  decide ((scope g call).map Reading.layout = some l) && agrees g call.model l

theorem accepts_sound {g c l} (ok : accepts g c l = true) :
    (∃ r, scope g c = some r ∧ r.layout = l) ∧ cross g c l = true ∧ Agreement g c.model l := by
  obtain ⟨read,sem⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr,eq⟩ := Option.map_eq_some_iff.mp (of_decide_eq_true read)
  obtain ⟨h,hh,_,hl,_⟩ := scope_header hr
  subst l
  exact ⟨⟨r,hr,rfl⟩,by simp [cross,hh,hl,sem],sound sem⟩

end B1
