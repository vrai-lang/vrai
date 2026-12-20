import FamilyFieldValues

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 550000
set_option Elab.async false

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {d : Nat} {ts : List TypedTLA.Ty}
variable {writes : List (Ident × Option SExpr)} {base : Option (Tm Φ Γ (Front.tupTy ts))}

def written (writes : List (Ident × Option SExpr)) (f : Check.Field) :=
  (writes.find? (·.1.text == f.name)).bind Prod.snd

/-- The elaborated destination determines the expression to translate.
This avoids a separate witness for each explicit field of each update. -/
theorem Values.found {f : Check.Field} {u j rest vs} {v : Tm Φ Γ u}
    (hit : (written writes f).isSome = true)
    (value : trDest d Φ Γ cx f.ty u ((written writes f).get hit) = .ok v)
    (tail : Values d cx ts writes base rest vs) :
    Values d cx ts writes base (((f,u),j) :: rest) (⟨u,v⟩ :: vs) := by
  obtain ⟨⟨i,e⟩,h,ok⟩ := Option.bind_eq_some_iff.mp (Option.some_get hit).symm
  exact .write (i := i) (by rw [h]; change e = _ at ok; rw [ok]) value tail

macro "fieldValues " r:ident : tactic => `(tactic| (
  repeat' first
    | exact Values.nil
    | refine Values.keep (by kernel_rfl) rfl rfl ?_
    | refine Values.found (by kernel_rfl) (destination $r (by kernel_rfl) (by kernel_rfl) rfl ?_) ?_))

run_cmd Induction.audit ``Values.found
end F0029.Family.Decl
