import InstanceCollectionValues

/- Delete one outer insertion or update. Direct integer literals get
a different numeral. The corrupted terms still have the original type. -/
namespace F0029.Instance.Collection
open _root_.Surface TypedTLA
open Pipeline.Surface.Tr (Cx trDest)
set_option maxHeartbeats 1600000
set_option Elab.async false

def damage : TypedTLA.Expr → TypedTLA.Expr
  | .setInsert _ xs => xs
  | .mapUpdate m _ _ => m
  | .intLit n => .intLit (n+1)
  | e => e

theorem damage_typed {Φ Γ e t} (h : HasTypeM Φ Γ e t) : HasTypeM Φ Γ (damage e) t := by
  suffices HasTypeM Φ Γ e t → HasTypeM Φ Γ (damage e) t from this h
  induction h with
  | sub _ sub ih => intro; exact .sub (ih ‹_›) sub
  | intLit => intro; exact .intLit
  | setInsert _ tail => intro; exact tail
  | mapUpdate m _ _ => intro; exact m
  | _ => exact id

variable {s : Check.St} {d : Nat} {xs : List Schedule.Input}

def altered (r : Row s d) : Bool :=
  success (eval (damage r.expr)) && decide (eval (damage r.expr) ≠ eval r.expr)

theorem Batch.reject (b : Batch s d xs) (test : b.rows.all altered = true) :
    ∀ r ∈ b.rows, HasTypeM .empty (fun _ => none) (damage r.expr) (shape r.input.type) ∧
      success (eval (damage r.expr)) = true ∧
      ∀ {cx : Cx}, cx.st = s → cx.unit = 0 → ∀ f,
        (trDest (f+d+1) .empty (fun _ => none) cx r.input.type (shape r.input.type)
          r.input.value).map (fun term => eval term.e) ≠ .ok (eval (damage r.expr)) := by
  intro r hr
  obtain ⟨ok,ne⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp test r hr)
  refine ⟨damage_typed (r.code .empty (fun _ => none)).ok,ok,?_⟩
  intro cx same root f eq
  rw [r.run same root] at eq
  exact of_decide_eq_true ne (Except.ok.inj eq).symm

run_cmd Induction.audit ``Batch.reject
end F0029.Instance.Collection
