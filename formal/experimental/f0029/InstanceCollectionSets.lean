import InstanceCollectionTerms

namespace F0029.Instance.Collection
open _root_.Surface Pipeline.Surface.Tr
open Schedule (Notes)
set_option maxHeartbeats 1600000
set_option Elab.async false

variable {s : Check.St} {ws : Notes} {p : Span} {d : Nat}
  {t : Ty} {e : SExpr} {xs : List SExpr}

structure Elements (s : Check.St) (d : Nat) (xs : List SExpr) (t : Ty) where
  terms : ∀ Φ Γ, List (Tm Φ Γ t)
  run : ∀ {cx : Cx}, cx.st = s → cx.unit = 0 → ∀ f Φ Γ,
    trListAt (f+d) Φ Γ cx t xs = .ok (terms Φ Γ)

def nil : Elements s (d+1) [] t where
  terms := fun _ _ => []
  run := by
    intro cx _ _ f Φ Γ
    rw [← Nat.add_assoc,trListAt]
    rfl

def cons (x : Built s d e t) (tail : Elements s d xs t) : Elements s (d+1) (e :: xs) t where
  terms := fun Φ Γ => x.code Φ Γ :: tail.terms Φ Γ
  run := by
    intro cx same root f Φ Γ
    rw [← Nat.add_assoc,trListAt,x.run same root,tail.run same root]
    rfl

def fixed : Ty → Bool
  | .bv .. => true
  | _ => false

def set (a : View s ws) (ok : layout s ws p = some (.set t))
    (plain : fixed t = false) (items : Elements s d xs t) :
    Built s (d+2) (.mk (.set xs) p) (.set t) where
  code := fun Φ Γ => setLit t (items.terms Φ Γ)
  run := by
    intro cx same root f Φ Γ
    have simple : tr (f+d+1) Φ Γ cx (.mk (.set xs) p) =
        .ok ⟨.set t,setLit t (items.terms Φ Γ)⟩ := by
      have no : cx.wantAtRec cx.unit p = none := by rw [root,(a.reads same p).2.2]
      rw [tr,no]
      simp only [a.typed same root ok,Bind.bind,Except.bind,items.run same root]
      rfl
    rw [← Nat.add_assoc,trAt,simple]
    · simp [STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind]
      rfl
    all_goals simp
    intro _ _ eq
    rw [eq] at plain
    contradiction

run_cmd Induction.audit ``cons
run_cmd Induction.audit ``set
end F0029.Instance.Collection
