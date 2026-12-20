import InstanceScheduleOutput

/- Terms of closed constants, at any function and local environment. Keep
the translation budget separate from the checker's expression depth. -/
namespace F0029.Instance.Collection
open _root_.Surface Pipeline.Surface.Tr
open TypedTLA (FnTyEnv TyEnv)
open Family.Decl (slot)
open Schedule (Notes names types)
open Pipeline.Surface.Front (lay layDepth)
set_option maxHeartbeats 1800000
set_option Elab.async false

structure View (s : Check.St) (ws : Notes) : Prop where
  ordinary : s.atomBases = []
  reads : ∀ {cx : Cx}, cx.st = s → ∀ p, cx.tyAtRec 0 p = (types ws).lookup (slot p) ∧
    cx.resAtRec 0 p = (names ws).lookup (slot p) ∧ cx.wantAtRec 0 p = none

abbrev Code (t : Ty) := ∀ (Φ : FnTyEnv) (Γ : TyEnv), Tm Φ Γ t

structure Built (s : Check.St) (d : Nat) (e : SExpr) (t : Ty) where
  code : Code t
  run : ∀ {cx : Cx}, cx.st = s → cx.unit = 0 → ∀ f Φ Γ,
    trAt (f+d) Φ Γ cx t e = .ok (code Φ Γ)

variable {s : Check.St} {ws : Notes} {d : Nat} {p : Span} {cx : Cx} {t : Ty}

def layout (s : Check.St) (ws : Notes) (p : Span) :=
  ((types ws).lookup (slot p)).bind (lay s layDepth)

theorem View.typed (a : View s ws) (same : cx.st = s) (root : cx.unit = 0)
    (ok : layout s ws p = some t) : cx.tyAt p = .ok t := by
  unfold layout at ok
  cases h : (types ws).lookup (slot p) <;> simp [h] at ok
  simp only [Cx.tyAt,Cx.checkTy,root,(a.reads same p).1,h,Cx.lay,same,
    Bind.bind,Except.bind,pure,Except.pure,ok]

theorem View.zero (a : View s ws) (same : cx.st = s) (id : Nat) : cx.atomBase id = 0 := by
  unfold Cx.atomBase
  split <;> simp [same,a.ordinary]

def number {n : Int} (a : View s ws) (hit : (types ws).lookup (slot p) = some .int) :
    Built s (d+2) (.mk (.int n) p) .int where
  code := fun _ _ => Tm.intLit n
  run := by
    intro cx same root f Φ Γ
    have ty : cx.tyAtRec cx.unit p = some .int := root.symm ▸ ((a.reads same p).1.trans hit)
    have plain : cx.wantAtRec cx.unit p = none := by rw [root,(a.reads same p).2.2]
    have simple : tr (f+d+1) Φ Γ cx (.mk (.int n) p) = .ok ⟨.int,Tm.intLit n⟩ := by
      rw [tr,plain]
      simp only [bvAt,ty]
      rfl
    rw [← Nat.add_assoc,trAt,simple]
    rfl
    all_goals simp

def position (ws : Notes) (p : Span) : Nat × Nat :=
  match (names ws).lookup (slot p) with
  | some (.atom id i) => (id,i)
  | _ => (0,0)

def label {x : Ident} {sp : Span} (a : View s ws)
    (hit : (names ws).lookup (slot p) = some (.atom (position ws p).1 (position ws p).2))
    (_type : (types ws).lookup (slot sp) = some (.def_ (position ws p).1)) :
    Built s (d+3) (Family.Decl.localExpr x p sp) .atom where
  code := fun _ _ => Tm.atomLit (position ws p).2
  run := by
    intro cx same root f Φ Γ
    have res : cx.res p = .ok (.atom (position ws p).1 (position ws p).2) := by
      rw [Cx.res,root,(a.reads same p).2.1,hit]; rfl
    have plain : cx.wantAtRec cx.unit sp = none := by rw [root,(a.reads same sp).2.2]
    have path : trPath (f+d+1) Φ Γ cx p =
        .ok ⟨.atom,Tm.atomLit (position ws p).2⟩ := by
      rw [trPath,res]
      simp only [Bind.bind,Except.bind,a.zero same,Nat.zero_add]
      rfl
    rw [← Nat.add_assoc,trAt]
    simp only [Family.Decl.localExpr,tr,plain,path]
    rfl
    all_goals simp

run_cmd Induction.audit ``number
run_cmd Induction.audit ``label
end F0029.Instance.Collection
