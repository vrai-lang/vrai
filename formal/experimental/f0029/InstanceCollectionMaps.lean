import InstanceCollectionTerms

/- Restrict the direct map rule to distinct atom keys. The guard in
trEntries is discharged against the actual partially translated term. -/
namespace F0029.Instance.Collection
open _root_.Surface Pipeline.Surface.Tr
open Schedule (Notes)
set_option maxHeartbeats 1800000
set_option Elab.async false

def distinctFrom (i : Nat) : TypedTLA.Expr → Bool
  | .mapEmpty => true
  | .mapUpdate m (.atomLit j) _ => j != i && distinctFrom i m
  | _ => false

abbrev Acc (t : Ty) := Code (.map .atom t)
def start (t : Ty) : Acc t := fun _ _ => Tm.mapEmpty .atom t
def push {t : Ty} (m : Acc t) (k : Code .atom) (v : Code t) : Acc t :=
  fun Φ Γ => Tm.mapUpdate (m Φ Γ) (k Φ Γ) (v Φ Γ)

structure Entries (s : Check.St) (d : Nat) (xs : List (SExpr × SExpr)) (t : Ty) (m : Acc t) where
  terms : Acc t
  run : ∀ {cx : Cx}, cx.st = s → cx.unit = 0 → ∀ f Φ Γ,
    trEntries (f+d) Φ Γ cx .atom t xs (m Φ Γ) = .ok (terms Φ Γ)

variable {s : Check.St} {ws : Notes} {p : Span} {d : Nat} {t : Ty}
  {k v : SExpr} {xs : List (SExpr × SExpr)} {m : Acc t}

def endMap : Entries s (d+1) [] t m where
  terms := m
  run := by
    intro cx _ _ f Φ Γ
    rw [← Nat.add_assoc,trEntries]
    rfl

def unused (k : TypedTLA.Expr) (m : TypedTLA.Expr) : Bool :=
  match k with
  | .atomLit i => distinctFrom i m
  | _ => false

private theorem pass {α β : Type} {x : α} {k : α → E β} :
    (Except.ok x >>= k) = k x := rfl

def entry (key : Built s d k .atom) (value : Built s d v t)
    (fresh : ∀ Φ Γ, unused (key.code Φ Γ).e (m Φ Γ).e = true)
    (tail : Entries s d xs t (push m key.code value.code)) :
    Entries s (d+1) ((k,v)::xs) t m where
  terms := tail.terms
  run := by
    intro cx same root f Φ Γ
    rw [← Nat.add_assoc,trEntries,key.run same root,pass]
    dsimp only
    rw [ite_eq_left]
    · rw [value.run same root,pass,pure_bind]
      exact tail.run same root f Φ Γ
    · specialize fresh Φ Γ
      generalize (key.code Φ Γ).e = e at fresh ⊢
      generalize (m Φ Γ).e = acc at fresh ⊢
      cases e <;> try contradiction
      rename_i i
      change distinctFrom i acc = true at fresh
      induction acc using distinctFrom.induct with
      | case1 => rfl
      | case2 m j v ih =>
        rw [distinctFrom] at fresh
        obtain ⟨ne,rest⟩ := Bool.and_eq_true_iff.mp fresh
        exact Bool.and_eq_true_iff.mpr ⟨ne,ih rest⟩
      | case3 => simp_all [distinctFrom]

def map (a : View s ws) (ok : layout s ws p = some (.map .atom t))
    (items : Entries s d xs t (start t)) :
    Built s (d+2) (.mk (.map xs) p) (.map .atom t) where
  code := items.terms
  run := by
    intro cx same root f Φ Γ
    have simple : tr (f+d+1) Φ Γ cx (.mk (.map xs) p) =
        .ok ⟨.map .atom t,items.terms Φ Γ⟩ := by
      have no : cx.wantAtRec cx.unit p = none := by rw [root,(a.reads same p).2.2]
      have run : trEntries (f+d) Φ Γ cx .atom t xs (Tm.mapEmpty .atom t) =
          .ok (items.terms Φ Γ) := items.run same root f Φ Γ
      rw [tr,no]
      simp only [a.typed same root ok,Bind.bind,Except.bind,run]
      rfl
    rw [← Nat.add_assoc,trAt,simple]
    · simp [STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind]
      rfl
    all_goals simp

run_cmd Induction.audit ``entry
run_cmd Induction.audit ``map
end F0029.Instance.Collection
