import InstanceScheduleNotes

/- A set visits indexed expressions. A map visits each key before its
value. With an expected collection type, both loops keep their initial
types and never infer from a different element. -/
namespace F0029.Instance.Schedule
open _root_.Surface _root_.Surface.Check Family.Decl
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev Reads (α : Type) := α → Notes → Notes → Prop
inductive Visits {α : Type} (r : Reads α) : Notes → List α → Notes → Prop where
  | nil (ws) : Visits r ws [] ws
  | cons {x xs a b c} : r x a b → Visits r b xs c → Visits r a (x :: xs) c

structure Rows {α : Type} (r : Reads α) (ws : Notes) (xs : List α) where
  after : Notes
  steps : Visits r ws xs after

def empty {α : Type} {r : Reads α} {ws} : Rows r ws [] := ⟨ws,.nil _⟩

private theorem loop {α β γ δ : Type} {r : Reads β} {ws us : Notes} {s : St}
    {xs : List α} (read : α → β)
    (act : α → γ → Check.M (ForInStep γ)) (state : δ → γ)
    (one : ∀ x l u a, r (read x) l u →
      ∃ b, (act x (state a)).run (startAt s l) = .ok (.yield (state b),startAt s u))
    (steps : Visits r ws (xs.map read) us) (a : δ) :
    ∃ b, (forIn xs (state a) act).run (startAt s ws) = .ok (state b,startAt s us) := by
  induction xs generalizing ws a with
  | nil => cases steps; exact ⟨a,rfl⟩
  | cons x xs ih =>
    cases steps with
    | cons h rest =>
      obtain ⟨b,step⟩ := one _ _ _ a h
      rw [List.forIn_cons,StateT.run_bind,step,Replay.ok_bind]
      exact ih rest b

private def item (s : St) (d : Nat) (t : Ty) : Reads Expr :=
  fun e a b => ∃ v, (exprAt d e (some t)).run (startAt s a) = .ok (v,startAt s b)

private def pair (s : St) (d : Nat) (k t : Ty) : Reads (Expr × Expr) :=
  fun p a b => ∃ m, item s d k p.1 a m ∧ item s d t p.2 m b

variable {s : St} {ws : Notes} {d : Nat} {t k : Ty} {e v : Expr} {sp : Span}
  {xs : List Expr} {ps : List (Expr × Expr)} {gs : List Group} {rs : List Constants.Row}

def element (x : Value s ws d e t) (tail : Rows (item s d t) x.after xs) :
    Rows (item s d t) ws (e :: xs) :=
  ⟨tail.after,.cons ⟨x.result,x.run⟩ tail.steps⟩

def entry (x : Value s ws d e k) (y : Value s x.after d v t)
    (tail : Rows (pair s d k t) y.after ps) : Rows (pair s d k t) ws ((e,v) :: ps) :=
  ⟨tail.after,.cons ⟨_,⟨_,x.run⟩,⟨_,y.run⟩⟩ tail.steps⟩

private theorem same (x : Rows (item s d t) ws xs)
    (indexed : (List.range xs.length).map (fun i => xs[i]!) = xs) :
    ∃ vs, (sameTypeAt (d+1) xs (some t)).run (startAt s ws) =
      .ok ((vs,t),startAt s x.after) := by
  rw [sameTypeAt.eq_def]
  dsimp only
  rw [ite_eq_right (by simp)]
  generalize actEq : (fun (_ : Nat) (_ : Option Ty × List V) => _) = act
  let state := fun vs : List V => (some t,vs)
  have step (i l u a) (h : item s d t xs[i]! l u) :
      ∃ b, (act i (state a)).run (startAt s l) = .ok (.yield (state b),startAt s u) := by
    obtain ⟨v,h⟩ := h
    refine ⟨a ++ [v],?_⟩
    rw [← actEq]
    dsimp only [state]
    rw [StateT.run_bind,h]
    rfl
  have steps := x.steps
  have mapped : Visits (item s d t) ws ((List.range xs.length).map (fun i => xs[i]!)) x.after :=
    indexed.symm ▸ steps
  obtain ⟨vs,done⟩ := loop _ act state step mapped []
  refine ⟨vs,?_⟩
  rw [StateT.run_bind,done]
  rfl

def setValue (a : Ready s gs rs) (x : Rows (item s d t) ws xs)
    (nonempty : xs.isEmpty = false)
    (indexed : (List.range xs.length).map (fun i => xs[i]!) = xs)
    (fresh : (types x.after).lookup (slot sp) = none) :
    Value s ws (d+4) (.mk (.set xs) sp) (.set t) where
  after := ⟨sp,.set t,none⟩ :: x.after
  result := {ty := .set t}
  run := by
    refine save_expr (env := [[]]) (d := d+1) (l := record s ws) (u := record s x.after)
      (e := .mk (.set xs) sp) (t := .set t) a.active
      ((recordedTypes a.empty x.after (slot sp)).trans fresh) (.inr rfl) ?_
    obtain ⟨vs,ok⟩ := same x indexed
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k]
    rw [ite_eq_right (by simp [nonempty]),StateT.run_bind]
    erw [ok]
    rfl

def mapValue (a : Ready s gs rs) (x : Rows (pair s d k t) ws ps)
    (fresh : (types x.after).lookup (slot sp) = none) :
    Value s ws (d+3) (.mk (.map ps) sp) (.map k t) where
  after := ⟨sp,.map k t,none⟩ :: x.after
  result := {ty := .map k t}
  run := by
    refine save_expr (env := [[]]) (d := d) (l := record s ws) (u := record s x.after)
      (e := .mk (.map ps) sp) (t := .map k t) a.active
      ((recordedTypes a.empty x.after (slot sp)).trans fresh) (.inr rfl) ?_
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k]
    generalize actEq : (fun (_ : Expr × Expr) (_ : Option Ty × Option Ty × List (V × V)) => _) = act
    let state := fun vs : List (V × V) => (some k,some t,vs)
    have step (p l u a) (h : pair s d k t p l u) :
        ∃ b, (act p (state a)).run (startAt s l) = .ok (.yield (state b),startAt s u) := by
      obtain ⟨e,v⟩ := p
      obtain ⟨m,⟨i,hi⟩,⟨j,hj⟩⟩ := h
      refine ⟨a ++ [(i,j)],?_⟩
      rw [← actEq]
      dsimp only [state] at hi hj ⊢
      rw [StateT.run_bind,hi,Replay.ok_bind,StateT.run_bind,hj]
      rfl
    obtain ⟨vs,done⟩ := loop id act state step (xs := ps) (by simpa using x.steps) []
    rw [StateT.run_bind]
    erw [done,Replay.ok_bind]
    dsimp only [state]
    cases vs <;> rfl

run_cmd Induction.audit ``setValue
run_cmd Induction.audit ``mapValue
end F0029.Instance.Schedule
