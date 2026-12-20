import ReadBackIndependent
import SemEffectTransfer
import Composed.EffectSubst
import Composed.EffectKeyed
namespace SourceSem.EffectLink
open Composed SourceSem SourceSem.Fixtures
def node (i : Nat) : Val := .atom "Node" i
/-- The `Log` interface. `new` is the initial instance; `append` returns only the next
instance, so it is an operation with no result. -/
inductive LogOp : Type → Type where
  | append (x : Int) : LogOp Unit
  | last : LogOp Int

abbrev Node := Fin 2

abbrev Ops := Keyed Node LogOp

/-- The workload's own state: everything but the instances. -/
structure Work where
  round : Int
  got : Int
  want : Int
  deriving DecidableEq

/-- `write_read(self, k)`: write `round + 1` at `k`, read `k` back. -/
def model : EModel Ops Work Unit Node where
  init w := w = ⟨0, 0, 0⟩
  labels := [0, 1]
  acts k :=
    .bind (.act Act.get) fun w =>
    .bind (.act (Act.assume (w.round < 3))) fun _ =>
    .bind (.op (k, .append (w.round + 1))) fun _ =>
    .bind (.op (k, .last)) fun x =>
    .act (Act.set ⟨w.round + 1, x, w.round + 1⟩)

/-- `Mem`: every entry, the last one read. -/
def mem : Handler LogOp (List Int) Unit := fun _ c => match c with
  | .append x => Act.modify (· ++ [x])
  | .last => Act.det fun s => .ok (s.getLast?.getD 0) s

/-- `Tail`: only the last entry. -/
def tail : Handler LogOp Int Unit := fun _ c => match c with
  | .append x => Act.set x
  | .last => Act.get

/-- `Zero`: counts writes and reads 0. -/
def zero : Handler LogOp Int Unit := fun _ c => match c with
  | .append _ => Act.modify (· + 1)
  | .last => Act.pure 0

abbrev W (τ : Type) := Work × (Node → τ)

/-! ## The source states, decoded -/

def memV (l : List Int) : Val := .record "Mem" ["entries"] (.ofList [.seq (.ofList (l.map .int))])

def intV (t : String) (f : String) (z : Int) : Val := .record t [f] (.ofList [.int z])

/-- A world as a source state, its instances encoded by `logV`. -/
def enc {τ : Type} (logV : τ → Val) (w : W τ) : Val :=
  .record "State" ["round", "got", "want", "logs"]
    (.ofList [.int w.1.round, .int w.1.got, .int w.1.want,
      .map (.ofList [node 0, node 1]) (.ofList [logV (w.2 0), logV (w.2 1)])])

def encMem := enc memV

def ints : List Val → Option (List Int)
  | [] => some []
  | .int z :: vs => (ints vs).map (z :: ·)
  | _ => none

def decLog : Val → Option (List Int)
  | .record "Mem" ["entries"] vs => match vs.toList with
    | [.seq xs] => ints xs.toList
    | _ => none
  | _ => none

def decInt (t f : String) : Val → Option Int
  | .record t' [f'] vs => if t' = t ∧ f' = f then
      match vs.toList with | [.int z] => some z | _ => none
    else none
  | _ => none

/-- A source state as a world, its instances decoded by `decLog`. -/
def dec {τ : Type} (decLog : Val → Option τ) : Val → Option (W τ)
  | .record "State" ["round", "got", "want", "logs"] vs => match vs.toList with
    | [.int r, .int g, .int x, .map ks ls] =>
      if ks.toList = [node 0, node 1] then
        match ls.toList with
        | [a, b] => do
          let la ← decLog a
          let lb ← decLog b
          pure (⟨r, g, x⟩, fun i => if i = 0 then la else lb)
        | _ => none
      else none
    | _ => none
  | _ => none

def decMem := dec decLog

/-- Two keyed worlds agree, compared at both keys. -/
def weq {τ : Type} [DecidableEq τ] (a b : W τ) : Bool :=
  decide (a.1 = b.1) && decide (a.2 0 = b.2 0) && decide (a.2 1 = b.2 1)

theorem weq_eq {τ : Type} [DecidableEq τ] {a b : W τ} (h : weq a b = true) : a = b := by
  simp only [weq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine Prod.ext h1 (funext fun i => ?_)
  match i with
  | ⟨0, _⟩ => exact h2
  | ⟨1, _⟩ => exact h3

/-- The outcomes of the bound action `k` from `w`, as `Act.eval` lists them. -/
def outs {τ : Type} (h : Handler LogOp τ Unit) (k : Node) (w : W τ) :
    List (Option (Out (W τ) Unit Unit)) :=
  Act.eval 0 (model.bound (Handler.keyed h) k) w

def isOk {σ : Type} : Option (Out σ Unit Unit) → Bool
  | some (.ok _ _) => true
  | _ => false

def okState {σ : Type} (d : σ) : Option (Out σ Unit Unit) → σ
  | some (.ok _ w) => w
  | _ => d

def initTail : W Int := (⟨0, 0, 0⟩, fun _ => 0)

def tailV := intV "Tail" "last"

def zeroV := intV "Zero" "writes"

theorem mem_isOk {τ : Type} {h : Handler LogOp τ Unit} {k : Node} {w : W τ}
    (hk : (outs h k w).all isOk = true) {o : Out (W τ) Unit Unit} :
    (model.bound (Handler.keyed h) k).Run w o ↔ ∃ w', o = .ok () w' ∧ some o ∈ outs h k w := by
  have hn : none ∉ outs h k w := fun hn => by
    have := List.all_eq_true.1 hk _ hn
    simp [isOk] at this
  constructor
  · intro hr
    have hm := (Act.eval_exact hn o).2 hr
    have := List.all_eq_true.1 hk _ hm
    cases o with
    | ok a w' => exact ⟨w', rfl, hm⟩
    | err e s => simp [isOk] at this
  · rintro ⟨w', rfl, hm⟩
    exact (Act.eval_exact hn _).1 hm

def ReadsBack {τ : Type} (b : TypedTLA.Behavior (W τ)) : Prop := ∀ i, (b i).1.got = (b i).1.want

def memInit (f : Node → List Int) : Prop := ∀ k, f k = []

end SourceSem.EffectLink
