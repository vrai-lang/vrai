import V11FairTable
import V11TemporalSplit
import V11Slice

/-! One pass over a slice checks safety, continuation and all the local
temporal obligations. A specialized check can replace the generic one
only after proving equality for arbitrary states and slots. -/

namespace F0.V11.Replay

abbrev Test := Tree → V → List Nat → Bool

def together (s : FairTable.Plan) (row : V → Bool) : Test :=
  fun all v ns => FairTable.step s all v ns && row v

def Stepped (f : Test) (all : Tree) (v : V) : Prop :=
  ∃ ns, f all v ns = true

def Covered (f : Test) (all t : Tree) : Prop :=
  ∀ v, t.Mem v → Stepped f all v

theorem step_sound {f : Test} {all v ns} (ok : f all v ns = true) : Stepped f all v :=
  ⟨ns, ok⟩

theorem Covered.node {f all l v r} (a : Covered f all l) (b : Stepped f all v)
    (d : Covered f all r) : Covered f all (.node l v r) := by
  intro w m
  rcases m with m | rfl | m
  · exact a w m
  · exact b
  · exact d w m

def cover (f : Test) (all : Tree) : Tree → Fast.Slots → Bool
  | .leaf, .leaf => true
  | .node l v r, .node a ns b => cover f all l a && (f all v ns && cover f all r b)
  | _, _ => false

theorem covered {f all} : ∀ {t slots}, cover f all t slots = true → Covered f all t
  | .leaf, _, _ => fun _ m => m.elim
  | .node _ _ _, .leaf, h => by cases h
  | .node l w r, .node a ns b, h => by
    simp only [cover, Bool.and_eq_true] at h
    exact Covered.node (covered h.1) (step_sound h.2.1) (covered h.2.2)

theorem split {s row f all t} (eq : f = together s row) (body : Covered f all t) :
    FairTable.Covered s all t ∧ t.every row = true := by
  subst f
  have localCheck (v) (m : t.Mem v) : FairTable.Stepped s all v ∧ row v = true := by
    obtain ⟨ns, h⟩ := body v m
    simp only [together, Bool.and_eq_true] at h
    exact ⟨FairTable.step_sound h.1, h.2⟩
  refine ⟨fun v m => (localCheck v m).1, ?_⟩
  clear body
  induction t with
  | leaf => rfl
  | node l v r il ir =>
    exact EachState.node (il fun w m => localCheck w (.inl m))
      (localCheck v (.inr (.inl rfl))).2 (ir fun w m => localCheck w (.inr (.inr m)))

def applyTest (f : Test) : Test := f

open Lean Elab Command

/-- This function is only reduced by the kernel. As with a literal
table it has no compiled code, including for recursors exposed by
specialization. -/
elab "replaytest " name:ident " := " e:term : command => do
  let type := mkConst ``Test
  let value ← liftTermElabM do
    instantiateMVars (← Term.elabTermEnsuringType e type)
  liftCoreM <| addDecl <| .defnDecl { name := name.getId, levelParams := [], type, value,
                                      hints := .abbrev, safety := .safe }

elab "replayslice " path:str at_:str : command => do
  let k : Fast.Kind := { Fast.bounded with
    space := `F0.V11.Replay
    claim := ``Stepped
    check := ``applyTest
    sound := ``step_sound
    context := [mkConst `prepared] }
  k.slice path.getString at_.getString

end F0.V11.Replay
