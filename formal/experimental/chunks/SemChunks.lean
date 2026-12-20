import SemCheck

/- A schedule only splits the conjunction in SourceSem.checkSafe.
   Every successor is looked up in the entire original cover. -/
namespace SourceSem.Chunks
open Surface

def startsIn (g : Graph) (m : String) (cover : List Val) : Bool :=
  match load g m with
  | .ready _ starts => starts.all (fun v => decide (v ∈ cover))
  | _ => false

def checkAt (g : Graph) (m : String) (cover : List Val) : Val → Bool :=
  match load g m with
  | .ready ctx _ => fun v =>
    (successors ctx v).all (fun w => decide (w ∈ cover)) &&
      decide (diagnose ctx v = .ok none)
  | _ => fun _ => false

def remaining (g : Graph) (m : String) (cover : List Val) (start : Nat) : Bool :=
  (cover.drop start).all (checkAt g m cover)

def block (g : Graph) (m : String) (cover : List Val) (start width : Nat) : Bool :=
  ((cover.drop start).take width).all (checkAt g m cover)

variable {g : Graph} {m : String} {cover : List Val} {start : Nat}

theorem check_eq (g : Graph) (m : String) (cover : List Val) :
    checkSafe g m cover = (startsIn g m cover && remaining g m cover 0) := by
  unfold checkSafe startsIn remaining checkAt
  cases load g m <;> simp [closedSafe]

theorem parts (g : Graph) (m : String) (cover : List Val) (start width : Nat) :
    remaining g m cover start =
      (block g m cover start width && remaining g m cover (start + width)) := by
  unfold block remaining
  rw [← List.all_append, ← List.drop_drop, List.take_append_drop]

theorem finish (initial : startsIn g m cover = true)
    (rows : remaining g m cover 0 = true) : checkSafe g m cover = true := by
  rw [check_eq, initial, rows]
  rfl

theorem prepend (width : Nat) (chunk : block g m cover start width = true)
    (rest : remaining g m cover (start + width) = true) :
    remaining g m cover start = true := by
  rw [parts g m cover start width, chunk, rest]
  rfl

#print axioms check_eq
#print axioms parts
end SourceSem.Chunks
