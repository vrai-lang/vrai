import SpecializationSelector

namespace Independence.Selector
open Surface Cases Source F0029.Raw.Provider.Controls
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Compute the two expected profiles from the common source. A missing
profile fails certification, even if the corresponding body is never used. -/
def reducePair (d : Decl) (args : Bool → Arg) (log : Log) : Prop :=
  match d.profile (args true), d.profile (args false) with
  | some l, some r => table (d.batch args) (fun a => if a then l else r) log
  | _, _ => False

theorem ofReduction {d : Decl} {args : Bool → Arg} (h : ∀ log, reducePair d args log) :
    Recorded d args := by
  unfold reducePair at h
  cases l : d.profile (args true) <;> cases r : d.profile (args false) <;>
    simp only [l,r] at h
  all_goals try exact False.elim (h #[])
  intro xs fit
  obtain ⟨s,run,present⟩ := (rowsOfTable h).recorded (inDomain xs) fit
  refine ⟨s,run,fun a m => ?_⟩
  cases a
  · exact ⟨_,r,present false m⟩
  · exact ⟨_,l,present true m⟩

def original (f : Family) : Decl :=
  let params : Annotation × Annotation := match f with
    | .numbers => (.fixed .nat,.fixed .int)
    | .layouts | .sequences => (.var,.var)
    | .sets => (.fixed .setInt,.fixed .setInt)
  {params := [("p",.fixed .bool),("q",.fixed .bool),("n",params.1),("x",params.2)],
   tail := deep}

def args : Family → Bool → Arg
  | .numbers, a => if a then .nat else .int
  | .layouts, a => if a then .bool else .int
  | .sequences, a => if a then .seqNat else .seqInt
  | .sets, a => if a then .setNat else .setInt

theorem source (f : Family) : (original f).batch (args f) = f.batch := by
  unfold Decl.batch Family.batch
  cases f <;> congr 1 <;> funext a <;> cases a <;> rfl

theorem inferred (f : Family) (a : Bool) :
    (original f).profile (args f a) = some (f.profiles a) := by
  cases f <;> cases a <;> rfl

theorem originalRecorded (f : Family) : Recorded (original f) (args f) := by
  intro xs _
  rw [source]
  obtain ⟨s,run,h⟩ := f.recorded xs
  exact ⟨s,run,fun a m => ⟨_,inferred f a,h a m⟩⟩

end Independence.Selector
