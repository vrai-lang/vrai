import V11SpecializeRead
import V11ConstrainCert

/-!
# Certificates for models with generic functions and closures

The kernel checks a set of states or a trace against the program of the first-order form, by the rules of
`V11Replay` and `V11ConstrainCert`. No statement depends on this file. `V11SpecializeRead` has what the results mean.
-/

namespace F0.V11.Specialize
open Surface
open SourceSem (Failure)

/-- A closed set of states, for a model without constraints. -/
theorem safeG {g m scope n p all} (bound : BoundG g m scope n ⟨p, []⟩) (starts : p.starts.all all.has = true)
    (body : Clean p all all) : SafeG g m scope := ⟨n, _, bound, closed_safe starts body⟩

/-- The same for a model with constraints. -/
theorem safeGC {g m scope n c all} (bound : BoundG g m scope n c) (first : startsC c all = true)
    (body : CleanC c all all) : SafeG g m scope := ⟨n, c, bound, closedC first body⟩

theorem violationG {g m scope n c tr f} (bound : BoundG g m scope n c) (h : brokenC c tr f = true) :
    ViolationG g m scope tr f := by
  simp only [brokenC, Bool.and_eq_true] at h
  exact ⟨n, c, bound, broken_sound h.2, h.1⟩

/-- The place of a function in the table of a graph. A function of the file itself has no owner. -/
def place (g : Graph) (owner name : String) : Option Nat :=
  match SourceSem.entryItems g with
  | .ok (_, all) => (callable (callablesOf false (all.filter (!isTest ·))) owner name).map (·.1)
  | _ => none

/-- Run one function of a program on given values. -/
def value (p : Program) (f : Option Nat) (args : List V) : SourceSem.Res V :=
  match f with
  | none => .gap (.frame "no such function")
  | some i => eval p.prog budget [] (.call i (args.map .lit))

/-- What is behind a place in the table. -/
def bodyAt (p : Program) (f : Option Nat) : Option Core := f.bind (nth p.prog.funcs)

end F0.V11.Specialize
