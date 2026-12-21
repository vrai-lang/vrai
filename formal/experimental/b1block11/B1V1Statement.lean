import B1V1Binding

/- Private F0029 source statement. Only the named violation arm is specified
   here. No producer, IR, sealed-run assertion or packet reader in its type. -/
namespace B1.V1.Scheduled
open Surface SourceSem

def contract := "vrai.b1-source/1"

def Ordinary (g : Graph) (c : Scope.Invocation) : Prop :=
  ∃ st, Check.checkModel g c.model false = .ok st

structure Report where
  name : String
  occurrence : Nat
  slot : Nat
  traceStates : Nat
  deriving DecidableEq, Repr

def Report.receipt (t : Report) (l : Layout) (r : Site) (ss : List Val) : Scope.Receipt Val :=
  ⟨l.binding,.failure (.predicateFalse t.slot) (.invariant r.written) ss⟩

structure Certifies (tag : String) (g : Graph) (c : Scope.Invocation)
    (l : Layout) (t : Report) (ss : List Val) : Prop where
  issuer : tag = contract
  checker : Ordinary g c
  bound : Bound g c l
  engine : l.binding.mode = .engineLinked
  crossed : cross g c l = true
  agreement : Agreement g c.model l
  agrees : Outcome.Agrees g c.model l.binding
  request : ∃ r, l.sites[t.occurrence]? = some r ∧ atSlot l t.occurrence r ∧
    t.slot = r.physical ∧ t.name = String.intercalate "::" r.written.key ∧
    Outcome.evidence g c.model l.binding (t.receipt l r ss).claim = true
  offset : t.slot = l.delta + t.occurrence
  named : namesSlot g c.model (.predicateFalse t.slot) (.request t.occurrence) = true
  count : ss.length = t.traceStates
  replay : Replay g c.model ss (.predicateFalse t.slot)
  engineNames : EngineNames g c.model ss (.predicateFalse t.slot)
  violation : Violation g c.model ss.reverse (.predicateFalse t.slot)
  refutes : ¬ Safe g c.model

theorem Certifies.unique {tag g c l l' t t' ss ss'}
    (a : Certifies tag g c l t ss) (b : Certifies tag g c l' t' ss') : l = l' :=
  (a.bound.unique b.bound).1

end B1.V1.Scheduled
