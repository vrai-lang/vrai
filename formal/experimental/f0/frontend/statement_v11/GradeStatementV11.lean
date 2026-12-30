import AssumeStatementV11
import EmptyInitStatementV11
import InductiveStatementV11
import BranchStatementV11
import ConfinedStatementV11

/-!
# Experimental test grades

An independent claim supplies the outcome. A negative test can witness a failure,
never the order in which a search encounters failures. The CLI additionally
requires agreement with the ordinary engine before publishing either grade.
-/
namespace GradeStatementV11
open Surface F0.V11
open SourceDraft (Setting)

/-- An index in the raw statement, before resolving it to a source occurrence. -/
inductive Signal where
  | ok | deadlock | predicate (slot : Nat) | step (slot : Nat)
  | property (place : Occurrence) | assumption (slot : Nat)
  | emptyInit
  | error
  deriving DecidableEq

def state : SourceSem.Failure → Signal
  | .predicateFalse i => .predicate i
  | .deadlock => .deadlock
  | _ => .error

def edge : StepFailure → Signal
  | .stepPropertyFalse i => .step i
  | _ => .error

def assumed : AssumeOutcome → Signal
  | .assumptionsChecked => .ok
  | .assumptionFalse i => .assumption i
  | .assumptionFault _ => .error

/-- Only a proved outcome at the given scope, with no pending requests.
In particular an error is never a false predicate. -/
inductive Raw : Graph → String → List Setting → List Setting → Signal → Prop
  | emptyInit {g m pos ks} (h : EmptyInitStatementV11.Claim g m pos ks) :
      Raw g m [("expect", pos)] ks .emptyInit
  | source {g m s ks out} (h : SourceStatementV11.Claim g m s ks [] out) :
      Raw g m s.omitted ks (match out with | .safe => .ok | .violation _ f => state f)
  | step {g m s ks ps out} (h : StepStatementV11.Claim g m s ks ps [] out) :
      Raw g m s.omitted ks (match out with
        | .safe => .ok | .violation _ f => state f | .stepViolation _ f => edge f)
  | refine {g m s ks ps rs out} (h : RefineStatementV11.Claim g m .finite s ks ps rs [] out) :
      Raw g m s.omitted ks (match out with
        | .safe => .ok | .violation _ f => state f | .stepViolation _ f => edge f | _ => .error)
  | temporal {g m s ks ps rs ts out} (h : TemporalStatementV11.Claim g m s ks ps rs [] ts out) :
      Raw g m s.omitted ks (match out with
        | .holds _ => .ok | .refuted k _ => .property k | _ => .error)
  | past {g m s ks ps rs ts xs out} (h : PastStatementV11.Claim g m s ks ps rs [] ts xs out) :
      Raw g m s.omitted ks (match out with
        | .holds .. => .ok | .refuted k _ => .property k | _ => .error)
  | branch {g m s ks ps rs ts xs bs out} (h : BranchStatementV11.Claim g m s ks ps rs [] ts xs bs out) :
      Raw g m s.omitted ks (match out with
        | .holds .. => .ok | .refuted k _ => .property k | _ => .error)
  | confined {g m s ks ps rs ts xs out} (h : ConfinedStatementV11.Claim g m s ks ps rs [] ts xs out) :
      Raw g m s.omitted ks (match out with
        | .holds _ => .ok | .refuted k _ | .broken k _ => .property k | _ => .error)
  | assumptions {g m as xs out} (h : AssumeStatementV11.Claim g m as xs out) :
      Raw g m xs [] (assumed out)
  | expanded {g m read listed inner xs ks sig}
      (expand : InductiveStatementV11.expand g m = some (read, listed))
      (rest : InductiveStatementV11.remaining listed inner = some xs)
      (h : Raw read m inner ks sig) : Raw g m xs ks sig

inductive Kind where
  | ok | deadlock | invariant | stepProperty | property | assumption | emptyInit
  deriving DecidableEq

structure Target where
  kind : Kind
  name : Option String
  deriving DecidableEq

structure Grade where
  position : Nat
  expected : Target
  actual : Target
  setting : Option String
  occurrence : Option Occurrence
  matched : Bool
  deriving DecidableEq

private def path : Expr → Option String
  | .mk (.path p) _ => some (String.intercalate "::" (p.segments.map (·.text)))
  | _ => none

private def entries (es : List ModelEntry) (key : String) : List Expr :=
  ((SourceSem.setting es key).map fun x => listOf x.1).getD []

private def requested (es : List ModelEntry) (stateless : Bool) (e : Expr) : Option Target := do
  let (word, name) ← match e with
    | .mk (.call c [.mk none a]) _ => do pure (← SourceSem.bare c, some (← path a))
    | _ => do pure (← SourceSem.bare e, none)
  let listed := fun key => (entries es key).filterMap path
  let within_ := fun key => !(entries es key).isEmpty && name.all (listed key |>.contains ·)
  match word.text with
  | "ok" => guard name.isNone; return ⟨.ok, none⟩
  | "empty_init" => guard (!stateless && name.isNone); return ⟨.emptyInit, none⟩
  | "deadlock" => guard (name.isNone && !es.any deadlockOff); return ⟨.deadlock, none⟩
  | "invariant" =>
    guard (name.all fun n => (listed "invariants" ++ listed "inductive").contains n)
    return ⟨.invariant, name⟩
  | "step_property" => guard (within_ "step_properties"); return ⟨.stepProperty, name⟩
  | "property" => guard (within_ "properties"); return ⟨.property, name⟩
  | "assumption" => guard (stateless && within_ "assumptions"); return ⟨.assumption, name⟩
  | _ => none

private def atIndex (es : List ModelEntry) (key : String) (i : Nat) : Option (Occurrence × String) := do
  let (pos, v, _) ← SourceSem.settingAt es key
  return (⟨pos, i⟩, ← path (← (listOf v)[i]?))

/-- The implicit range test precedes all listed predicates. An inductive
predicate already among them retains its earlier slot. -/
private def predicate (g : Graph) (m : String) (es : List ModelEntry) (slot : Nat) :
    Option (String × Occurrence × String) := do
  let .ok c := readC g m | none
  let offset := if c.base.bounded then 1 else 0
  guard (slot ≥ offset)
  let listed ← (entries es "invariants").zipIdx.mapM fun (_, i) => do
    let (k, n) ← atIndex es "invariants" i
    return ("invariants", k, n)
  let combined ← (entries es "inductive").zipIdx.foldlM (fun acc (_, i) => do
    let (k, n) ← atIndex es "inductive" i
    return if acc.any (·.2.2 == n) then acc else acc ++ [("inductive", k, n)]) listed
  combined[slot - offset]?

/-- Resolve after linking and inheritance, using the exact kind and full path.
Only the test setting itself may remain outside the raw claim. -/
def compareTest (g : Graph) (m : String) (xs : List Setting) (sig : Signal) : Option Grade := do
  let .ok (_, _, _, es) := canonical g m | none
  let [(e, pos)] := es.zipIdx.filter (sets ["expect"] ·.1) | none
  let .set _ value _ := e | none
  guard (xs == [("expect", pos)])
  let expected ← requested es (es.all fun x => (stateless x).toOption.isSome) value
  -- A zero-candidate error cannot contradict a different expectation.
  -- The converse control needs an independent successful check.
  guard (sig != .emptyInit || expected.kind == .emptyInit)
  guard (expected.kind != .emptyInit || sig == .emptyInit || sig == .ok)
  let named := fun (kind : Kind) key (k : Occurrence) (n : String) =>
    (Target.mk kind (some n), some key, some k)
  let (actual, key, k) ← match sig with
    | .emptyInit => some (Target.mk .emptyInit none, none, none)
    | .ok => some (Target.mk .ok none, none, none)
    | .deadlock => some (Target.mk .deadlock none, none, none)
    | .predicate i => do
      let (key, k, n) ← predicate g m es i
      pure <| named .invariant key k n
    | .step i => do
      let (k, n) ← atIndex es "step_properties" i
      pure <| named .stepProperty "step_properties" k n
    | .property place => do
      let (k, n) ← atIndex es "properties" place.index
      guard (k == place)
      pure <| named .property "properties" k n
    | .assumption i => do
      let (k, n) ← atIndex es "assumptions" i
      pure <| named .assumption "assumptions" k n
    | .error => none
  return ⟨pos, expected, actual, key, k,
    expected.kind == actual.kind && (expected.name.isNone || expected.name == actual.name)⟩

structure Claim (g : Graph) (m : String) (xs ks : List Setting) (sig : Signal) (grade : Grade) : Prop where
  evidence : Raw g m xs ks sig
  comparison : compareTest g m xs sig = some grade

theorem certify {g m xs ks sig grade} (evidence : Raw g m xs ks sig)
    (comparison : compareTest g m xs sig = some grade) : Claim g m xs ks sig grade :=
  ⟨evidence, comparison⟩

end GradeStatementV11
