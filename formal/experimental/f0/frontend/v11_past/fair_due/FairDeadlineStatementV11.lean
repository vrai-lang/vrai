import PastStatementV11
import V11FairRefine

/-! Experimental F0030 semantics for one judged deadline. These inputs do not
establish source provenance, finite exploration or certificate acceptance. -/

namespace FairDeadlineStatementV11
open Surface F0.V11

/-- The semantic part of the request. Predicate indices are ordered and local
to the linked table. They are insufficient to identify source declarations. -/
structure Request where
  place : Occurrence
  name : String
  k : Nat
  p : Nat
  q : Nat
  written : List Occurrence
  instances : List Instance
  invariants : List Nat
  steps : Option Listing
  refinements : List (Occurrence × Standing)
  deriving DecidableEq

structure Input where
  older : TemporalContext
  expansion : Expansion
  place : Occurrence
  name : String
  table : Prog
  k : Nat
  p : Nat
  q : Nat

def Input.context (x : Input) : TemporalContext :=
  { x.older with fairness := x.expansion.fairness }

/-- Construct the singleton judgment from the same bound and predicate slots
used for the trigger, response and cut. -/
def Input.property (x : Input) : JudgedP :=
  ⟨x.place, x.table, .within x.k (.atom x.p) (.atom x.q)⟩

def Input.request (x : Input) : Request :=
  ⟨x.place, x.name, x.k, x.p, x.q, x.expansion.written, x.expansion.instances,
    x.context.base.invariants, x.context.refined.steps.setting, x.context.refined.standings⟩

/-- Common to both signs. Without constraints, refined safety covers diagnostics
and invariants at every reachable state, every start's opening, mapping and
step obligations on the original graph, including branches outside a witness. -/
structure Checked (x : Input) : Prop where
  free : x.context.refined.steps.context.constraints = []
  starts : x.context.base.starts ≠ []
  duties : x.expansion.instances ≠ []
  inhabited : x.expansion.vacant = []
  safe : x.context.refined.Safe
  answers : ∀ v, Reached x.context.base v → x.property.Answers v ∧ x.context.fairness.Answers v

/-- A single continuation must meet both conditions. It need not start at
an initial state when it continues an already reached state. -/
def Continues (c : TemporalContext) (v : V) : Prop :=
  ∃ σ, σ 0 = v ∧ c.base.Runs σ ∧ c.fairness.Fair σ ∧ c.base.Progresses σ

structure Holds (x : Input) : Prop where
  checked : Checked x
  closed : ∀ v, Reached x.context.base v → Continues x.context v
  sat : ∀ σ, x.context.base.Behaves σ → x.context.fairness.Fair σ →
    x.context.base.Progresses σ → x.property.Sat σ

/-- A cut counts positions from t, including stutters. Only a first crossing
or an in-budget terminal state in the original graph can end the prefix. -/
def Endpoint (b : Program) (σ : Nat → V) (t far k : Nat) : Prop :=
  (k < changed σ t far ∧ ∀ i, i < far → changed σ t i ≤ k) ∨
  (changed σ t far ≤ k ∧ ∀ w ∈ b.edges (σ (t + far)), w = σ (t + far))

/-- Obligations run over the infinite extension, including every traversal
of the closing pair. A miss requires no continuation from unrelated states. -/
structure Refutes (x : Input) (history : List V) (t far : Nat) (l : Loop V) : Prop where
  checked : Checked x
  exactTrace : history = (List.range (t + far + 1)).map l.run
  behaves : x.context.base.Behaves l.run
  clean : ∀ i, x.context.base.diagnostic (l.run i) = .ok none
  opens : x.context.refined.opens (l.run 0) = .ok none
  quiet : ∀ i, x.context.refined.steps.judge ⟨l.run i, l.run (i + 1)⟩ = .ok none
  refines : ∀ i, x.context.refined.moves ⟨l.run i, l.run (i + 1)⟩ = .ok none
  answers : ∀ i, x.property.Answers (l.run i) ∧ x.context.fairness.Answers (l.run i)
  fair : x.context.fairness.Fair l.run
  progress : x.context.base.Progresses l.run
  trigger : x.property.truth x.p (l.run t) = .ok true
  absent : ∀ i, changed l.run t i ≤ x.k → x.property.truth x.q (l.run (t + i)) ≠ .ok true
  endpoint : Endpoint x.context.base l.run t far x.k

inductive Outcome where
  | holds
  | refuted (history : List V) (t far : Nat) (lasso : Loop V)

def Verdict (x : Input) : Outcome → Prop
  | .holds => Holds x
  | .refuted history t far l => Refutes x history t far l

theorem exclusive {x history t far l} (h : Verdict x .holds) :
    ¬ Verdict x (.refuted history t far l) := by
  change Holds x at h
  intro bad
  change Refutes x history t far l at bad
  obtain ⟨i, few, goal⟩ := h.sat l.run bad.behaves bad.fair bad.progress t bad.trigger
  exact bad.absent i few goal

theorem Refutes.length {x history t far l} (h : Refutes x history t far l) :
    t + far + 1 = history.length := by
  rw [h.exactTrace, List.length_map, List.length_range]

end FairDeadlineStatementV11
