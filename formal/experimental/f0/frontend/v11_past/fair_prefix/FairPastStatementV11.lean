import PastStatementV11
import V11FairRefine

/-! Experimental F0030 statement. This imports no search or certificate checker. -/

namespace FairPastStatementV11
open Surface F0.V11

/-- Source positions refer to the linked, inherited settings. The graph and model
are separate parameters of the claim, including every imported file. -/
structure Request where
  place : Occurrence
  name : String
  written : List Occurrence
  instances : List Instance
  invariants : List Nat
  steps : Option Listing
  refinements : List (Occurrence × Standing)
  deriving DecidableEq

structure Input where
  older : TemporalContext
  expansion : Expansion
  name : String
  property : JudgedP
  root : Past Nat

def Input.context (x : Input) : TemporalContext :=
  { x.older with fairness := x.expansion.fairness }

def sourceName (q : Query) : String :=
  match q.written with
  | .mk (.path p) _ => String.intercalate "::" (p.segments.map (·.text))
  | _ => "property " ++ toString (q.at_.index + 1)

def Input.request (x : Input) : Request :=
  ⟨x.property.at_, x.name, x.expansion.written, x.expansion.instances,
    x.older.base.invariants, x.older.refined.steps.setting, x.older.refined.standings⟩

/-- A binder or inline action can stop the old reader at fairness, before
it examines the formula. In both cases require the same query to be unread
when examined in that scene. Expansion rejects changes views. -/
def eligible (a : Answer) : Bool :=
  match a.asked with
  | .unfair _ => true
  | _ => a.asked.unread

def supported (plan : F0.Loading.Plan) (c : TemporalContext) (x : Expansion) : Bool :=
  (RefineStatementV11.retained plan c.refined.standings []).all
    (fun s => s.1 == "properties" || s.1 == "fairness") &&
  c.refined.standings.all (fun s => decide (s.2 = .selected)) &&
  c.refined.steps.context.constraints.isEmpty && !c.base.starts.isEmpty &&
  !x.instances.isEmpty && x.vacant.isEmpty

def readFair (g : Graph) (m : String) : Option Input :=
  match prepare g m, readT g m, answers g m with
  | .ok (plan, []), .ok c, .ok (_f, [a]) =>
    match scene plan m, leftOut plan "fairness", leftOut plan "view", leftOut plan "symmetry" with
    | .ok (env, defs, owner), .ok (some setting), .ok none, .ok none =>
      match declAt env owner with
      | some state =>
        match expansionOf env defs state (some setting), judgedOfP env defs state a.query with
        | .ok x, .ok j =>
          match j.form with
          | .always p =>
            if eligible a && (answerTo env defs state a.query).asked.unread && supported plan c x then
              some ⟨c, x, sourceName a.query, j, p⟩
            else none
          | _ => none
        | _, _ => none
      | none => none
    | _, _, _, _ => none
  | _, _, _ => none

/-- In particular neither the property table nor the clause bodies can be
supplied by a receipt. Expansion.Reads also gives expansion_exact. -/
theorem source {g m x} (h : readFair g m = some x) :
    readT g m = .ok x.older ∧ x.property.form = .always x.root ∧
    ∃ plan env owner state setting a f defs,
      prepare g m = .ok (plan, []) ∧ plan.source = g ∧
      answers g m = .ok (f, [a]) ∧ queries plan = .ok [a.query] ∧
      x.name = sourceName a.query ∧ eligible a = true ∧
      scene plan m = .ok (env, defs, owner) ∧ F0.V11.Reads plan m env owner ∧
      declAt env owner = some state ∧ (answerTo env defs state a.query).asked.unread = true ∧
      x.property.Reads env state a.query ∧ leftOut plan "fairness" = .ok (some setting) ∧
      leftOut plan "view" = .ok none ∧ leftOut plan "symmetry" = .ok none ∧
      x.expansion.Reads env state (some setting) ∧ supported plan x.older x.expansion = true := by
  unfold readFair at h
  split at h <;> try contradiction
  rename_i plan c f a prepared old asked
  split at h <;> try contradiction
  rename_i env defs owner setting seen fair noView noSym
  split at h <;> try contradiction
  rename_i state found
  split at h <;> try contradiction
  rename_i expansion j expanded judged
  split at h <;> try contradiction
  rename_i p form
  split at h <;> try contradiction
  rename_i allowed
  cases h
  simp only [Bool.and_eq_true] at allowed
  obtain ⟨⟨ok, unread⟩, scope⟩ := allowed
  obtain ⟨reads, types⟩ := scene_reads seen
  exact ⟨old, form, plan, env, owner, state, setting, a, f, defs, prepared, prepare_source prepared,
    asked, (answers_fits prepared asked).1, rfl, ok, seen, reads, found, unread,
    judgedOfP_reads types judged, fair, noView, noSym, expansionOf_reads types expanded, scope⟩

/-- These obligations hold over the complete reachable graph for either answer. -/
structure Checked (x : Input) : Prop where
  safe : x.context.refined.Safe
  answers : ∀ v, Reached x.context.base v → x.property.Answers v ∧ x.context.fairness.Answers v

def Input.atIndex (x : Input) (σ : Nat → V) (n : Nat) : Prop :=
  x.root.Sat (fun i v => x.property.truth i v = .ok true) σ n

structure Holds (x : Input) : Prop where
  closed : ∀ v, Reached x.context.base v → x.context.Continues v
  sat : ∀ σ, x.context.base.Behaves σ → x.context.fairness.Fair σ → ∀ n, x.atIndex σ n

/-- The ordinary prefix is a separate input. Its last state occurs just
once at the cut, even if adjacent states happen to be equal. -/
structure Refutes (x : Input) (trace : List V) (n : Nat) (l : Loop V) : Prop where
  exactTrace : trace = (List.range (n + 1)).map l.run
  behaves : x.context.base.Behaves l.run
  clean : ∀ i, x.context.base.diagnostic (l.run i) = .ok none
  opens : x.context.refined.opens (l.run 0) = .ok none
  quiet : ∀ i, x.context.refined.steps.judge ⟨l.run i, l.run (i + 1)⟩ = .ok none
  refines : ∀ i, x.context.refined.moves ⟨l.run i, l.run (i + 1)⟩ = .ok none
  answers : ∀ i, x.property.Answers (l.run i) ∧ x.context.fairness.Answers (l.run i)
  fair : x.context.fairness.Fair l.run
  first : ∀ i, i < n → x.atIndex l.run i
  fails : ¬ x.atIndex l.run n

inductive Outcome where
  | holds
  | refuted (trace : List V) (n : Nat) (lasso : Loop V)

def Verdict (x : Input) : Outcome → Prop
  | .holds => Holds x
  | .refuted tr n l => Refutes x tr n l

def Claim (g : Graph) (m : String) (r : Request) (out : Outcome) : Prop :=
  ∃ x, readFair g m = some x ∧ x.request = r ∧ Checked x ∧ Verdict x out

theorem request_unique {g m r s a b} (h : Claim g m r a) (k : Claim g m s b) : r = s := by
  obtain ⟨x, rx, rfl, _⟩ := h
  obtain ⟨y, ry, rfl, _⟩ := k
  cases Option.some.inj (rx.symm.trans ry)
  rfl

theorem exclusive {g m r s tr n l} (h : Claim g m r .holds) :
    ¬ Claim g m s (.refuted tr n l) := by
  obtain ⟨x, a, _, _, yes⟩ := h
  rintro ⟨y, b, _, _, no⟩
  cases Option.some.inj (a.symm.trans b)
  change Holds x at yes
  change Refutes x tr n l at no
  exact no.fails (yes.sat _ no.behaves no.fair n)

end FairPastStatementV11
