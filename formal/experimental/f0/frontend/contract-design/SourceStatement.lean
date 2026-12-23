import LoadingPlan
import SemSystemV2

/- Unsigned design. No driver imports this module. -/
namespace SourceDraft
open SourceSem Surface

abbrev Setting := String × Nat

inductive Scope where
  | Full
  | Projected (first : Setting) (rest : List Setting)

def Scope.omitted : Scope → List Setting
  | .Full => []
  | .Projected x xs => x :: xs

theorem full_iff (s : Scope) : s.omitted = [] ↔ s = .Full := by
  cases s <;> simp [Scope.omitted]

-- The language adapter resolves these ordered predicates from source.
-- Neither a predicate nor an adapter is chosen by a packet.
inductive Constraint where
  | state (atSource : Setting) (test : Val → Res Bool)
  | step (atSource : Setting) (test : Val → Val → Res Bool)

def Constraint.setting : Constraint → Setting
  | .state s _ | .step s _ => s

def allTrue : List (Res Bool) → Res Bool
  | [] => .ok true
  | .ok true :: rest => allTrue rest
  | r :: _ => r

def stateIn (ks : List Constraint) (v : Val) : Res Bool :=
  allTrue (ks.filterMap fun
    | .state _ f => some (f v)
    | _ => none)

def edgeIn (ks : List Constraint) (u v : Val) : Res Bool :=
  match stateIn ks v with
  | .ok true => allTrue (ks.filterMap fun
      | .step _ f => some (f u v)
      | _ => none)
  | r => r

inductive InModel (c : Ctx) (xs : List Val) (ks : List Constraint) : Val → Prop
  | start {v} : v ∈ xs → stateIn ks v = .ok true → InModel c xs ks v
  | step {u v} : InModel c xs ks u → Follows c u v → edgeIn ks u v = .ok true → InModel c xs ks v

-- Even excluded starts and successors must satisfy all invariant slots.
-- Faults and gaps never act as filters. Deadlock uses the raw successors.
def boundary (c : Ctx) (v : Val) (r : Res Bool) : Prop :=
  r = .ok true ∨ (r = .ok false ∧ ∀ p ∈ preds c v, p = .verdict .holds)

def PlainSafe (c : Ctx) (xs : List Val) : Prop :=
  ∀ v, Reachable c xs v → diagnose c v = .ok none

def SafeC (c : Ctx) (xs : List Val) (ks : List Constraint) : Prop :=
  match ks with
  | [] => PlainSafe c xs
  | _ :: _ =>
    (∃ v ∈ xs, stateIn ks v = .ok true) ∧
    (∀ v ∈ xs, boundary c v (stateIn ks v)) ∧
    ∀ v, InModel c xs ks v → diagnose c v = .ok none ∧
      ∀ w, Follows c v w → boundary c w (edgeIn ks v w)

theorem empty_constraints (c xs) : SafeC c xs [] ↔ PlainSafe c xs := Iff.rfl

inductive Outcome where
  | safe
  | violation (trace : List Val) (failure : Failure)

-- Final state first. Only admitted paths can witness a mandatory failure.
def allowed (ks : List Constraint) : List Val → Prop
  | [] => False
  | [v] => stateIn ks v = .ok true
  | v :: u :: us => edgeIn ks u v = .ok true ∧ allowed ks (u :: us)

def Verdict (c : Ctx) (xs : List Val) (ks : List Constraint) : Outcome → Prop
  | .safe => SafeC c xs ks
  | .violation [] _ => False
  | .violation (v::vs) f =>
    IsTrace c xs (v::vs) ∧ (ks = [] ∨ allowed ks (v::vs)) ∧
    (∀ w ∈ vs, diagnose c w = .ok none) ∧ diagnose c v = .ok (some f)

structure Selection where
  plan : F0.Loading.Plan
  ctx : Ctx
  starts : List Val
  constraints : List Constraint

-- Canonical positions are zero based. A refines list has one setting
-- occurrence and can carry several independent obligations.
def omitted (p : F0.Loading.Plan) : List Setting :=
  let settings := p.view.metadata.excluded.map fun
    | (.set k .., i) => (k.text,i)
    | (_, i) => ("?",i)
  let refs := (p.pending.map fun r => ("refines",r.position)).eraseDups
  (settings ++ refs).mergeSort (fun a b => a.2 ≤ b.2)

abbrev Reader := Graph → String → Option Selection

-- The current source profile rejects restricted settings in prepare.
-- It never silently replaces nonempty constraints with an empty list.
def v2 (g : Graph) (m : String) : Option Selection := do
  let .ok p := F0.Loading.prepare g m | none
  let d ← SemSystemV2.lower p.view.graph m
  let .ready c xs := load d m | none
  return ⟨p,c,xs,[]⟩

/-- One statement schema. Only an independently pinned language reader
    may instantiate the first argument. Search strategy is absent. -/
def Statement (reader : Reader) (g : Graph) (m : String) (scope : Scope)
    (constraints : List Setting) (pending : List F0.Loading.Pending) (out : Outcome) : Prop :=
  ∃ s, reader g m = some s ∧ s.plan.source = g ∧
    scope.omitted = omitted s.plan ∧ pending = s.plan.pending ∧
    constraints = s.constraints.map Constraint.setting ∧
    (scope = .Full → s.plan.view.graph = s.plan.canonical ∧ pending = []) ∧
    s.starts ≠ [] ∧ checkAssumptions s.ctx s.ctx.frame.assumptions = none ∧
    Verdict s.ctx s.starts s.constraints out

-- The only draft specialization. Reader substitution changes this head.
abbrev Claim := Statement v2

theorem recover_full {g m scope ks pending} (h : Claim g m scope ks pending .safe)
    (empty : scope.omitted = []) :
    ∃ p, F0.Loading.prepare g m = .ok p ∧ pending = [] ∧ ks = [] ∧
      SemSystemV2.Safe p.canonical m := by
  obtain ⟨s,e,_,_,_,hk,full,_,_,verdict⟩ := h
  obtain ⟨same,nonePending⟩ := full ((full_iff _).mp empty)
  unfold v2 at e
  cases hp : F0.Loading.prepare g m with
  | error err => simp [hp] at e
  | ok p =>
    cases hd : SemSystemV2.lower p.view.graph m with
    | none => simp [hp,hd] at e
    | some d =>
      cases hl : load d m with
      | gap gap => simp [hp,hd,hl] at e
      | stop why => simp [hp,hd,hl] at e
      | ready c xs =>
        simp [hp,hd,hl] at e
        subst s
        refine ⟨p,rfl,nonePending,hk,?_⟩
        change p.view.graph = p.canonical at same
        rw [← same]
        apply (SemSystemV2.safe_iff hd).mpr
        unfold Safe
        rw [hl]
        exact verdict

end SourceDraft
