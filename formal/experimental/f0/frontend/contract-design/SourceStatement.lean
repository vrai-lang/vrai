import Canonical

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

-- List.mergeSort gets stuck on Classical.choice during kernel replay.
-- Preserve ties in the original order and count each refines slot once.
private def insertSetting (x : Setting) : List Setting → List Setting
  | [] => [x]
  | y :: ys => if x.2 ≤ y.2 then x :: y :: ys else y :: insertSetting x ys

def orderedOmissions (settings refs : List Setting) : List Setting :=
  (settings ++ refs.eraseDups).foldr insertSetting []

-- Canonical positions are zero based. A refines list has one setting
-- occurrence and can carry several independent obligations.
def omitted (p : F0.Loading.Plan) : List Setting :=
  let settings := p.view.metadata.excluded.map fun
    | (.set k .., i) => (k.text,i)
    | (_, i) => ("?",i)
  orderedOmissions settings (p.pending.map fun r => ("refines",r.position))

-- The only profile under review. Nonempty filter slots cannot be inhabited.
-- Both conclusions use the resolved frame, occurrences and starts of this read.
def Claim (g : Graph) (m : String) (scope : Scope) (constraints : List Setting)
    (pending : List F0.Loading.Pending) (out : Outcome) : Prop :=
  ∃ c, F0.Canonical.read g m = .ok c ∧ c.plan.source = g ∧
    scope.omitted = omitted c.plan ∧ pending = c.plan.pending ∧ constraints = [] ∧
    (scope = .Full → c.coverage = .full ∧ c.plan.view.graph = c.plan.canonical ∧ pending = []) ∧
    c.starts ≠ [] ∧ checkAssumptions c.ctx c.ctx.frame.assumptions = none ∧
    match out with
    | .safe => c.Safe
    | .violation tr f => c.Violation tr f

theorem refuse_constraints {g m scope k ks pending out} :
    ¬ Claim g m scope (k :: ks) pending out := by
  rintro ⟨_,_,_,_,_,eq,_⟩
  cases eq

theorem recover_full {g m scope ks pending} (h : Claim g m scope ks pending .safe)
    (empty : scope.omitted = []) :
    pending = [] ∧ ks = [] ∧ F0.Canonical.Safe g m .full := by
  obtain ⟨c,e,_,_,_,hk,full,_,_,verdict⟩ := h
  obtain ⟨coverage,_,nonePending⟩ := full ((full_iff _).mp empty)
  exact ⟨nonePending,hk,c,⟨e,coverage⟩,verdict⟩

end SourceDraft
