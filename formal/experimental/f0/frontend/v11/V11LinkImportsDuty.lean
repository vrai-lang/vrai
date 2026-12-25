import V11LinkImports

/-!
# What a fair request owes besides fairness

`readR` leaves a request open if its spec states a fairness condition. The rest of what it asks is that of every
other request: `Refined.Holds` over the same states and steps. `duty` gives the map and the actions of such a
request, compiled as `place` does it, and `Owes` says that this part holds. It is no verdict on the request. What is
left is that a fair behavior of the model maps to a fair one of the spec.

For that part, `Duty.act` runs one action by its name, of the model or of the spec, and `Follows` relates an action of
the one to an action of the other at a state.
-/

namespace F0.V11.Import
open Surface
open SourceSem (Res)
open F0.Canonical (Coverage)
open F0.V11.Compose (BoundQ)

/-- `r` runs what `q` names. This is `Refined.Runs` without its condition on the fairness of the spec. -/
structure Runs (r : Refined) (env : V11.Env) (owner : String) (q : Request) : Prop where
  place : r.at_ = q.at_
  points : entryPoints env owner q = .ok (r.map, r.init, r.next, r.image)
  table : ∃ defs linked, defsOf env = .ok defs ∧ link env (rootsOf r.map r.init r.next) = .ok linked ∧
    r.table = { linked with defs }

/-- One request with the environment that its functions come from. -/
structure Duty where
  request : Request
  owner : String
  env : V11.Env
  defs : Defs
  refined : Refined

/-- Request `k` of a graph that `readR` reads. `k` is its place there. -/
def duty (g : Graph) (m : String) (k : Occurrence) : Option Duty :=
  match requests g m, prepare g m with
  | .ok qs, .ok (plan, _) => match qs.find? (·.at_ == k), scene plan m with
    | some q, .ok (env, defs, owner) => match entryPoints env owner q with
      | .ok (map, init, next, image) => match link env (rootsOf map init next) with
        | .ok p => some ⟨q, owner, env, defs, ⟨q.at_, { p with defs }, map, init, next, image⟩⟩
        | .error _ => none
      | .error _ => none
    | _, _ => none
  | _, _ => none

/-- The duty is that of the request which the source writes there, in the environment of the model. -/
theorem duty_runs {g m k d} (h : duty g m k = some d) : ∃ qs plan fs, requests g m = .ok qs ∧
    d.request ∈ qs ∧ d.request.at_ = k ∧ prepare g m = .ok (plan, fs) ∧ Reads plan m d.env d.owner ∧
      Runs d.refined d.env d.owner d.request := by
  unfold duty at h
  split at h <;> try contradiction
  rename_i qs plan fs read prepared
  split at h <;> try contradiction
  rename_i q env defs owner found s
  split at h <;> try contradiction
  rename_i points
  split at h <;> try contradiction
  rename_i linked e
  cases h
  obtain ⟨reads, types⟩ := scene_reads s
  have there : (q.at_ == k) = true := List.find?_some (p := fun q : Request => q.at_ == k) found
  exact ⟨qs, plan, fs, read, List.mem_of_find?_eq_some found, eq_of_beq there, prepared, reads,
    rfl, points, defs, linked, types, e, rfl⟩

/-- Request `k` holds but for the fairness of its spec. `k` is a place of the flat model. -/
def Owes (g : Graph) (m : String) (k : Occurrence) : Prop :=
  ∃ f n c scope j d, flatten g m = .ok f ∧ BoundQ f.graph m .finite scope n c ∧ n.request j = some k ∧
    (j, .fair) ∈ c.standings ∧ duty n.graph m j = some d ∧ d.refined.Holds c.steps

/-! ## One action -/

/-- Every state that action `a` of `owner` gives from `v`. None means that it is not enabled. -/
def Duty.act (d : Duty) (owner a : String) (v : V) : Res (List V) :=
  match callable d.env.acts owner a with
  | none => .gap (.name a)
  | some (i, _) => match link d.env [(true, i)] with
    | .error e => .gap e
    | .ok p => (run { p with defs := d.defs } budget [] (.call i [.lit v])).whole

/-- At state `v`: if action `b` of the spec can change the image, then action `a` of the model can run. And every
step of `a` maps to a step of `b` that changes the image. -/
def Duty.Follows (d : Duty) (a b : String) (v : V) : Prop :=
  ∃ image ws us, d.refined.imageOf v = .ok image ∧ d.act d.owner a v = .ok ws ∧
    d.act d.request.target b image = .ok us ∧ ((∃ u ∈ us, u ≠ image) → ws ≠ []) ∧
      ∀ w ∈ ws, ∃ u ∈ us, d.refined.imageOf w = .ok u ∧ u ≠ image

/-- At state `v` action `b` of the spec can change the image, and so can action `a` of the model. So a behavior that
stays at `v` for good is fair to neither. -/
def Duty.Waits (d : Duty) (a b : String) (v : V) : Prop :=
  ∃ image w ws u us, d.refined.imageOf v = .ok image ∧ d.act d.owner a v = .ok (w :: ws) ∧ w ≠ v ∧
    d.act d.request.target b image = .ok (u :: us) ∧ ∀ x ∈ u :: us, x ≠ image

end F0.V11.Import
