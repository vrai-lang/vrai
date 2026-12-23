import CanonicalEval
import SemSystemV2

namespace F0.Canonical
open Surface SourceSem

-- The V2 graph traversal is private and asks the frozen reader for a frame.
-- Apply the same dispatch primitive directly to the resolved state methods.
private def method (ctx : Ctx) (f : FnItem) : Option FnItem := do
  let bound := f.params.map fun | .mk n .. => n.text
  let .mk [] e s := f.body | return f
  let rewritten ← match e with
    | .mk (.match_ x arms) _ => SemSystemV2.dispatch ctx bound x arms
    | .mk (.quant q bs (.mk [] (.mk (.match_ x arms) _) t)) u => do
      let names ← bs.mapM fun | .mk p _ _ => patternName p
      let inner ← SemSystemV2.dispatch ctx (names ++ bound) x arms
      pure (Expr.mk (.quant q bs (.mk [] inner t)) u)
    | _ => some e
  return {f with body := .mk [] rewritten s}

def elaborate (ctx : Ctx) : Option Ctx := do
  let fr := ctx.frame
  let methods ← fr.methods.mapM (method ctx)
  let init ← method ctx fr.init
  let next ← method ctx fr.next
  let requests ← fr.requests.mapM fun (o,f) => do pure (o, ← method ctx f)
  return {ctx with frame := {fr with methods,init,next,requests}}

inductive Coverage where
  | full
  | projected (excluded : List (String × Nat)) (pending : List (Nat × List String × List String))
  deriving DecidableEq

structure Context where
  plan : Loading.Plan
  model : String
  ctx : Ctx
  starts : List Val

def Context.coverage (c : Context) : Coverage :=
  let excluded := c.plan.view.metadata.excluded.map fun
    | (.set key .., i) => (key.text,i)
    | (_, i) => ("?",i)
  let pending := c.plan.pending.map fun r =>
    (r.position, r.request.spec.segments.map (·.text), r.request.map.segments.map (·.text))
  match excluded,pending with
  | [],[] => .full
  | _,_ => .projected excluded pending

inductive Refusal where
  | admission (why : String)
  | gap (why : Gap)
  | stop (why : LoadStop)

/-- Every declaration a bare word in a body can mean. The engine picks a
constructor by the expected type. The frozen `resolveName` and `ctorCall?`
take the first match, so they agree only when these names are distinct.
Linked names carry their file, and the linker settles the bare ones. -/
def names (f : SourceSem.Frame) : List String :=
  f.consts.map (·.1) ++ f.functions.map (·.name.text) ++ f.variants.flatMap (·.2) ++
    f.domains.flatMap (·.2)

/-- The sole engine entry point. Contexts carry the original graph, canonical
selection, effective settings and pending requests through their plan. -/
def read (g : Graph) (m : String) : Except Refusal Context :=
  let paths := g.files.map (·.path)
  if !(paths.contains g.entry && decide paths.Nodup &&
      g.models.contains m && decide g.models.Nodup) then .error (.admission "graph identity") else
  match Loading.prepare g m with
  | .error e => .error (.admission e)
  | .ok p =>
    match Loading.loadPlanWith elaborate p m with
    | .gap e => .error (.gap e)
    | .stop e => .error (.stop e)
    | .ready _ [] => .error (.stop .emptyStart)
    | .ready ctx xs =>
      if (names ctx.frame).Nodup then .ok ⟨p,m,ctx,xs⟩ else .error (.admission "ambiguous name")

/-- Only previously unsupported constructs can extend a step. Keep
completed steps (including branch faults), and never retry a fuel gap. -/
def Context.transition (c : Context) (v : Val) : Run :=
  match step c.ctx v with
  | .gap (.construct "method" _) | .gap (.construct "field read" _)
  | .gap (.construct "set difference" _) =>
    match Loading.declarations c.plan c.ctx with
    | .ok ds => Eval.stepWith c.ctx ds v
    | .gap g => .gap g
    | .fault => .gap (.frame "declarations")
  | result => result

def Context.diagnostic (c : Context) (v : Val) : Res (Option Failure) :=
  match diagnose c.ctx v with
  | .gap (.construct _ _) => do
    Eval.diagnostic c.ctx (← Loading.declarations c.plan c.ctx) v (c.transition v)
  | result => result

theorem completed {c : Context} {v f} (h : diagnose c.ctx v = .ok f) :
    c.diagnostic v = .ok f := by
  unfold Context.diagnostic
  rw [h]

def Context.edges (c : Context) (v : Val) :=
  match c.transition v with
  | .done ws _ => dedup ws
  | .gap _ => []

inductive Reached (c : Context) : Val → Prop where
  | start : v ∈ c.starts → Reached c v
  | step : Reached c v → w ∈ c.edges v → Reached c w

def Context.path (c : Context) : List Val → Prop
  | [] => False
  | [v] => v ∈ c.starts
  | w :: v :: vs => c.path (v :: vs) ∧ w ∈ c.edges v

def Context.Safe (c : Context) : Prop :=
  ∀ v, Reached c v → c.diagnostic v = .ok none

def Context.Violation (c : Context) (tr : List Val) (f : Failure) : Prop :=
  match tr with
  | [] => False
  | w :: rest => c.path (w :: rest) ∧
      (∀ v ∈ rest, c.diagnostic v = .ok none) ∧ c.diagnostic w = .ok (some f)

theorem edges_completed {c : Context} {v f} (h : diagnose c.ctx v = .ok f) :
    c.edges v = successors c.ctx v := by
  unfold Context.edges Context.transition successors
  cases eq : step c.ctx v with
  | done => rfl
  | gap => simp [diagnose, eq] at h

theorem preserveSafe {c : Context}
    (ok : ∀ v, Reachable c.ctx c.starts v → diagnose c.ctx v = .ok none) :
    c.Safe := by
  have prior : ∀ v, Reached c v → Reachable c.ctx c.starts v := by
    intro v hv
    induction hv with
    | start h => exact .start h
    | step _ edge ih =>
      rw [edges_completed (c := c) (ok _ ih)] at edge
      exact .step ih edge
  exact fun v h => completed (ok v (prior v h))

theorem preservePath {c : Context} : ∀ {tr}, IsTrace c.ctx c.starts tr →
    (∀ v ∈ tr.tail, diagnose c.ctx v = .ok none) → c.path tr
  | [], h, _ => h
  | [_], h, _ => h
  | _::v::vs, h, clean => by
    refine ⟨preservePath h.1 (fun w hw => clean w ?_), ?_⟩
    · exact List.mem_cons_of_mem _ hw
    · rw [edges_completed (c := c) (clean v (by simp))]
      exact h.2

def Bound (g : Graph) (m : String) (scope : Coverage) (c : Context) : Prop :=
  read g m = .ok c ∧ c.coverage = scope

def Safe (g : Graph) (m : String) (scope : Coverage) : Prop :=
  ∃ c, Bound g m scope c ∧ c.Safe

def Violation (g : Graph) (m : String) (scope : Coverage) (tr : List Val) (f : Failure) : Prop :=
  ∃ c, Bound g m scope c ∧ c.Violation tr f

theorem safe_iff {g m scope c} (h : Bound g m scope c) :
    Safe g m scope ↔ c.Safe := by
  constructor
  · rintro ⟨d,hd,p⟩
    have eq := Except.ok.inj (hd.1.symm.trans h.1)
    exact eq ▸ p
  · exact fun p => ⟨c,h,p⟩

theorem violation_iff {g m scope c} (h : Bound g m scope c) (tr f) :
    Violation g m scope tr f ↔ c.Violation tr f := by
  constructor
  · rintro ⟨d,hd,p⟩
    have eq := Except.ok.inj (hd.1.symm.trans h.1)
    exact eq ▸ p
  · exact fun p => ⟨c,h,p⟩

theorem identity {g m scope c} (h : Bound g m scope c) :
    c.plan.source = g ∧ c.model = m := by
  have eq := h.1
  unfold read at eq
  dsimp only at eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  rename_i p hp
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  cases eq
  refine ⟨?_, rfl⟩
  unfold Loading.prepare at hp
  simp only [bind, Except.bind, pure, Except.pure] at hp
  repeat' first | contradiction | (cases hp; rfl) | split at hp

/-- An admitted frame never declares one name twice. -/
theorem unambiguous {g m scope c} (h : Bound g m scope c) : (names c.ctx.frame).Nodup := by
  have eq := h.1
  unfold read at eq
  dsimp only at eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  rename_i distinct
  cases eq
  exact distinct

def accepts (g : Graph) (m : String) (scope : Coverage) (count : Nat) : Bool :=
  match read g m with
  | .error _ => false
  | .ok c => decide (c.coverage = scope ∧ c.starts.length = count ∧ 0 < count)

def Initialized (g : Graph) (m : String) (scope : Coverage) (count : Nat) : Prop :=
  ∃ c, Bound g m scope c ∧ c.starts.length = count ∧ 0 < count

theorem initialized {g m scope count} (h : accepts g m scope count = true) :
    Initialized g m scope count := by
  unfold accepts at h
  split at h <;> try contradiction
  rename_i c eq
  obtain ⟨s,n,k⟩ := of_decide_eq_true h
  exact ⟨c,⟨eq,s⟩,n,k⟩

end F0.Canonical
