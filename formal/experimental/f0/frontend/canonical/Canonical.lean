import LoadingStart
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
    | .ready ctx xs => .ok ⟨p,m,ctx,xs⟩

def Context.Safe (c : Context) : Prop :=
  ∀ v, Reachable c.ctx c.starts v → diagnose c.ctx v = .ok none

def Context.Violation (c : Context) (tr : List Val) (f : Failure) : Prop :=
  match tr with
  | [] => False
  | w :: rest => IsTrace c.ctx c.starts (w :: rest) ∧
      (∀ v ∈ rest, diagnose c.ctx v = .ok none) ∧ diagnose c.ctx w = .ok (some f)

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
  cases eq
  refine ⟨?_, rfl⟩
  unfold Loading.prepare at hp
  simp only [bind, Except.bind, pure, Except.pure] at hp
  repeat' first | contradiction | (cases hp; rfl) | split at hp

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
