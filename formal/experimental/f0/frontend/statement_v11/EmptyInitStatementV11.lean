import SourceStatementV11

/-!
# Zero generated initial candidates

Unsigned and experimental. A statement about the initializer of a stateful
model, before any constraint is applied. It says nothing about safety or a
test result. In particular a nonempty list filtered down to nothing cannot
supply this proof. Only the position of the expectation matters here.
-/
namespace EmptyInitStatementV11
open Surface F0.V11
open F0.Loading (Plan)
open SourceDraft (Setting omitted)

/-- The inputs to the last two checks in `loadWith`. No starts have been
installed in the program yet. -/
structure Start where
  base : Program
  init : Nat
  extra : List Nat
  predicates : List Nat

/-- Expose the point immediately after linking. `loader` below checks this
factorization against the original loader by definitional equality. -/
def through {α : Type} (plan : Plan) (m : String) (extra : List (FilterKind × String))
    (k : Start → Load α) : Load α := do
  let (_, all) ← Load.of (ofRes (SourceSem.entryItems plan.view.graph))
  -- The plan keeps every item, so a claim is still about the graph as written.
  let items := all.filter (!isTest ·)
  Load.of (readableItems plan.source items)
  let model ← Load.of (ofRes (SourceSem.selectModel m items))
  let es := entriesOf model
  Load.of (ofRes (SourceSem.entriesRead (es.filter (!isTerminal ·))))
  let (gs, env) ← environment items es
  let defs ← Load.of (defsOf env)
  constBounds defs gs env.consts
  let (owner, init, false) ← stateAction env es "init" | .gap (.frame "init signature")
  let (owner', next, true) ← stateAction env es "next" | .gap (.frame "next signature")
  if owner != owner' then .gap (.frame "init and next owners") else
  let some d := declAt env owner | .gap (.name owner)
  let .struct _ ← Load.of (decl env d) | .gap (.frame "state type")
  for (acts, i) in [(env.acts, init), (env.acts, next)] do
    let some c := nth acts i | .gap (.frame "state type")
    let t ← Load.of (result env owner c.item)
    if !sameTy depth t (.data d) then .gap (.frame "state type")
  let asms ← Load.of <| do
    (← listAt es "assumptions").mapM fun e => match SourceSem.bare e with
      | some f => functionNamed env "" f.text
      | none => throw (.frame "assumption name")
  let invs ← Load.of <| do
    (← listAt es "invariants").mapM fun e => match SourceSem.pair e with
      | some (o, f) => if o.text == owner then functionNamed env owner f.text
        else throw (.frame "invariant owner")
      | none => throw (.frame "invariant path")
  let deadlock ← Load.of <| match SourceSem.settingAt es "deadlock" with
    | none => pure Scope.DeadlockPolicy.absent
    | some (j, .mk (.bool b) s, _) => pure (.explicit j b s)
    | some (_, .mk _ s, _) => no "deadlock" s
  let terminal ← Load.of <| match SourceSem.settingAt es "terminal" with
    | none => pure none
    | some (_, e, s) => do
      unless deadlock.enabled do no "terminal without deadlock" s
      let some (o, f) := SourceSem.pair e | no "terminal path" s
      unless o.text == owner do no "terminal owner" s
      some <$> functionNamed env owner f.text
  -- A pending refinement is not proved here, but its map must still have a meaning.
  let maps ← Load.of <| plan.pending.mapM fun r => match r.request.map.segments with
    | [o, f] => match callable env.funcs o.text f.text with
      | some (i, _) => pure i
      | none => throw (.name f.text)
    | _ => throw (.frame "refinement map")
  let more ← Load.of (extra.mapM fun (kind, name) => predicateNamed env owner name kind)
  let linked ← Load.of <|
    linkModel env ([(true, init), (true, next)] ++
      (asms ++ invs ++ terminal.toList ++ maps ++ more).map (false, ·))
  let prog := { linked with defs }
  k ⟨{
      scope := coverageOf plan, prog, next, invariants := invs
      state := erase defs depth (.data d), bounded := holdsRange defs typeDepth [] (.data d)
      deadlock := deadlock.enabled, terminal, starts := [] }, init, more, asms⟩

def generate (s : Start) : Run := run s.base.prog budget [] (.call s.init [])

def finish (s : Start) : Load (Program × List Nat) := do
  assumptions s.base.prog 0 s.predicates
  match generate s with
  | .gap g => .gap g
  | .done _ true => .stop .initFault
  | .done [] false => .stop .emptyStart
  | .done vs false => pure ({ s.base with starts := compact vs }, s.extra)

theorem loader (plan m extra) : loadWith plan m extra = through plan m extra finish := rfl

def requests (fs : List Filter) := fs.map fun f => (f.kind, f.name)

def atInit {α : Type} (g : Graph) (m : String) (k : Start → Load α) : Load α :=
  match prepare g m with
  | .error why => .gap (.frame why)
  | .ok (plan, fs) => through plan m (requests fs) k

/-- Use the same graph identity as `readC`. Both actions and exactly one
expectation must be present after linking imports and composing the model. -/
def expectPosition (g : Graph) (m : String) : Option Nat := do
  let paths := g.files.map (·.path)
  guard (paths.contains g.entry && distinct paths && g.models.contains m && distinct g.models)
  let .ok (_, _, _, es) := canonical g m | none
  guard (es.any (sets ["init"]) && es.any (sets ["next"]))
  let [(_, pos)] := es.zipIdx.filter (sets ["expect"] ·.1) | none
  return pos

def describes (g : Graph) (m : String) (pos : Nat) (ks : List Setting) : Bool :=
  match prepare g m with
  | .error _ => false
  | .ok (p, fs) => decide (expectPosition g m = some pos) &&
      decide (ks = SourceStatementV11.slots fs) && p.pending.isEmpty &&
      decide (omitted p = [("expect", pos)])

/-- Reaching the same continuation for every result type binds the proof to
the actual linked program, initializer and list of assumptions. A loader
refusal, even one with the right stop code, cannot produce this equality. -/
structure Describes (g : Graph) (m : String) (pos : Nat) (ks : List Setting)
    (p : Plan) (fs : List Filter) (s : Start) : Prop where
  prepared : prepare g m = .ok (p, fs)
  source : p.source = g
  inherited : expectPosition g m = some pos
  constraints : ks = SourceStatementV11.slots fs
  pending : p.pending = []
  omissions : omitted p = [("expect", pos)]
  linked : ∀ (α : Type) (k : Start → Load α), atInit g m k = k s
  held : assumptions s.base.prog 0 s.predicates = .ok ()
  generated : generate s = .done [] false

/-- The ordinary loader stops specifically in its zero-candidate branch.
This implication is only used in the forward direction. -/
theorem Describes.stopped {g m pos ks p fs s} (d : Describes g m pos ks p fs s) :
    loadWith p m (requests fs) = .stop .emptyStart := by
  have reached := d.linked _ finish
  simp only [atInit, d.prepared] at reached
  rw [loader, reached]
  simp only [finish, d.held, d.generated] <;> rfl

def Claim (g : Graph) (m : String) (pos : Nat) (ks : List Setting) : Prop :=
  ∃ p fs s, Describes g m pos ks p fs s ∧ loadWith p m (requests fs) = .stop .emptyStart

theorem certify {g m pos ks} (s : Start) (scope : describes g m pos ks = true)
    (linked : ∀ (α : Type) (k : Start → Load α), atInit g m k = k s)
    (held : assumptions s.base.prog 0 s.predicates = .ok ())
    (generated : generate s = .done [] false) : Claim g m pos ks := by
  unfold describes at scope
  split at scope
  · cases scope
  rename_i p fs prep
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at scope
  obtain ⟨⟨⟨inherited, slots⟩, pending⟩, omissions⟩ := scope
  have d : Describes g m pos ks p fs s :=
    ⟨prep, prepare_source prep, inherited, slots, pending, omissions, linked, held, generated⟩
  exact ⟨p, fs, s, d, d.stopped⟩

end EmptyInitStatementV11
