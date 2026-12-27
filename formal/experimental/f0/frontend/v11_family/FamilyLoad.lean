import FamilyReader

/-!
# Loading a model with an unknown number of atoms

After the environment, `assemble` compiles the function table, `assumptions` checks the source predicates,
and `launch` runs `init`. Keeping the predicates separate lets the proof use positivity of the domain.
`assemble` takes the compiler and the shape of the state as arguments so that both can be replaced
by equal functions that the kernel evaluates. `load_parts` says that the parts are the whole.
-/

namespace F0.V11.Family
open Surface
open SourceSem (Gap Res)

/-- The text of `loadWith` between the table of constructors and the assumptions. -/
def assemble (compiled : List Entry → M Prog) (shape : Nat → Ty × Bool) (plan : Loading.Plan)
    (extra : List (FilterKind × String)) (es : List ModelEntry) (env : Env) (defs : Defs) :
    Load (Program × Nat × List Nat × List Nat) := do
  let action := fun (key : String) => Load.of <| do
    let some (e, _) := SourceSem.setting es key | throw (.frame key)
    let some (o, a) := SourceSem.pair e | throw (.frame key)
    let some (i, f) := callable env.acts o.text a.text | throw (.name a.text)
    unless f.params.isEmpty do throw (.frame "action signature")
    pure (o.text, i, f.selfParam.isSome)
  let (owner, init, false) ← action "init" | .gap (.frame "init signature")
  let (owner', next, true) ← action "next" | .gap (.frame "next signature")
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
    compiled ([(true, init), (true, next)] ++
      (asms ++ invs ++ terminal.toList ++ maps ++ more).map (false, ·))
  let prog := { linked with defs }
  pure ({
      scope := coverageOf plan, prog, next, invariants := invs
      state := (shape d).1, bounded := (shape d).2
      deadlock := deadlock.enabled, terminal, starts := [] }, init, more, asms)

/-- Concrete requests evaluate the assumptions immediately. The family proof establishes
the same check separately, since its result may depend on positivity of the size. -/
def front (compiled : List Entry → M Prog) (shape : Nat → Ty × Bool) (plan : Loading.Plan)
    (extra : List (FilterKind × String)) (es : List ModelEntry) (env : Env) (defs : Defs) :
    Load (Program × Nat × List Nat) := do
  let (p, init, more, asms) ← assemble compiled shape plan extra es env defs
  assumptions p.prog 0 asms
  pure (p, init, more)

/-- Run `init` and give the program its starts. -/
def launch (p : Program) (init : Nat) (more : List Nat) : Load (Program × List Nat) :=
  match run p.prog budget [] (.call init []) with
  | .gap g => .gap g
  | .done _ true => .stop .initFault
  | .done [] false => .stop .emptyStart
  | .done vs false => .ok ({ p with starts := compact vs }, more)

theorem Load.assoc {α β γ} (x : Load α) (f : α → Load β) (g : β → Load γ) :
    ((x >>= f) >>= g) = x >>= fun a => f a >>= g := by cases x <;> rfl

theorem Load.halt {α β} (g : Gap) (f : α → Load β) : ((.gap g : Load α) >>= f) = .gap g := rfl

theorem Load.next {α β} (a : α) (f : α → Load β) : ((pure a : Load α) >>= f) = f a := rfl

theorem Load.branch {α β} {c : Prop} [Decidable c] {a b : Load β} {x y : Load α} {f : α → Load β} (h : a = x >>= f)
    (k : b = y >>= f) : (if c then a else b) = (if c then x else y) >>= f := by split <;> assumption

theorem Load.congr {α β} {x : Load α} {f g : α → Load β} (h : ∀ a, f a = g a) : (x >>= f) = x >>= g := by
  rw [funext h]

theorem load_parts {dom plan m extra x all model gs env defs}
    (h1 : SourceSem.entryItems plan.view.graph = .ok (x, all))
    (h2 : SourceSem.itemsRead (all.filter (!isTest ·)) = .ok ())
    (h3 : SourceSem.selectModel m (all.filter (!isTest ·)) = .ok model)
    (h4 : SourceSem.entriesRead ((entriesOf model).filter (!isTerminal ·)) = .ok ())
    (h5 : Wide.environment dom (all.filter (!isTest ·)) (entriesOf model) = .ok (gs, env))
    (h6 : defsOf env = .ok defs)
    (h7 : constBounds defs gs env.consts = .ok ()) :
    Wide.loadWith dom plan m extra =
      (assemble (Wide.link dom env) (fun d => (erase defs depth (.data d), holdsRange defs typeDepth [] (.data d)))
        plan extra (entriesOf model) env defs >>= fun (p, init, more, asms) => do
          assumptions p.prog 0 asms
          launch p init more) := by
  have pre : ∀ {α} (a : α) (f : α → Load (Program × List Nat)), (Load.ok a >>= f) = f a := fun _ _ => rfl
  have e1 : Load.of (ofRes (SourceSem.entryItems plan.view.graph)) = .ok (x, all) := by rw [h1]; rfl
  have e2 : Load.of (readableItems (all.filter (!isTest ·))) = .ok () := by
    unfold readableItems
    rw [h2]
    rfl
  have e3 : Load.of (ofRes (SourceSem.selectModel m (all.filter (!isTest ·)))) = .ok model := by rw [h3]; rfl
  have e4 : Load.of (ofRes (SourceSem.entriesRead ((entriesOf model).filter (!isTerminal ·)))) = .ok () := by rw [h4]; rfl
  have e6 : Load.of (defsOf env) = .ok defs := by rw [h6]; rfl
  delta Wide.loadWith
  simp only [e1, e2, e3, e4, h5, e6, h7, pre]
  clear h1 h2 h3 h4 h5 h6 h7 e1 e2 e3 e4 e6 pre
  delta assemble
  dsimp only
  rw [Load.assoc]
  refine Load.congr fun ⟨owner, init, b⟩ => ?_
  cases b
  case true => rfl
  dsimp only
  rw [Load.assoc]
  refine Load.congr fun ⟨owner', next, b⟩ => ?_
  cases b
  case false => rfl
  refine Load.branch rfl ?_
  generalize declAt env owner = place
  cases place
  case none => rfl
  dsimp only
  rw [Load.assoc]
  refine Load.congr fun d => ?_
  cases d
  case atoms => rfl
  case variant => rfl
  dsimp only
  iterate 8 (rw [Load.assoc]; refine Load.congr fun _ => ?_)
  rfl

end F0.V11.Family
