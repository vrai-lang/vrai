import RenameEager

/-!
# Load-time checks for whole quantifiers

The loaded program retains its starts, but not the indices of the
assumptions or the initializer. Recover those from the same source and
use the eager function and action tables. Replay the bindings before
running either entry point.
-/

namespace F0.V11.Rename.Eager

structure Inputs where
  env : Env
  decls : List Given
  init : Nat
  preds : List Nat

def inputs (g : Surface.Graph) (m : String) : Option Inputs := do
  let .ok (plan, []) := prepare g m | none
  let .ok (_, all) := SourceSem.entryItems plan.view.graph | none
  let items := all.filter (!isTest ·)
  let .ok model := SourceSem.selectModel m items | none
  let es := entriesOf model
  let .ok (gs, env) := environment items es | none
  let (e, _) ← SourceSem.setting es "init"
  let (owner, name) ← SourceSem.pair e
  let (i, _) ← callable env.acts owner.text name.text
  let .ok fs := listAt es "assumptions" | none
  let asms ← fs.mapM fun a => do
    let f ← SourceSem.bare a
    (functionNamed env "" f.text).toOption
  return ⟨env, gs, i, asms⟩

/-- The ordinary environment fixes dependency order and types. Rebuild
the values from scratch. Later bindings see only earlier replayed values. -/
def values (env : Env) (gs : List Given) : List (String × Ty × V) → Option (List V)
  | [] => some []
  | (x, t, _) :: tail => do
    let g ← gs.find? (·.name == x)
    let .ok c := (elaborator elabFuel env).check [] t g.value | none
    let .ok p := link env (coreCalls budget c) | none
    let .ok v := eval (compiled p) budget [] (expr depth c) | none
    let next := { env with consts := env.consts ++ [(x, t, v)]
                           waiting := env.waiting.filter (· != x) }
    return v :: (← values next gs tail)

def bindings (i : Inputs) : Option (List V) :=
  values { i.env with consts := [], waiting := i.decls.map (·.name) } i.decls i.env.consts

def expected (i : Inputs) : List V := i.env.consts.map (·.2.2)

def test (p : Program) (i : Inputs) : Bool :=
  match bindings i with
  | none => false
  | some vs =>
    if !(V.list vs).same (.list (expected i)) then false else
    match assumptions (compiled p.prog) 0 i.preds with
    | .ok () =>
      match run (compiled p.prog) budget [] (.call i.init []) with
      | .done ws false => (V.list (compact ws)).same (.list p.starts)
      | _ => false
    | _ => false

def startCheck (g : Surface.Graph) (m : String) : Bool :=
  match read g m, inputs g m with
  | .ok (p, _), some i => test p i
  | _, _ => false

def Startup (g : Surface.Graph) (m : String) : Prop :=
  ∃ p fs i, read g m = .ok (p, fs) ∧ inputs g m = some i ∧
    bindings i = some (expected i) ∧ assumptions (compiled p.prog) 0 i.preds = .ok () ∧
    ∃ ws, run (compiled p.prog) budget [] (.call i.init []) = .done ws false ∧ compact ws = p.starts

theorem startup {g m} (h : startCheck g m = true) : Startup g m := by
  unfold startCheck at h
  split at h <;> try contradiction
  rename_i p fs i source args
  refine ⟨p, fs, i, source, args, ?_⟩
  unfold test at h
  split at h <;> try contradiction
  rename_i vs e
  split at h <;> try contradiction
  rename_i eq
  simp [same_iff] at eq
  split at h <;> try contradiction
  rename_i asms
  split at h <;> try contradiction
  rename_i ws init
  exact ⟨by rw [e, eq], asms, ws, init, V.list.inj (same_iff.mp h)⟩

end F0.V11.Rename.Eager
