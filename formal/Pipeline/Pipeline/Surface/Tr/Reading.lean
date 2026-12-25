import Pipeline.Surface.Diff
import Pipeline.Surface.Erase
import Pipeline.Surface.Tr.FxAlpha
import Pipeline.Surface.Tr.IRDiff
import Pipeline.Surface.Tr.FxRefine
import Pipeline.Surface.Tr.Sym
import Pipeline.Surface.Tr.Accept

/-!
# The translator's reading of a model, for the IR diff (F0019 S4e)

`trReading` is `Diff.readingOf` on the translator: from the exporter's source graph, `check`
records the model and the translator gives it (`trFull`, read by `Tr.reading`), or its effect
form (`trFx`) with its handler substituted, with the state's predicates (`predsOf`).
-/

namespace Pipeline.Surface.Tr

open TypedTLA

/-- The translator's reading of a model's effect form, its handler substituted
(`Diff.Reading.fx`). Its state has another layout, so no predicate of a step. -/
def Reading.ofTrFx (st0 : _root_.Surface.Check.St) (t : TFx) : E Reading := do
  checkSubstitution t.F
  let st := fxSt st0 (← boundOf st0) none
  let isTypes (n : String) : Bool := n == typesName || n == handlerTypesName
  return { model := t.F.subst, state := t.state
           preds := (predsOf st t.W).1.map fun (n, φ) => (n, fxMap <$> φ)
           invNames := t.invNames.filter (!isTypes ·)
           types := (t.invNames.zip t.F.subst.invs).filterMap fun (n, φ) =>
             if isTypes n then some φ else none
           place := splitV t.carrier t.fields }

/-- `check`'s state of model `m` of a source graph's entry, and `elab`'s tree of the entry. -/
def front (g : _root_.Surface.Graph) (m : String) : E (_root_.Surface.Check.St × E File) := do
  let some entry := g.files.head? | throw "no entry file"
  return (← Front.run g m, SurfaceErase.file entry.ast)

/-- The models of a source graph's entry file, from the parser's tree. -/
def graphModels (g : _root_.Surface.Graph) : List String :=
  match g.files.head? with
  | some entry => entry.ast.items.filterMap fun
    | .model m => some m.name.text
    | _ => none
  | none => []

/-- **The reading the diff is asked for, from the translator** (`Diff.readingOf`). -/
def trReading (fx : Bool) (g : _root_.Surface.Graph) (m : String) : E Reading := do
  let (st, file) ← front g m
  if fx then Reading.ofTrFx st (← trFx st (← file) m)
  else
    let t ← trFull st
    disciplineOf st file m
    reading st t

/-!
## Declarations with no value

spock computes every constant and range bound before it explores, and refuses a model where one
has no value or is outside its declared type, read or not. The translator reads a constant only
where an expression names it, and a bound only to check a value against it: under an empty set,
`None`, another variant, or in a type no state has, it never does. So the verdict front end reads
each of them by itself (`Frontend.checked`).
-/

/-- The value of the closed term `e`, the model refused where it has none. -/
def closedValue (what : String) (e : TypedTLA.Expr) : E Val :=
  match evalM Pipeline.Surface.elabCfg .empty (fun _ => none) e with
  | .ok v => pure v
  | .err => throw s!"translator: {what} has no value"

/-- Constant `key` has a value of its declared type. -/
def constValue (st : _root_.Surface.Check.St) (key : String) : E Unit := do
  let some d := st.consts.get? key | throw s!"translator: no constant {key}"
  let some v := d.value | throw s!"translator: the constant {key} has no value"
  let some c := st.constTys.get? key | throw s!"translator: the constant {key} has no type"
  let some τ := Front.lay st Front.layDepth c
    | throw s!"translator: the constant {key} has a type `elab` does not lay out"
  let cx : Cx := { st, unit := d.valueUnit, fn := "const", consts := [key] }
  let read : SOpen .empty := fun Γ => return ⟨τ, ← trDest 1000 .empty Γ cx c τ v⟩
  let _ ← closedValue s!"the constant {key}" (← read (fun _ => none)).tm.e
  -- The ranges and `Nat` of its declared type, as the state's (`tyOk`).
  if let some p ← tyOk (Φ := .empty) cx d.unit 400 c read then
    unless Pipeline.isTrue (evalM Pipeline.Surface.elabCfg .empty (fun _ => none)
        (← p (fun _ => none)).e) do
      throw s!"translator: the constant {key} is outside its declared type"

/-- The range bound `key` has a value. -/
def boundValue (st : _root_.Surface.Check.St) (key : String) : E Unit := do
  let (t, _) ← trBound 1000 .empty (fun _ => none) { st, unit := 0, fn := "bound" } key
  let _ ← closedValue s!"the range bound {key}" t.e

/-- Every constant and range bound `check` recorded has a value. -/
def declaredValues (st : _root_.Surface.Check.St) : E Unit := do
  st.constOrder.forM (constValue st)
  (st.boundExprs.toList.map Prod.fst).forM (boundValue st)

/-- `r`, refused where `ok` refuses, after every refusal of its own. -/
def thenRequire {α : Type} (ok : E Unit) (r : E α) : E α := do
  let a ← r
  ok
  return a

/-- `fe`, reading a model only where `ok` passes it. Every reading is listed, so that a new one
cannot be added without saying whether it is guarded. -/
def requiring (fe : Frontend) (ok : String → E Unit) : Frontend where
  models := fe.models
  binds := fe.binds
  meaning m := thenRequire (ok m) (fe.meaning m)
  fxMeaning m := thenRequire (ok m) (fe.fxMeaning m)
  refined m k := thenRequire (ok m) (fe.refined m k)
  fxRefined m k := thenRequire (ok m) (fe.fxRefined m k)
  reading fx m := thenRequire (ok m) (fe.reading fx m)
  symModel m := thenRequire (ok m) (fe.symModel m)
  symRefined m k := thenRequire (ok m) (fe.symRefined m k)

/-- **The typed translator as a front end**, over the exporter's source graph of the entry
file: `check` records each model (`Front.run`) and the translator gives it, refused where
spock's handle discipline is (`disciplineOf`). -/
def Frontend.tr (g : _root_.Surface.Graph) : Frontend where
  models := graphModels g
  -- Syntactic, as the model's `handler` entries: a model `check` refuses still has one.
  binds m := match g.files.head? with
    | some entry => match SurfaceErase.file entry.ast >>= fun f => Pipeline.Surface.entriesOf f.items Pipeline.Surface.defaultFuel m with
      | .ok es => es.any fun
        | .handler .. => true
        | _ => false
      | .error _ => false
    | none => false
  meaning m := (·.meaning) <$> accept g m
  fxMeaning m := do
    let (st, file) ← front g m
    return (← trFx st (← file) m).meaning
  refined m k := do
    let (st, file) ← front g m
    disciplineOf st file m
    let t ← trRefine st k
    return { model := t.model.M, spec := t.spec, map := t.map.e }
  fxRefined m k := do
    let (st, file) ← front g m
    let t ← trRefineFx st (← file) m k
    return { model := t.fx.F, spec := t.spec, map := t.map.e, carrier := t.fx.carrier
             fields := t.fx.fields }
  reading fx m := trReading fx g m
  symModel m := do
    let (st, file) ← front g m
    disciplineOf st file m
    trModelSym st
  symRefined m k := do
    let (st, file) ← front g m
    disciplineOf st file m
    trRefineSym st k

/-- `declaredValues` of `check`'s state of model `m`. -/
def checkDeclared (g : _root_.Surface.Graph) (m : String) : E Unit := do
  declaredValues (← Front.run g m)

/-- **The front end of every verdict**: the translator's, over a model whose constants and range
bounds all have values. -/
def Frontend.checked (g : _root_.Surface.Graph) : Frontend :=
  requiring (Frontend.tr g) (checkDeclared g)

/-- Experimental safety comparison with Spock's experimental-upstream profile.
Change just the checker's struct-let switch, retaining the handle discipline. -/
def Frontend.structLets (g : _root_.Surface.Graph) : Frontend :=
  { Frontend.checked g with meaning := fun m => do
      let some entry := g.files.head? | throw "no entry file"
      let (_, st) ← (_root_.Surface.Check.checkModelInfo g m true false (structLets := true)).mapError (·.msg)
      let t ← trFull st
      disciplineOf st (SurfaceErase.file entry.ast) m
      declaredValues st
      return t.meaning }

/-- The ordinary model returned by `Frontend.meaning` is the accepted model with
its property errors and ignored settings. Effect and refinement readings are separate. -/
theorem tr_meaning_of_accept {g : _root_.Surface.Graph} {m : String} {t : TFull}
    (h : accept g m = .ok t) : (Frontend.tr g).meaning m = .ok t.meaning := by
  simp [Frontend.tr, h, Functor.map, Except.map]

/-- What the checked front end reads is the translator's reading, of a model whose declarations
all have values. -/
theorem of_checked_meaning {g : _root_.Surface.Graph} {m : String} {r : Meaning}
    (h : (Frontend.checked g).meaning m = .ok r) :
    (Frontend.tr g).meaning m = .ok r ∧ checkDeclared g m = .ok () := by
  change thenRequire (checkDeclared g m) ((Frontend.tr g).meaning m) = .ok r at h
  unfold thenRequire at h
  cases hr : (Frontend.tr g).meaning m with
  | error e => rw [hr] at h; cases h
  | ok a =>
    cases hd : checkDeclared g m with
    | error e => rw [hr, hd] at h; cases h
    | ok u => rw [hr, hd] at h; cases h; exact ⟨rfl, rfl⟩

/-- **The translator as a front end over a source graph given as JSON text**, what
`pipeline leangraph` writes into a Lean module: the verdict theorems state their input this
way, and the checker decodes it in the closed term. -/
def Frontend.ofJson (text : String) : Frontend :=
  match Lean.Json.parse text >>= _root_.Surface.decodeGraph with
  | .ok g => Frontend.checked g
  | .error e => Frontend.failing s!"not a source graph: {e}"

end Pipeline.Surface.Tr
