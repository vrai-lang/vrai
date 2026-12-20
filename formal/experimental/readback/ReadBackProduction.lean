import RustSearchTraversal
import ReadBackBoundary

/- Split the unmodified production checker at its declaration and recursion
   boundaries. This is the direct-model case of RustSearchFront, retaining
   the bindings that its plain-only selector requires to be empty. -/
namespace F0029.RustSearch.ReadBack.Production
open _root_.Surface _root_.Surface.Check
open Kernel.Plain

set_option Elab.async false
set_option maxRecDepth 32768

structure Selected (g : Graph) (m : String) where
  file : SourceFile
  found : g.files.head? = some file
  ast : File
  pureFile : Pure.read file.ast = .ok ast
  direct : (Effects.models ast).any (·.name.text == m) = true
  bound : File
  resolved : Effects.resolve ast (some m) = .ok bound
  body : File × Effects.Subst
  plain : Effects.resolvePlain bound m [] = .ok body
  model : ResolvedModel
  chosen : resolveModel body.1 m = .ok model
  units : Array SrcUnit
  assembled : mkUnits body.1 g = .ok units

def select (g : Graph) (m : String) : Except String (Selected g m) := do
  let ⟨f,hf⟩ ← checkedSome "entry" g.files.head?
  let ⟨ast,ha⟩ ← checkedOk "pure" (Pure.read f.ast)
  let ⟨hd⟩ ← requireFact "model" ((Effects.models ast).any (·.name.text == m) = true)
  let ⟨b,hb⟩ ← checkedOk "effects" (Effects.resolve ast (some m))
  let ⟨body,hp⟩ ← checkedOk "plain" (Effects.resolvePlain b m [])
  let ⟨model,hm⟩ ← checkedOk "select" (resolveModel body.1 m)
  let ⟨units,hu⟩ ← checkedOk "units" (mkUnits body.1 g)
  return ⟨f,hf,ast,ha,hd,b,hb,body,hp,model,hm,units,hu⟩

variable {g : Graph} {m : String}

abbrev Input := Array SrcUnit × ResolvedModel × Effects.Subst

def Selected.data (a : Selected g m) : Input := (a.units,a.model,a.body.2)

def start (a : Input) (record : Bool) : St :=
  { units := a.1, model := a.2.1, plain := a.2.2, record }

def Selected.table (a : Selected g m) : List (String × String × List String) :=
  let lifted := (Effects.lift a.ast).getD a.ast
  let ifaces := lifted.items.filterMap fun | .interface i => some i | _ => none
  let handlers := (Effects.bindings lifted (some m)).filterMap fun (i, h) =>
    (ifaces.find? (·.name.text == i.text)).map (·, h)
  handlers.map fun (d,h) => (d.name.text, h.text,
    (d.ops.filter fun o => !o.read && !o.spec).map (·.name.text))

def Selected.lastState (a : Selected g m) (record : Bool) (pair : ModelInfo × St) : St :=
  if record then {pair.2 with effects := a.table} else pair.2

theorem Selected.enter (a : Selected g m) (record : Bool) :
    checkModel g m record = ((Check.run false).run (start a.data record)).map
      (a.lastState record) := by
  unfold checkModel checkModelInfo
  simp only [a.found,a.pureFile,Except.mapError,Except.bind,Bind.bind]
  rcases h : a.body with ⟨resolved, plain⟩
  have hp := a.plain.trans (congrArg Except.ok h)
  have hm := a.chosen
  have hu := a.assembled
  rw [h] at hm hu
  rcases m.splitOn "[" with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
    simp only [a.direct, ↓reduceIte, a.resolved, hp, hm, hu, Selected.data, start, h]
  all_goals
    cases e : (Check.run false).run { units := a.units, model := a.model, record, plain } <;>
      cases record <;> rfl

def declarations : M (List Diag) := do
  declareTypes
  declareConsts false
  checkGivens
  defineTypes
  declareCallables
  declareDerived
  declareSpecs
  defineConsts

def remaining (prior : List Diag) : M ModelInfo := do
  let errors := prior ++ (← defineCallables)
  if let some d ← firstError errors then throw d
  let info ← inUnit 0 (lowerModel false)
  if let some d ← firstError (← drainPending) then throw d
  return info

private theorem bind_same {α β : Type} {a : M α} {f g : α → M β}
    (h : ∀ x, f x = g x) : (a >>= f) = (a >>= g) := by rw [funext h]

theorem split_pass : Check.run false = (do
    let errors ← declarations
    let info ← remaining errors
    markRecursion
    return info) := by
  simp only [Check.run, declarations, remaining, bind_assoc]
  repeat apply bind_same; intro
  rename_i err
  cases err <;> simp only [bind_assoc]
  all_goals
    repeat apply bind_same; intro
    rename_i pending
    cases pending <;> simp only [bind_assoc, pure_bind]

/-- Keep the actual post-state, including recorded expression facts.
    An edge proposal is used only after proving exact map equality. -/
theorem Selected.complete (a : Selected g m) {input : Input} {record : Bool}
    {s : St} {x : ModelInfo × St} {es : List Edge}
    (entry : a.data = input)
    (declared : declarations.run (start input record) = .ok ([],s))
    (checked : (remaining []).run s = .ok x)
    (refs : x.2.refs = es.foldl add {})
    (safe : traversal es 16 = true) :
    checkModel g m record = .ok (a.lastState record x) := by
  have finished := Family.Decl.mark x.2 (acyclic refs (by decide : 0 < 16) (by decide) safe)
  rw [a.enter,entry,split_pass,StateT.run_bind,declared]
  rcases x with ⟨info,t⟩
  change ((do let i ← remaining []; markRecursion; pure i : M ModelInfo).run s).map _ = _
  rw [StateT.run_bind,checked]
  change ((do markRecursion; pure info : M ModelInfo).run t).map _ = _
  rw [StateT.run_bind,finished]
  rfl

end F0029.RustSearch.ReadBack.Production
