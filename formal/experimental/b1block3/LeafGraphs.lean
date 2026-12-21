import LeafCall
import FlatControls
import SurfaceQuote

namespace B1.V1.Leaf.Controls
open Surface F0029 Strict
open Flat.Controls (ps formals source machine parameters)
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 80

elab "leafGraph% " id:str : term => do
  F0029.quoteGraph (← IO.FS.readFile (id.getString ++ "/graph.json"))

def dieGraph := leafGraph% "die_hard"
def fanGraph := leafGraph% "fan"
def shadowGraph := leafGraph% "laterActual"

structure Sample where
  ctx : SourceSem.Ctx
  layout : Machine.Layout
  decl : Declaration

-- Retain the original loader's declaration (including all spans), the
-- layout prefix before its compilation, and the full plan at lookup.
def extract (g : Graph) (model key : String) : Option Sample := do
  let .ready ctx _ := SourceSem.load g model | none
  let src ← Machine.readSource g model
  let [file] := g.files | none
  let init ← (Machine.environment src.frame.header file.ast.items ctx.frame.state).toOption
  let fn ← SourceSem.function? ctx key
  let earlier := ctx.frame.functions.takeWhile (·.name.text != key)
  let table ← chargeHelpers earlier []
  let cost ← bodySize table fn
  let fields ← ctx.frame.state.fields.mapM fun f => do
    return Lex.Binder.mk f.name.text f.name.span (← Lex.column f.ty)
  let base : Lex.Env := ⟨ctx.frame.state.name.text,fields,[],[],false⟩
  let env ← earlier.foldlM (fun e f => do
    let (helpers,_) ← Lex.helper e f
    return {e with helpers}) base
  let prior := {init with functions := src.plan.functions.takeWhile (·.key != key)}
  let layout := {init with functions := src.plan.functions,methods := src.plan.methods}
  return ⟨ctx,layout,⟨fn,env,prior,table,cost,.int,.int⟩⟩

-- Keep the syntax projection cheap for constructor proofs. Static.source
-- checks the whole item against the independently loaded declaration.
def direct (g : Graph) (key : String) : Option FnItem := do
  let [file] := g.files | none
  (globals file.ast.items).find? (fun f => f.name.text == key)

def sample (g : Graph) (model key : String)
    (frame : (extract g model key).isSome) (item : (direct g key).isSome) : Sample :=
  let s := (extract g model key).get frame
  ⟨s.ctx,s.layout,{s.decl with fn := (direct g key).get item}⟩

def die := sample dieGraph "die_hard" "min" (by decide +kernel) (by decide +kernel)
def fan := sample fanGraph "fan" "choose_speed" (by decide +kernel) (by decide +kernel)
def firstArg := sample shadowGraph "probe" "first" (by decide +kernel) (by decide +kernel)
def secondArg := sample shadowGraph "probe" "second" (by decide +kernel) (by decide +kernel)

def Sample.site (s : Sample) (es : List Expr) : Site :=
  ⟨s.decl.fn.name,default,default,default,es.map (.mk none ·)⟩

def Sample.caller (s : Sample) (b : Bool) (x y : Int) (ρ : TypedTLA.ValEnv) (depth : Nat) (δ : Machine.Calls) : Caller :=
  ⟨⟨s.ctx,source b x y,511,depth,δ⟩,Flat.Controls.scope false,s.layout.scope ps (formalHints formals),
    false,255,machine ρ b x y⟩

def Sample.table (s : Sample) := (s.decl.fn.name.text,s.decl.cost) :: s.decl.table

-- Facts only about the static entries. No evaluation or translation of
-- the enclosing call participates in selecting or checking the sample.
structure Static (s : Sample) : Prop where
  valid : Valid s.decl
  tags : s.layout.tags = []
  constants : s.layout.constants = []
  ordinary : s.decl.fn.name.text ≠ "maps" ∧ s.decl.fn.name.text ≠ "Some"
  ctor : SourceSem.ctorCall? s.ctx [s.decl.fn.name] = none
  source : SourceSem.function? s.ctx s.decl.fn.name.text = some s.decl.fn
  entry : s.layout.functions.find? (·.key == s.decl.fn.name.text) =
    Machine.resolveValue s.decl.prior false s.decl.fn

variable {s : Sample} {es : List Expr} {qs : List Size}

def Tested (s : Sample) (es : List Expr) :=
  ∀ b x y ρ depth δ, Result (s.caller b x y ρ depth δ) s.decl (s.site es) none

theorem exercise (h : Static s)
    (args : Inputs (Flat.Controls.scope false) s.table true 240 s.decl.fn.params (s.site es).args qs)
    (ok : within (total 0 0 [s.decl.cost,callSize s.decl.cost qs]) = true) :
    measure s.table 241 false true (s.site es).expr = some (callSize s.decl.cost qs) ∧
    Tested s es := by
  have link (b x y ρ depth δ) : Link (s.caller b x y ρ depth δ) s.decl (s.site es) :=
    ⟨h.ordinary,rfl,h.ctor,h.source,h.entry⟩
  refine ⟨measured (p := s.caller false 0 0 (fun _ => none) 0 (fun _ => none))
    (d := s.decl) (u := s.site es) args (by simp [Sample.table,Sample.site]),?_⟩
  intro b x y ρ depth δ
  obtain ⟨e,eq,_,typed⟩ := (parameters b x y).typed
    (by change ["b","x","y"].Nodup; decide) s.ctx ρ h.tags h.constants
  have formed : SourceSem.bindParams s.ctx ⟨[],none,[]⟩ ps [.bool b,.int x,.int y] =
      .ok (source b x y) := rfl
  cases SourceSem.Res.ok.inj (formed.symm.trans eq)
  exact root h.valid (link b x y ρ depth δ) typed args (within_iff.mp ok)
    (by simp) (by simp) rfl rfl (by decide)

end B1.V1.Leaf.Controls
