import PassTail
import B1Cross
import SurfaceQuote

namespace B1.V1.Pass.Example
open Surface F0029

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000
set_option pp.maxSteps 80

elab "passGraph% " id:str : term => do
  F0029.quoteGraph (← IO.FS.readFile (id.getString ++ "/graph.json"))

def graph := passGraph% "implFirst"
def invocation : Scope.Invocation :=
  ⟨"probe",[("experimental-certified-run",""),("experimental-require-certification",""),
    ("model","probe"),("root",".")]⟩

def h := (header graph invocation).get (by decide +kernel)
def q := (classify graph invocation).get (by decide +kernel)
def input := (Frame.selectInput graph invocation.model).get (by decide +kernel)
def initial := (Machine.environment input h.items h.state).toOption.get (by decide +kernel)

def frame? : Option (SourceSem.Ctx × List SourceSem.Val) :=
  match SourceSem.load graph invocation.model with
  | .ready ctx starts => some (ctx,starts)
  | _ => none

def frame := frame?.get (by decide +kernel)

-- Project both declarations directly from the one original file, with
-- the impl before both. Capture the designator and all four spans.
def file? : Option (FnItem × FnItem) := do
  let [file] := graph.files | none
  let [.struct _,.impl _,.fn a,.fn b,.model _] := file.ast.items | none
  return (a,b)

def lower := (file?.get (by decide +kernel)).1
def cap := (file?.get (by decide +kernel)).2

def tail? : Block → Option (Leaf.Site × Span)
  | .mk [] (.mk (.call (.mk (.path ⟨[id],p⟩) head) args) span) sp =>
    some (⟨id,p,head,span,args⟩,sp)
  | _ => none

def call := (tail? cap.body).get (by decide +kernel)

theorem staticInputs : Formed graph invocation h q ∧ Within q.cost ∧
    SourceSem.load graph invocation.model = .ready frame.1 frame.2 ∧
    Frame.selectInput graph invocation.model = some input ∧
    Machine.environment input h.items h.state = .ok initial ∧
    Clean initial ∧ initial.functions = [] := by
  obtain ⟨⟨other,formed⟩,bound⟩ := classify_iff.mp
    (show classify graph invocation = some q by rfl')
  have same : other = h := Option.some.inj (formed.original.symm.trans (by rfl'))
  subst other
  exact ⟨formed,bound,by rfl',by rfl',by rfl',⟨by rfl',by rfl',by rfl'⟩,by rfl'⟩

theorem implFirst : AtTail graph invocation h q frame.1 initial [lower] cap call.1 call.2 := by
  obtain ⟨formed,bound,ready,_,_,clean,empty⟩ := staticInputs
  refine atTail (after := []) formed bound ready clean empty (by rfl') ?_ (by rfl') ?_
  · intro decl mem
    cases List.mem_singleton.mp mem
    exact .tail (.cond (.lt (.path _ _ _) (.path _ _ _)) (.path _ _ _) (.path _ _ _))
  · intro arg mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact .path _ _ _
    · cases List.mem_singleton.mp later
      exact .int _ _

-- Compute only the two original charge passes. The real use cannot
-- satisfy the old stand-alone root premise, even by a size collision.
def roots (h : Header) : Option (List Size) := do
  let t ← chargeHelpers (globals h.items) []
  let methods ← h.methods.mapM (bodySize t)
  return t.map Prod.snd ++ methods

def useSize : Size := ⟨2,0,5,13⟩

theorem nonroot :
    ((chargeHelpers [lower] []).bind fun t => measure t 241 false true call.1.expr) =
      some useSize ∧
    chargeHelpers (globals h.items) [] =
      some [("cap",⟨3,0,6,14⟩),("lower",⟨4,0,4,9⟩)] ∧
    (roots h).isSome ∧ useSize ∉ (roots h).getD [] ∧
    q.cost.evaluation = 32 ∧ q.cost.nodes = 55 ∧
    (lower.name.span.lo,lower.name.span.hi) = (193,198) ∧
    (call.1.id.span.lo,call.1.id.span.hi) = (288,293) := by decide +kernel

-- Even with the actual inferred argument charges the same exclusion
-- holds. No value of the existential witnesses can turn this into a root.
theorem actual {pre b a prior l qs}
    (cut : chargeHelpers [lower] [] = some b.table)
    (p : Prepared initial l frame.1 pre b a call.1 prior qs) :
    callSize a.size qs = useSize ∧ callSize a.size qs ∉ (roots h).getD [] := by
  have measured := nonroot.1
  rw [cut,Option.bind_some,p.use.measured,Option.some.injEq] at measured
  rw [measured]
  exact ⟨rfl,nonroot.2.2.2.1⟩

theorem boundary : agrees graph invocation.model q.reading.layout = true ∧
    cross graph invocation q.reading.layout = true ∧
    accepts graph invocation q.reading.layout = false := by decide +kernel

end B1.V1.Pass.Example
