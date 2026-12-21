import B1SetupEval

namespace B1.V1.SetupProof.Controls
open Surface F0029

def idAt (x : String) : Ident := ⟨x,default⟩
def ty (x : String) : TypeExpr := .mk (.path ⟨[idAt x],default⟩ []) default
def int (v : Int) : Expr := .mk (.int v) default

def bounded (x : String) (hi : Int) (atPos : Nat) : FieldDecl :=
  ⟨idAt x,.mk (.range (int 0) (int hi) true) ⟨atPos,atPos+4⟩,default⟩

def flag : FieldDecl := ⟨idAt "live",ty "Bool",default⟩
def plain : FieldDecl := ⟨idAt "count",ty "Int",default⟩
def x := bounded "x" 2 10
def y := bounded "y" 5 20

def state (fs : List FieldDecl) : StructItem := ⟨idAt "State",[],fs,[],default⟩
def write (fs : List FieldDecl) : Expr :=
  .mk (.struct ⟨[idAt "State"],default⟩ [] (fs.map fun f =>
    (f.name,some (if f.name.text == "live" then .mk (.bool false) default else int 0))) none) default

def ref (name : String) : Expr := .mk (.path ⟨[idAt "State",idAt name],default⟩) default

def graph (fs : List FieldDecl) : Graph :=
  let methods : List FnItem := [
    ⟨false,.action,idAt "init",none,[],ty "State",.mk [] (write fs) default,default,[]⟩,
    ⟨false,.action,idAt "next",some ⟨.move,default⟩,[],ty "State",
      .mk [] (write fs) default,default,[]⟩,
    ⟨false,.fn,idAt "valid",some ⟨.move,default⟩,[],ty "Bool",
      .mk [] (.mk (.bool true) default) default,default,[]⟩]
  let items : List Item := [
    .struct (state fs),.impl ⟨[],[],none,[],idAt "State",[],methods,default⟩,
    .model ⟨idAt "probe",none,[
      .set (idAt "init") (ref "init") default,.set (idAt "next") (ref "next") default,
      .set (idAt "invariants") (.mk (.seq [ref "valid",ref "valid"]) default) default],default⟩]
  ⟨"probe.spock",".",["probe"],[],[⟨"probe.spock",none,⟨items⟩⟩]⟩

def invocation : Scope.Invocation :=
  ⟨"probe",[("experimental-certified-run",""),("experimental-require-certification",""),
    ("model","probe"),("root",".")]⟩

structure Inputs where
  h : Header
  q : Candidate
  u : Frame.Input
  ctx : SourceSem.Ctx
  starts : List SourceSem.Val

def inputs (fs : List FieldDecl) : Option Inputs := do
  let g := graph fs
  let h ← header g invocation
  let q ← classify g invocation
  let u ← Frame.selectInput g invocation.model
  let .ready ctx starts := SourceSem.load g invocation.model | none
  return ⟨h,q,u,ctx,starts⟩

structure Exercised (fs : List FieldDecl) (d : Inputs) (checks : List Scope.CheckId)
    (slots : List Scope.Slot) : Prop where
  selected : Frame.selectInput (graph fs) invocation.model = some d.u
  prepared : Prepared d.h d.ctx d.u
  setupProof : ∃ i, Pass.Setup d.h.items d.u (state fs) i (base (state fs))
    (Receiver.packed (columns (state fs))) (generated (state fs))
  inventory : Inventory (state fs) d.q.reading.layout
  sites : d.q.reading.layout.binding.generated = checks
  positions : d.q.reading.layout.binding.slots = slots

-- Compute only original inputs and alignments in each case. All layout,
-- setup and offset proofs are the same applications, including after permutation.
private theorem exercise {fs d checks slots} (ok : inputs fs = some d)
    (stateEq : d.h.state = state fs) (loaded : d.ctx.frame.state = d.h.state)
    (aligned : Aligned d.h d.u) (agreement : B1.agrees (graph fs) invocation.model d.q.reading.layout = true)
    (sites : d.q.reading.layout.binding.generated = checks)
    (positions : d.q.reading.layout.binding.slots = slots) :
    Exercised fs d checks slots := by
  simp only [inputs,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨h,head,q,classified,u,sel,ok⟩ := ok
  split at ok <;> try contradiction
  next ctx starts ready =>
    cases ok
    obtain ⟨⟨other,s⟩,room⟩ := classify_iff.mp classified
    cases Option.some.inj (s.original.symm.trans head)
    obtain ⟨p,i,_,setupProof⟩ := setup s room ready loaded aligned
    obtain ⟨_,_,hit,frame⟩ := (B1.sound agreement).frame
    rw [ready] at hit
    cases hit
    refine ⟨sel,p,⟨i,?_⟩,?_,sites,positions⟩
    · rw [← stateEq]; exact setupProof
    · rw [← stateEq]; exact SetupProof.inventory s p frame

def noRange := [flag,plain]
def one := [plain,x]
def orderedFields := [x,flag,plain,y]
def permuted := [y,flag,plain,x]
def named : List Scope.Slot := [.request 0,.request 1]

def zeroData := (inputs noRange).get (by decide +kernel)
def oneData := (inputs one).get (by decide +kernel)
def bothData := (inputs orderedFields).get (by decide +kernel)
def permutedData := (inputs permuted).get (by decide +kernel)

theorem zeroBounds : Exercised noRange zeroData [] named := by
  exact exercise (by rfl') (by rfl') (by rfl') ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    (by decide +kernel) rfl rfl

theorem oneBound : Exercised one oneData [⟨1,"x",0,10,14⟩] (.generated :: named) := by
  exact exercise (by rfl') (by rfl') (by rfl') ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    (by decide +kernel) rfl rfl

theorem bothBounds : Exercised orderedFields bothData
    [⟨0,"x",0,10,14⟩,⟨3,"y",0,20,24⟩] (.generated :: named) := by
  exact exercise (by rfl') (by rfl') (by rfl') ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    (by decide +kernel) rfl rfl

theorem permutedBounds : Exercised permuted permutedData
    [⟨0,"y",0,20,24⟩,⟨3,"x",0,10,14⟩] (.generated :: named) := by
  exact exercise (by rfl') (by rfl') (by rfl') ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    (by decide +kernel) rfl rfl

-- Run the term returned by the production function. Keep construction
-- failure (none), absence (some none), and evaluation faults distinct.
def run (fs : List FieldDecl) (row : TypedTLA.Val) :=
  (Machine.stateBounds (base (state fs)) fs).map fun ts =>
    ts.map fun t => t.evalIn 0 (fun _ => none) (TypedTLA.ValEnv.extend (fun _ => none) "self" row)

theorem absent : run noRange (.pair (.bool true) (.int 99)) = some none := by rfl'

theorem singleton :
    run one (.pair (.int 99) (.int 2)) = some (some (.ok (.bool true))) ∧
    run one (.pair (.int 99) (.int 3)) = some (some (.ok (.bool false))) := by
  exact ⟨by rfl',by rfl'⟩

def row (first last : Int) : TypedTLA.Val :=
  .pair (.int first) (.pair (.bool true) (.pair (.int 99) (.int last)))

def semantic (first last : Int) :=
  SourceSem.generated permutedData.ctx.frame (.record "State" ["y","live","count","x"]
    (.ofList [.int first,.bool true,.int 99,.int last]))

-- 3 fits y but violates x. Keep y, live and the unrelated count fixed.
-- Changing declaration order must change which end of the tuple is checked.
theorem laterOnly :
    run permuted (row 4 2) = some (some (.ok (.bool true))) ∧
    run permuted (row 4 3) = some (some (.ok (.bool false))) ∧
    semantic 4 2 = .ok (some (.verdict .holds)) ∧
    semantic 4 3 = .ok (some (.verdict .fails)) ∧
    run permuted (row 6 2) = some (some (.ok (.bool false))) ∧
    run orderedFields (row 2 4) = some (some (.ok (.bool true))) ∧
    run orderedFields (row 3 4) = some (some (.ok (.bool false))) := by
  repeat' first | constructor | rfl'

#print axioms zeroBounds
#print axioms oneBound
#print axioms bothBounds
#print axioms permutedBounds
#print axioms absent
#print axioms singleton
#print axioms laterOnly
end B1.V1.SetupProof.Controls
