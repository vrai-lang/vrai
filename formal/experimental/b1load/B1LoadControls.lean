import B1LoadClosure
import B1GapControls

namespace B1.V1.LoadProof.Tests
open Surface F0029 Receiver SetupProof
open SetupProof.Controls (ref idAt invocation)
open PreLoad.Tests (mixed row ignored helper)

-- Every application needs only a successful classification. The second
-- argument observes the concrete result, never a supplied frame alignment.
def Exercise (g : Graph) (c : _root_.Scope.Invocation)
    (obs : SourceSem.Frame → SourceSem.Val → Prop) : Prop :=
  ∃ h q u fr σ, Loaded g c h q u fr σ ∧ Prepared h (PreLoad.ctx fr) u ∧
    Linked fr q.reading.layout h.state σ ∧ obs fr (PreLoad.start (h := h) fr σ)

def observe (obs : SourceSem.Frame → SourceSem.Val → Prop) : SourceSem.Loaded → Prop
  | .ready ctx [x] => obs ctx.frame x
  | _ => False

private theorem exercise {g c obs} (ok : (classify g c).isSome)
    (control : observe obs (SourceSem.load g c.model)) : Exercise g c obs := by
  obtain ⟨q,⟨h,s⟩,room⟩ := eligible_iff.mp ok
  obtain ⟨u,fr,σ,r,p,l⟩ := linked s room
  rw [r.ready] at control
  exact ⟨h,q,u,fr,σ,r,p,l,control⟩

theorem dieHard : Exercise Pour.graph Pour.call (fun _ v =>
    v = .record "State" ["big","small"] (.ofList [.int 0,.int 0])) :=
  exercise (by decide +kernel) (by rfl')

theorem permuted : Exercise (mixed 2) invocation (fun fr v =>
    v = row 2 ∧ fr.deadlock = .absent ∧
    SourceSem.generated fr v = .ok (some (.verdict .holds))) :=
  exercise (by decide +kernel) ⟨by rfl',by rfl',by rfl'⟩

theorem laterFailure : Exercise (mixed 3) invocation (fun fr v =>
    v = row 3 ∧ SourceSem.generated fr v = .ok (some (.verdict .fails)) ∧
    SourceSem.diagnose (PreLoad.ctx fr) v = .ok (some (.predicateFalse 0))) :=
  exercise (by decide +kernel) ⟨by rfl',by rfl',by rfl'⟩

def change (g : Graph) (edit : List Item → List Item) : Graph :=
  {g with files := g.files.map fun file => {file with ast := ⟨edit file.ast.items⟩}}

-- The helper comes after the impl in the original file. Leave an unused
-- method ahead of both identical requests and preserve the flag span.
def implFirst : Graph := change (mixed 2) fun
  | [.struct st,.impl i,.model m] =>
    let extra := ignored (.mk (.bool true) default)
    let policy := ModelEntry.set (idAt "deadlock") (.mk (.bool true) ⟨72,76⟩) ⟨60,76⟩
    [.impl {i with items := extra :: i.items},.struct st,.fn helper,
      .model {m with entries := m.entries ++ [policy]}]
  | _ => []

theorem repeated : Exercise implFirst invocation (fun fr v =>
    v = row 2 ∧ fr.deadlock = .explicit 3 true ⟨72,76⟩ ∧
    fr.methods.map (·.name.text) = ["ignored","init","next","valid"] ∧
    fr.functions = [helper] ∧
    fr.requests.map (fun (o,m) => (o.entry,o.index,o.expr,m.name.text)) =
      [(2,0,ref "valid","valid"),(2,1,ref "valid","valid")]) :=
  exercise (by decide +kernel) ⟨by rfl',by rfl',by rfl',by rfl',by rfl'⟩

private def entries (edit : List ModelEntry → List ModelEntry) : Graph :=
  change (mixed 2) fun items => items.map fun
    | .model m => .model {m with entries := edit m.entries}
    | it => it

private def foreign (n : String) : Expr :=
  .mk (.path ⟨[idAt "Other",idAt n],default⟩) default

def wrongNext := entries fun
  | [i,.set k _ sp,r] => [i,.set k (foreign "next") sp,r]
  | _ => []

def wrongRequest := entries fun
  | [i,n,.set k _ sp] => [i,n,.set k (.mk (.seq [ref "valid",foreign "valid"]) default) sp]
  | _ => []

def wrongOrder := entries fun
  | [i,n,r] => [n,i,r]
  | _ => []

-- A structural path parse by itself does not establish owner agreement.
theorem owners :
    (Frame.selectInput wrongNext invocation.model).isSome ∧
    classify wrongNext invocation = none ∧ SourceSem.readFrame wrongNext invocation.model =
      .gap (.frame "init and next owners") ∧
    (header wrongRequest invocation).isSome ∧ classify wrongRequest invocation = none ∧
    SourceSem.readFrame wrongRequest invocation.model = .gap (.frame "invariant owner") :=
  ⟨by rfl',by rfl',by rfl',by rfl',by rfl',by rfl'⟩

-- The source reader finds these settings by key. Neither the input
-- parser nor the formation test can silently repair their positions.
theorem order :
    Frame.selectInput wrongOrder invocation.model = none ∧
    classify wrongOrder invocation = none ∧
    observe (fun _ v => v = row 2) (SourceSem.load wrongOrder invocation.model) :=
  ⟨by rfl',by rfl',by rfl'⟩

#print axioms dieHard
#print axioms permuted
#print axioms laterFailure
#print axioms repeated
#print axioms owners
#print axioms order

end B1.V1.LoadProof.Tests
