import PourGraph
import ReceiverOutcome

namespace B1.V1.Receiver.Pour
open Surface F0029 Strict

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 80

-- A single term per layout, quantified outside both receiver values.
-- Include the actual formal selected by the original helper pass.
def Observed (u : Use) : Prop :=
  ∃ last code,
    Pass.first d.l (globals d.h.items) = .ok (last,[]) ∧
    Pass.reorder last (globals d.h.items) = .ok last.functions ∧
    last.functions.find? (·.key == u.id.text) = some code ∧
    (∃ ps, code.params = input.formal :: ps) ∧
    ∀ methods, let layout := actionLayout last methods
      ∃ size t, Staged d.cs d.ctx layout u input size t ∧
        ∀ σ : State d.cs, Matches σ → ∀ x y,
          (σ ⟨0,by decide +kernel⟩).1 = .int x → (σ ⟨1,by decide +kernel⟩).1 = .int y →
          ∀ xs depth δ,
            SourceSem.eval 508 d.ctx (initial d.ctx σ) u.arg = SourceSem.checked (x+y) ∧
            t.evalIn depth δ (stage (ambient σ) xs) = outcome (x+y) ∧
            Saves input u.arg t (x+y) (stage (ambient σ) xs) depth δ

theorem observe {u : Use} (site : At u)
    {a b : Ident} {p r w q sp : Span}
    (expr : u.arg = .mk (.binary .add (field a p r) (field b w q)) sp)
    (big : a.text = "big") (small : b.text = "small") :
    Observed u := by
  obtain ⟨w,_,last,a,_,code,sz,_,done,_,eq,listed,formal,_,room,proof⟩ := site
  have key : u.id.text = a.key := by rw [Pass.Entry.key,eq,w.name]
  refine ⟨last,code,done.firstPass,done.ordered,by rw [key]; exact listed.found,formal,?_⟩
  intro methods
  obtain ⟨_,t,result⟩ := proof methods
  refine ⟨sz,t,result,?_⟩
  intro σ valid x y left right xs depth δ
  have h := setup.2.2.2.1.schema.after done.built
  have schema : Schema d.cs d.ctx (actionLayout last methods) :=
    ⟨h.nonempty,h.unique,h.owner,h.source,h.fields,h.columns,h.outer,h.typed⟩
  have rel := schema.start done.built.clean.tags done.built.clean.constants valid
  have fuel := room.evaluator
  obtain ⟨src,mach⟩ := (result.uniform σ valid).outcome rel expr
    (i := ⟨0,by decide +kernel⟩) (j := ⟨1,by decide +kernel⟩) big small left right
    (n := 505) (by omega) xs depth δ
  exact ⟨src,mach,saves mach input u.arg⟩

theorem firstResult : Observed first := by
  exact observe pourFive rfl rfl rfl

theorem secondResult : Observed second := by
  exact observe pourThree rfl rfl rfl

-- The quantified states cover every integer pair. The original
-- capacity rectangle is a subset, with no enumeration or reachability
-- assumption in the expression theorem.
theorem inhabitants (x y : Int) :
    ∃ σ : State d.cs, Matches σ ∧ (σ ⟨0,by decide +kernel⟩).1 = .int x ∧
      (σ ⟨1,by decide +kernel⟩).1 = .int y := by
  let σ : State d.cs := fun i => if i.val = 0 then (.int x,.int x) else (.int y,.int y)
  exact ⟨σ,Fin.cases (.int x) (Fin.cases (.int y) (fun i => Fin.elim0 i)),rfl,rfl⟩

-- Identity controls preserve both uses despite their identical types,
-- lexical targets, and prices. Check the argument lists and exact nodes.
def spans (u : Use) :=
  match u.arg,u.rest with
  | .mk (.binary .add (.mk (.field (.mk .selfValue a) x) b)
      (.mk (.field (.mk .selfValue c) y) d)) sp, [.mk none (.mk (.int n) _)] =>
    some (u.id.text,u.call.lo,u.call.hi,sp.lo,sp.hi,
      a.lo,b.hi,x.text,c.lo,d.hi,y.text,n)
  | _,_ => none

def uses (u : Use) : List Lex.Use :=
  ⟨.helper,u.id.span,⟨fn.name.text,fn.name.span,.int⟩⟩ :: refs u

theorem original :
    spans first = some ("min",703,732,707,728,707,715,"big",718,728,"small",5) ∧
    spans second = some ("min",859,888,863,884,863,871,"big",874,884,"small",3) ∧
    (input.id.text,input.id.span.lo,input.id.span.hi) = ("m",322,323) ∧
    (q.reading.uses.drop 10).take 3 = uses first ∧
    (q.reading.uses.drop 19).take 3 = uses second ∧
    uses first ≠ uses second ∧ first.arm ≠ second.arm ∧
    arms.1[4]? ≠ some second.arm ∧ arms.1[5]? ≠ some first.arm := by
  have ne : first.arm ≠ second.arm := by
    intro eq
    have bad := congrArg (fun | Expr.mk _ sp => sp.lo) eq
    change (675 : Nat) = 829 at bad
    contradiction
  refine ⟨by rfl',by rfl',by rfl',by rfl',by rfl',by decide +kernel,ne,?_,?_⟩
  · exact fun eq => ne (Option.some.inj eq)
  · exact fun eq => ne (Option.some.inj eq.symm)

def sizes : Option (List Size × Size × Size × Size × Size) := do
  let t ← chargeHelpers (globals d.h.items) []
  let ms ← d.h.methods.mapM (bodySize t)
  return (t.map Prod.snd ++ ms,← measure t 239 false true first.expr,
    ← measure t 239 false true second.expr,← measure t 238 false true first.arg,
    ← measure t 238 false true second.arg)

theorem below :
    let callSize : Size := ⟨4,0,5,17⟩
    let arg : Size := ⟨3,0,3,5⟩
    sizes = some ([⟨4,0,4,9⟩,⟨4,1,4,6⟩,⟨9,3,9,78⟩,⟨4,0,4,5⟩],callSize,callSize,arg,arg) ∧
    arg ∉ (sizes.map Prod.fst).getD [] ∧ callSize ∉ (sizes.map Prod.fst).getD [] ∧
    q.cost = ⟨4,10,9,3,30,98⟩ := by decide +kernel

end B1.V1.Receiver.Pour
