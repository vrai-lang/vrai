import ChainExamples

namespace B1.V1.Pass.Tests
open Surface F0029
open Strict (Related)
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 80

variable {g : Graph}

def Data.eval (d : Data g) (fuel : Nat) (us : List SourceSem.Val) := do
  let s ← SourceSem.bindParams d.ctx ⟨[],none,[]⟩ d.fn.params us
  SourceSem.evalBlock fuel d.ctx s d.fn.body

def expect : Option Int → SourceSem.Res SourceSem.Val
  | some z => .ok (.int z)
  | none => .fault

def machine : Option Int → TypedTLA.EvalRes
  | some z => .ok (.int z)
  | none => .err

-- Quantify outside the selected input. The post-reorder lookup and
-- term are fixed even when one input reaches a fault and another masks it.
def Observed (d : Data g) (args : α → List SourceSem.Val) (answer : α → Option Int) :=
  ∃ last code, first d.base (globals d.h.items) = .ok (last,[]) ∧
    reorder last (globals d.h.items) = .ok last.functions ∧
    last.functions.find? (·.key == d.fn.name.text) = some code ∧
    ∀ x, d.eval SourceSem.budget (args x) = expect (answer x) ∧
      ∃ vs, Parameters d.fn.params (args x) vs ∧
        ∀ ρ depth δ, code.body.evalIn depth δ (enter ρ vs) = machine (answer x)

theorem observe {d : Data g} {args : α → List SourceSem.Val} {answer : α → Option Int}
    (proof : d.proven) (kind : Lex.scalar d.fn.ret = some .int)
    (params : ∀ x, ∃ vs, Parameters d.fn.params (args x) vs)
    (values : ∀ x, d.eval SourceSem.budget (args x) = expect (answer x)) :
    Observed d args answer := by
  obtain ⟨last,code,k,_,ret,produced,order,lookup,run,_⟩ := Chain.execution proof
  cases Option.some.inj (kind.symm.trans ret)
  refine ⟨last,code,produced,order,lookup,?_⟩
  intro x
  obtain ⟨vs,valid⟩ := params x
  refine ⟨values x,vs,valid,?_⟩
  intro ρ depth δ
  obtain ⟨s,ok,related⟩ := run valid ρ depth δ
  have val := values x
  rw [Data.eval,ok] at val
  change SourceSem.evalBlock SourceSem.budget d.ctx s d.fn.body = _ at val
  rw [val] at related
  generalize code.body.evalIn depth δ (enter ρ vs) = result at related ⊢
  generalize answer x = out at related ⊢
  cases out with
  | none => cases related; rfl
  | some z => cases related with | ok same => cases same; rfl

def integer (x : Int) : List SourceSem.Val := [.int x]
def capped (x : Int) : Option Int := some (if x < 2 then x else 2)

local macro "capResult" h:ident d:ident : tactic => `(tactic|
  (apply observe $h (by rfl')
   · intro x
     exact ⟨_,.cons (by rfl') (by rfl') (.int x) .nil⟩
   · intro x
     have eq : ($d).eval SourceSem.budget (integer x) =
         ((if decide (x < 2) then SourceSem.Res.ok (SourceSem.Val.int x) else .ok (.int 2))
           >>= SourceSem.narrow ($d).ctx (($d).previous.head (by decide +kernel)).ret) := by rfl'
     rw [eq]
     by_cases p : x < 2 <;> simp only [capped,p,decide_true,decide_false,ite_true,ite_false,
       Bool.false_eq_true] <;> rfl'))

theorem frontResult : Observed front integer capped := by capResult implFirst front
theorem backResult : Observed back integer capped := by capResult implLast back

def given (b : Bool) : List SourceSem.Val := [.bool b]

-- The second formal of first is unused. Its actual still evaluates, but
-- the overflowing subtraction is only reached on the true arm.
theorem reachedAndMasked :
    Observed strict given (fun b => if b then none else some 7) := by
  apply observe faultChain (by rfl')
  · intro b
    exact ⟨_,.cons (by rfl') (by rfl') (.flag b) .nil⟩
  · intro b; cases b <;> rfl'

-- Observe only the reader boundary on the same prefix and signature.
-- The independent expression cost is sufficient, not a minimum depth.
private def readsAt (n : Nat) : Option Bool := do
  let (l,[]) ← (first strict.base strict.previous).toOption | none
  let args ← Machine.parameters l strict.fn.params
  let t ← Machine.column l strict.fn.ret
  return (Machine.visit n (l.scope strict.fn.params args) false (args.map Prod.fst)
    (some t) strict.site.expr).isSome

theorem readerDepth :
    readsAt 4 = some false ∧ readsAt 5 = some true ∧ readsAt 6 = some true := by decide +kernel

def typeGap : SourceSem.Res SourceSem.Val → Bool
  | .gap (.construct "set difference" _) => true
  | _ => false

-- Underfunding the type query in subtraction can give a construct
-- gap as well as a direct fuel gap. Neither can satisfy Related.
theorem shortage :
    strict.eval 4 (given true) = .gap .fuel ∧
    typeGap (strict.eval 5 (given true)) ∧ typeGap (strict.eval 6 (given true)) ∧
    strict.eval 7 (given true) = .fault ∧ strict.eval 7 (given false) = .ok (.int 7) ∧
    ∀ k v, ¬ Related k (strict.eval 4 (given true)) v ∧
      ¬ Related k (strict.eval 6 (given true)) v := by
  refine ⟨by rfl',by rfl',by rfl',by rfl',by rfl',?_⟩
  intro k v
  constructor <;> intro bad <;> cases bad

end B1.V1.Pass.Tests
