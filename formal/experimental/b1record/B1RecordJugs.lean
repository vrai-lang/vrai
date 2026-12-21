import B1RecordCases
import PourGraph

namespace B1.V1.Assembly.Jugs
open Surface F0029 Receiver Receiver.Pour SetupProof Cases

-- Preserve all original identifiers, expressions, and spans.
private def literal? : Expr → Option Literal
  | .mk (.struct ⟨[id],p⟩ [] fs b) sp => some ⟨id,p,fs,b,sp⟩
  | _ => none

def init := (literal? (SourceSem.blockParts d.ctx.frame.init.body).2).get (by decide +kernel)
def fill := (arms.1[0]?.bind literal?).get (by decide +kernel)
def pour := (literal? first.tail).get (by decide +kernel)
def reverse := (literal? second.tail).get (by decide +kernel)

theorem original :
    init.expr = (SourceSem.blockParts d.ctx.frame.init.body).2 ∧
    arms.1[0]? = some fill.expr ∧ pour.expr = first.tail ∧ reverse.expr = second.tail :=
  ⟨rfl,rfl,rfl,rfl⟩

def cs := columns d.h.state
def l := base d.h.state
def u := (Frame.selectInput graph call.model).get (by decide +kernel)
private theorem prepared : Prepared d.h d.ctx u :=
  prepare Pour.setup.1 Pour.setup.2.1 Pour.setup.2.2.1 rfl ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

def row (x y : Int) : State cs := fun i =>
  let z := if i.val = 0 then x else y
  (.int z,.int z)

def fresh : Cases.Site := ⟨cs,d.ctx,l,⟨l.owner,cs.map Column.binder,[],[],false⟩,true,
  ⟨[],none,[]⟩,fun _ => none,fun _ => none⟩
def before := method d.ctx l (row 4 2)
private theorem ready : Ready before := by
  apply start prepared.schema rfl rfl (legal Pour.setup.1)
  exact Fin.cases (.int 4) (Fin.cases (.int 2) (fun i => Fin.elim0 i))

def Emits (a : Cases.Site) (r : Literal) (x y : Int) : Prop :=
  Verified a r ∧ SourceSem.eval 128 a.ctx a.s r.expr = .ok (Receiver.record "State" (row x y)) ∧
    (Cases.read a r).map (·.run 0 a.ρ) = some ([value (row x y)],false)

theorem receiverFree : Emits fresh init 0 0 := by
  have h : Ready fresh :=
    ⟨⟨⟨prepared.schema,legal Pour.setup.1,rfl,rfl⟩,rfl,Typed.empty rfl rfl,
      fun _ => ⟨rfl,rfl⟩,by simp [fresh]⟩,by simp [fresh,InScope,Lex.lookup],by simp [fresh]⟩
  exact ⟨applyRules h rfl rfl (by simp [fresh]),by rfl',by rfl'⟩

theorem spread : Emits before fill 4 3 := by
  refine ⟨applyRules ready rfl rfl ?_,by rfl',by rfl'⟩
  intro _ x e m
  cases List.mem_singleton.mp m
  exact Derives.flat (.int _ _)

-- Supply the current local at the literal boundary. No assumptions about
-- action sequencing or helper-call correctness enter the assembly proof.
def localName (p : Pattern) : Option Ident :=
  match p with | .mk (.path ⟨[x],_⟩) _ => some x | _ => none

def big := bindInt before ((localName first.pattern).get (by decide +kernel)) 5
def small := bindInt before ((localName second.pattern).get (by decide +kernel)) 3

theorem bigPour : Emits big pour 5 1 := by
  have h : Ready big := entered ready rfl rfl (by decide +kernel)
  refine ⟨applyRules h rfl rfl ?_,by rfl',by rfl'⟩
  intro _ x e m
  rcases List.mem_cons.mp m with bad | tail
  · cases bad
  cases List.mem_singleton.mp tail
  exact Derives.sub (Derives.project _ _ _)
    (Derives.sub (Derives.flat (.path _ _ _)) (Derives.project _ _ _))

theorem smallPour : Emits small reverse 3 3 := by
  have h : Ready small := entered ready rfl rfl (by decide +kernel)
  refine ⟨applyRules h rfl rfl ?_,by rfl',by rfl'⟩
  intro _ x e m
  rcases List.mem_cons.mp m with head | tail
  · cases head
    exact Derives.sub (Derives.project _ _ _)
      (Derives.sub (Derives.flat (.path _ _ _)) (Derives.project _ _ _))
  · cases List.mem_singleton.mp tail

#print axioms original
#print axioms receiverFree
#print axioms spread
#print axioms bigPour
#print axioms smallPour
end B1.V1.Assembly.Jugs
