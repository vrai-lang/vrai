import FieldGraphs
import ReceiverSite

namespace B1.V1.Receiver.Pour
open Surface F0029 Tests

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 80

def graph := receiverGraph% "die_hard"
def call := invocation "die_hard"
def d := (inputs graph call.model).get (by decide +kernel)
def q := (classify graph call).get (by decide +kernel)
def next := d.ctx.frame.next
def fn := ((globals d.h.items).head?).get (by decide +kernel)

def input? : List Param → Option Input
  | .mk x t sp :: _ => some ⟨x,t,sp⟩
  | _ => none

def input := (input? fn.params).get (by decide +kernel)

def arms? : Block → Option (List Expr × Span × Span)
  | .mk [] (.mk (.any [] (.arms arms)) p) sp => some (arms,p,sp)
  | _ => none

def use? : Expr → Option Use
  | .mk (.block (.mk [.let_ pat none
      (.mk (.call (.mk (.path ⟨[id],path⟩) head) (.mk none a :: rest)) outer) stmt]
      tail block)) arm => some ⟨id,path,head,outer,a,rest,pat,stmt,tail,block,arm⟩
  | _ => none

def arms := (arms? next.body).get (by decide +kernel)
def first := (arms.1[4]?.bind use?).get (by decide +kernel)
def second := (arms.1[5]?.bind use?).get (by decide +kernel)

def starts :=
  match SourceSem.load graph call.model with
  | .ready _ vs => vs
  | _ => []

-- Only source syntax, formation, the independent load and the initial
-- environment. Both the free-function pass and the argument stay unrun.
theorem formation :
    Formed graph call d.h q ∧ Within q.cost ∧
    SourceSem.load graph call.model = .ready d.ctx starts ∧
    Static d ∧ Pass.Clean d.l ∧ d.l.functions = [] := by
  obtain ⟨⟨h,formed⟩,bound⟩ := classify_iff.mp
    (show classify graph call = some q by rfl')
  cases Option.some.inj (formed.original.symm.trans (show header graph call = some d.h by rfl'))
  refine ⟨formed,bound,by rfl',⟨⟨by decide +kernel,by decide +kernel,
    rfl,rfl,rfl,rfl,rfl,?_⟩,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩
  · intro c mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨rfl,.range 0 5⟩
    cases List.mem_singleton.mp later
    exact ⟨rfl,.range 0 3⟩

theorem setup :
    Formed graph call d.h q ∧ Within q.cost ∧
    SourceSem.load graph call.model = .ready d.ctx starts ∧
    Static d ∧ Pass.Clean d.l ∧ d.l.functions = [] ∧
    (∀ f ∈ globals d.h.items, Leaf.Covered f.body) := by
  obtain ⟨s,w,r,env,clean,empty⟩ := formation
  refine ⟨s,w,r,env,clean,empty,?_⟩
  · intro f mem
    cases List.mem_singleton.mp mem
    exact .tail (.cond (.lt (.path _ _ _) (.path _ _ _)) (.path _ _ _) (.path _ _ _))

theorem inside {u : Use} {i : Nat} (pos : arms.1[i]? = some u.arm) :
    Inside d.h next u := by
  refine ⟨List.mem_of_getElem? (i := 1) (by rfl'),rfl,rfl,rfl,
    arms.1,arms.2.1,arms.2.2,rfl,List.mem_of_getElem? pos⟩

def refs (u : Use) :=
  ((Lex.resolve 124 (reading d.cs d.ctx) false u.arg).map Lex.Value.uses).getD []

private theorem written {u : Use} (arm : Inside d.h next u)
    (name : u.id.text = fn.name.text)
    (lex : Lex.resolve 124 (reading d.cs d.ctx) false u.arg = some ⟨.int,refs u⟩) :
    Written d.cs d.h d.ctx next fn u input :=
  ⟨arm,rfl,List.mem_of_getElem? (i := 0) (by rfl'),name,⟨fn.params.tail,rfl⟩,rfl,_,lex⟩

def At (u : Use) := AtSite graph call d.h q d.cs d.ctx d.l next fn u input

theorem proveSite {u : Use} (w : Written d.cs d.h d.ctx next fn u input)
    (ih : Derives u.arg) : At u := by
  obtain ⟨s,within,ready,env,clean,empty,leaves⟩ := setup
  exact atSite s within ready env.schema clean empty leaves w ih

theorem pourFive : At first :=
  proveSite (written (inside (i := 4) (by rfl')) rfl (by rfl'))
    (Derives.add (Derives.project _ _ _) (Derives.project _ _ _))

theorem pourThree : At second :=
  proveSite (written (inside (i := 5) (by rfl')) rfl (by rfl'))
    (Derives.add (Derives.project _ _ _) (Derives.project _ _ _))

end B1.V1.Receiver.Pour
