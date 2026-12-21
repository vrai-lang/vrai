import PourGraph
import ReceiverMethod

namespace B1.V1.Receiver.Pour
open Surface F0029 Tests

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 80

def readingAt (h : Header) (cs : Columns) (u : Use) :=
  ((Lex.resolve 125 (globalsEnv h cs) false u.expr).map Lex.Value.uses).getD []

def Called (u : Use) := AppliedAt graph call d.h q d.cs d.ctx d.l next fn u .int

theorem argumentsOf {u : Use} (head : Derives u.arg)
    (rest : ∀ a ∈ u.rest, Derives (SourceSem.argValue a)) :
    ∀ arg ∈ u.site.args, Derives (SourceSem.argValue arg) :=
  List.forall_mem_cons.mpr ⟨head,rest⟩

private theorem originalCall {u : Use} (arm : Inside d.h next u)
    (name : u.id.text = fn.name.text)
    (lex : Lex.resolve 125 (globalsEnv d.h d.cs) false u.expr =
      some ⟨.int,readingAt d.h d.cs u⟩)
    (parts : ∀ arg ∈ u.site.args, Derives (SourceSem.argValue arg)) : Called u := by
  obtain ⟨s,w,r,env,clean,empty,leaves⟩ := setup
  exact insideCall s w r env.schema clean empty leaves rfl arm
    (List.mem_of_getElem? (i := 0) (by rfl')) name lex parts

private theorem firstParts : ∀ a ∈ first.site.args, Derives (SourceSem.argValue a) := by
  refine argumentsOf (Derives.add (Derives.project _ _ _) (Derives.project _ _ _)) ?_
  intro a mem
  cases List.mem_singleton.mp mem
  exact Derives.flat (.int _ _)

theorem callFive : Called first := by
  apply originalCall (inside (i := 4) (by rfl')) rfl (by rfl')
  exact firstParts

theorem callThree : Called second := by
  apply originalCall (inside (i := 5) (by rfl')) rfl (by rfl')
  refine argumentsOf (Derives.add (Derives.project _ _ _) (Derives.project _ _ _)) ?_
  intro a mem
  cases List.mem_singleton.mp mem
  exact Derives.flat (.int _ _)

namespace Mirror

def graph := receiverGraph% "mirrored"
def d := (inputs graph call.model).get (by decide +kernel)
def q := (classify graph call).get (by decide +kernel)
def next := d.ctx.frame.next
def fn := ((globals d.h.items).head?).get (by decide +kernel)
def arms := (arms? next.body).get (by decide +kernel)
def first := (arms.1[4]?.bind use?).get (by decide +kernel)

theorem reversed :
    d.cs.map Column.key = ["small","big"] ∧ Pour.d.cs.map Column.key = ["big","small"] ∧
    first.arm = Pour.first.arm ∧ fn = Pour.fn := by
  exact ⟨rfl,rfl,by rfl',by rfl'⟩

def Called := AppliedAt graph call d.h q d.cs d.ctx d.l next fn first .int

-- Change just the state declaration, leaving all arguments and uses in place.
theorem callFive : Called := by
  obtain ⟨⟨h,formed⟩,bound⟩ := classify_iff.mp (show classify graph call = some q by rfl')
  cases Option.some.inj (formed.original.symm.trans (show header graph call = some d.h by rfl'))
  have env : Schema d.cs d.ctx d.l := by
    refine ⟨by decide +kernel,by decide +kernel,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro c mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨rfl,.range 0 3⟩
    cases List.mem_singleton.mp later
    exact ⟨rfl,.range 0 5⟩
  have leaves : ∀ f ∈ globals d.h.items, Leaf.Covered f.body := by
    intro f mem
    cases List.mem_singleton.mp mem
    exact .tail (.cond (.lt (.path _ _ _) (.path _ _ _)) (.path _ _ _) (.path _ _ _))
  have arm : Inside d.h next first :=
    ⟨List.mem_of_getElem? (i := 1) (by rfl'),rfl,rfl,rfl,arms.1,arms.2.1,arms.2.2,
      rfl,List.mem_of_getElem? (i := 4) (by rfl')⟩
  let states := match SourceSem.load graph call.model with
    | .ready _ vs => vs
    | _ => []
  refine insideCall formed bound (starts := states) (by rfl') env ⟨rfl,rfl,rfl⟩ rfl leaves rfl arm
    (fn := fn) (List.mem_of_getElem? (i := 0) (by rfl')) rfl
    (v := ⟨.int,readingAt d.h d.cs first⟩) (by rfl') ?_
  exact firstParts

end Mirror
end B1.V1.Receiver.Pour
