import ReceiverLet
import PourCalls

namespace B1.V1.Receiver.Pour
open Surface F0029

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 80

def pattern? : Pattern → Option Ident
  | .mk (.path ⟨[x],_⟩) _ => some x
  | _ => none

def explicit? : Expr → Option (Ident × Expr)
  | .mk (.struct _ [] fs _) _ => fs.findSome? fun (x,v) => v.map (x,·)
  | _ => none

def big := (pattern? first.pattern).get (by decide +kernel)
def small := (pattern? second.pattern).get (by decide +kernel)
def remSmall := (explicit? first.tail).get (by decide +kernel)
def remBig := (explicit? second.tail).get (by decide +kernel)

def names (h : Header) (cs : Columns) (x : Ident) (rhs : Expr) :=
  ((Lex.resolve 124 (globalsEnv h cs [localInt x]) false rhs).map Lex.Value.uses).getD []

private theorem smallRhs : Derives remSmall.2 := by
  exact Derives.sub (Derives.project _ _ _)
    (Derives.sub (Derives.flat (.path _ _ _)) (Derives.project _ _ _))

theorem assignSmall :
    AssignedAt graph call d.h q d.cs d.ctx d.l next fn first big remSmall.1 remSmall.2 := by
  refine AppliedAt.assign callFive ⟨_,_,rfl⟩ (by rfl') ⟨_,_,_,_,rfl,by rfl'⟩
    ⟨⟨1,by decide +kernel⟩,rfl,rfl⟩ (refs := names d.h d.cs big remSmall.2) (by rfl') ?_
  exact smallRhs

theorem assignBig :
    AssignedAt graph call d.h q d.cs d.ctx d.l next fn second small remBig.1 remBig.2 := by
  refine AppliedAt.assign callThree ⟨_,_,rfl⟩ (by rfl') ⟨_,_,_,_,rfl,by rfl'⟩
    ⟨⟨0,by decide +kernel⟩,rfl,rfl⟩ (refs := names d.h d.cs small remBig.2) (by rfl') ?_
  exact Derives.sub (Derives.project _ _ _)
    (Derives.sub (Derives.flat (.path _ _ _)) (Derives.project _ _ _))

-- The same assignment targets the opposite slot. Reuse the very same
-- subtree proof after checking that the original occurrence survived.
theorem mirrorSmall :
    AssignedAt Mirror.graph call Mirror.d.h Mirror.q Mirror.d.cs Mirror.d.ctx Mirror.d.l
      Mirror.next Mirror.fn Mirror.first big remSmall.1 remSmall.2 := by
  refine AppliedAt.assign Mirror.callFive ⟨_,_,rfl⟩ (by rfl') ⟨_,_,_,_,rfl,by rfl'⟩
    ⟨⟨0,by decide +kernel⟩,rfl,rfl⟩
    (refs := names Mirror.d.h Mirror.d.cs big remSmall.2) (by rfl') ?_
  exact smallRhs

end B1.V1.Receiver.Pour
