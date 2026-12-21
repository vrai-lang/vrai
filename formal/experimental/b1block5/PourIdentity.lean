import PourAssignments

namespace B1.V1.Receiver.Pour
open Surface F0029

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 80

def declaredBig : Lex.Binder := ⟨"big",⟨282,285⟩,.int⟩
def declaredSmall : Lex.Binder := ⟨"small",⟨298,303⟩,.int⟩

def smallNames : List Lex.Use :=
  [⟨.field,⟨775,780⟩,declaredSmall⟩,⟨.lexical,⟨784,787⟩,localInt big⟩,
   ⟨.field,⟨795,798⟩,declaredBig⟩]

def bigNames : List Lex.Use :=
  [⟨.field,⟨924,927⟩,declaredBig⟩,⟨.lexical,⟨931,936⟩,localInt small⟩,
   ⟨.field,⟨944,949⟩,declaredSmall⟩]

def literal? (u : Use) :=
  match u.rest with
  | [.mk none (.mk (.int z) p)] => some (z,p)
  | _ => none

-- Check the token and declaration together. Exchanging field and local
-- would still preserve the spelling, sort and charge.
theorem identity :
    literal? first = some (5,⟨730,731⟩) ∧ literal? second = some (3,⟨886,887⟩) ∧
    fn.params.mapM Pass.formal = some [⟨"m",⟨322,323⟩,.int⟩,⟨"n",⟨330,331⟩,.int⟩] ∧
    localInt big = ⟨"big",⟨697,700⟩,.int⟩ ∧ localInt small = ⟨"small",⟨851,856⟩,.int⟩ ∧
    localInt big ≠ declaredBig ∧ localInt small ≠ declaredSmall ∧
    names d.h d.cs big remSmall.2 = smallNames ∧ names d.h d.cs small remBig.2 = bigNames ∧
    (q.reading.uses.drop 10).take 3 = readingAt d.h d.cs first ∧
    (q.reading.uses.drop 19).take 3 = readingAt d.h d.cs second ∧
    (q.reading.uses.drop 16).take 3 = smallNames ∧ (q.reading.uses.drop 23).take 3 = bigNames ∧
    (match remSmall.2 with | .mk _ p => p) = ⟨770,799⟩ ∧
    (match remBig.2 with | .mk _ p => p) = ⟨919,950⟩ ∧
    measure (prices d.h) 238 false true remSmall.2 = some ⟨4,0,4,7⟩ ∧
    measure (prices d.h) 238 false true remBig.2 = some ⟨4,0,4,7⟩ := by
  refine ⟨by rfl',by rfl',by rfl',rfl,rfl,by decide +kernel,by decide +kernel,
    by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',rfl,rfl,by rfl',by rfl'⟩

end B1.V1.Receiver.Pour
