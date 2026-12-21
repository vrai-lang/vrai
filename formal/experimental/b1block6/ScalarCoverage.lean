import ScalarEmission

namespace B1.V1.Receiver
open Surface F0029

-- Historical Block 6 coverage, retained for controls only. The written else expression has
-- its own block node in the lexical pass, even though visit unwraps it.
def supported : Nat → Expr → Bool
  | 0, _ => false
  | n+1, e =>
    match e with
    | .mk (.int _) _ | .mk (.bool _) _ | .mk (.path ⟨[_],_⟩) _
    | .mk (.field (.mk .selfValue _) _) _ => true
    | .mk (.unary .not a) _ => supported n a
    | .mk (.binary o a b) _ => op o && supported n a && supported n b
    | .mk (.call (.mk (.path ⟨[_],_⟩) _) args) _ =>
      args.all fun arg => supported n (SourceSem.argValue arg)
    | .mk (.block (.mk [] a _)) _ => supported n a
    | .mk (.if_ g (.mk [] a _) (some b@(.mk (.block (.mk [] _ _)) _))) _ =>
      supported n g && supported n a && supported n b
    | _ => false

end B1.V1.Receiver
