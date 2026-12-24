import V11FloatCodec
import Lean.Data.Json

/-!
# Reading a float from JSON

`[width, bits]`, two whole numbers. This is for tools that propose a trace, and no proof may import it.
What `spock_report` writes for a float is a number or a string, has lost the width and is refused.
-/

namespace F0.V11.Ieee
open Lean (Json)

def natural : Json → Option Nat
  | .num ⟨.ofNat n, 0⟩ => some n
  | _ => none

def readWire : Json → Except String Wire
  | .arr #[a, b] => match natural a, natural b with
    | some w, some b => .ok ⟨w, b⟩
    | _, _ => .error "not two whole numbers"
  | _ => .error "not a pair"

/-- The bits of a float of the declared width. -/
def readFloat (w : Width) (j : Json) : Except String Nat := do
  match decode w (← readWire j) with
  | .ok b => .ok b
  | .error .width => .error "width"
  | .error .range => .error "range"
  | .error .nan => .error "noncanonical NaN"

def writeFloat (w : Width) (b : Nat) : Json := .arr #[.num (encode w b).width, .num (encode w b).bits]

end F0.V11.Ieee
