import CertifiedRun.Cover
import Surface.Json

/-! Common packet identity, declaration locations and lossless row input. -/
namespace CertifiedRun
open Lean (Json)
open Pipeline.Lowering

/-- The model instance includes the binding declarations in the frozen graph.
The caller and the observer compute these fields independently. -/
structure Identity where
  entry : String
  model : String
  bindings : String
  graph : String
  sources : String
  settings : String
  tools : String
  run : String
  deriving DecidableEq, Lean.FromJson

structure Site where
  file : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Lean.FromJson

/-- Keep declaration sites before the generic IR decoder erases them. -/
structure Sites where
  actions : Array Site
  fns : Array Site

def readRows (p : SpockIR.Program) (j : Json) (key : String) :
    Except String (List SpockIR.Val) := do
  let rows : List Json ← j.getObjValAs? _ key
  rows.mapM fun raw => do
    let x ← SpockIR.decodeVal raw
    unless SpockIR.encodeVal x == raw && vtB p (stateTy p) x do
      throw s!"invalid or lossy {key} value"
    return x

def declarations (raw : Json) (key : String) : Except String (Array Site) := do
  let decls : Array Json ← raw.getObjValAs? _ key
  decls.mapM fun f => f.getObjValAs? _ "span"

end CertifiedRun
