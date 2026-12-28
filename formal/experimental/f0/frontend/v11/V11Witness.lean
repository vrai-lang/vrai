import V11Cert
import V11FloatWire
import V11Temporal

/-!
# Traces from the Rust engine

Reads the trace in a `spock check --json` report as states of a loaded model. Untrusted, like the
search: a decoded trace counts only once the kernel has replayed it. So a model with more states
than the search may visit can still get a counterexample.
-/

namespace F0.V11
open Lean Surface SourceSem

def typed {α} : M α → Except String α
  | .ok a => .ok a
  | .error _ => .error "type"

/-- A float is `[width, bits]`, at the width of its declared type. The report of `spock check --json`
writes a number or a string instead, which has lost the bits, and is refused. -/
def readFloat (width : Nat) (j : Json) : Except String V := do
  let some w := floatWidth width | throw "float width"
  pure (Ieee.toV w (← Ieee.readFloat w j))

/-- Spock reports fixed-width integers as a type and a canonical decimal string.
Even the largest u64 and the smallest i64 fit in 20 characters. -/
def readBits (signed : Bool) (width : Nat) (j : Json) : Except String V := do
  let .obj fields := j | throw "fixed-width integer"
  unless fields.size == 2 && fixedWidth (← j.getObjValAs? String "type") == some (signed, width) do
    throw "fixed-width integer type"
  let digits ← j.getObjValAs? String "value"
  unless digits.utf8ByteSize ≤ 20 do throw "fixed-width integer length"
  let some z := digits.toInt? | throw "fixed-width integer digits"
  unless toString z == digits do throw "noncanonical fixed-width integer"
  let .ok v := fit signed width z | throw "fixed-width integer out of range"
  pure v

/-- Rebuild the order tag only for an already reduced, in-range pair. -/
def readRatPair (n d : Int) : Except String V := do
  let .ok v := ratMk n d | throw "rational"
  unless v.same (ratValue n d) do throw "rational"
  return v

/-- `n` or `n/d`. -/
def readRational (x : String) : Except String V :=
  match (x.splitOn "/").map String.toInt? with
  | [some n] => readRatPair n 1
  | [some n, some d] => readRatPair n d
  | _ => throw "rational"

/-- `serde` writes a payload as the type it would be: one value bare, several in an array, named
ones as an object. The linker prefixes a name with its file, which the engine leaves out. -/
partial def decodeValue (env : Env) (t : Ty) (j : Json) : Except String V := do
  let all := fun (ts : List Ty) (js : List Json) => do
    unless ts.length == js.length do throw "arity"
    (ts.zip js).mapM fun (t, j) => decodeValue env t j
  let known := fun (label name : String) => label == name || label.endsWith ("::" ++ name)
  match t, j with
  | .bool, .bool b => pure (.bool b)
  | .int, .num ⟨z, 0⟩ | .nat, .num ⟨z, 0⟩ | .range .., .num ⟨z, 0⟩ => pure (.int z)
  | .bits signed width, j => readBits signed width j
  | .float w, j => readFloat w j
  | .rat, .str x => readRational x
  | .char, .str x => match x.toList with
    | [c] => pure (.int c.toNat)
    | _ => throw "character"
  | .text, .str x => pure (.ofString x)
  | .tuple ts, .arr js => do pure (.con 0 (← all ts js.toList))
  | .set t, .arr js | .seq t, .arr js => do pure (.list (← js.toList.mapM (decodeValue env t)))
  | .map k v, .arr js => do pure (.list (← js.toList.mapM fun
      | .arr #[a, b] => do pure (.con 0 (← all [k, v] [a, b]))
      | _ => throw "entry"))
  | .opt _, .str "None" => pure (.con 0 [])
  | .opt t, j => do pure (.con 1 [← decodeValue env t (← j.getObjVal? "Some")])
  | .data d, j => do
    let named := fun (fs : List (String × Ty)) (j : Json) => fs.mapM fun (x, t) => do
      decodeValue env t (← j.getObjVal? x)
    let pick := fun (labels : List String) (name : String) => do
      let [(_, i)] := labels.zipIdx.filter (known ·.1 name) | throw s!"constructor {name}"
      return i
    let rows ← typed (signature env d)
    match ← typed (decl env d), j with
    | .atoms ls, .str x => do pure (.con (← pick ls x) [])
    | .struct _, j => do pure (.con 0 (← named (rows.headD []) j))
    | .variant cs, .str x => do pure (.con (← pick (cs.map (·.name.text)) x) [])
    | .variant cs, .obj o => match o.toList with
      | [(x, j)] => do
        let i ← pick (cs.map (·.name.text)) x
        let fs := (nth rows i).getD []
        pure (.con i (← match fs, j with
          | [("", t)], j => do pure [← decodeValue env t j]
          | ("", _) :: _, .arr js => all (fs.map (·.2)) js.toList
          | fs, j => named fs j))
      | _ => throw "constructor"
    | _, _ => throw "declared value"
  | _, _ => throw "value"

/-- The name that the engine gives a constructor: without the file that the linker puts before it. -/
def bareName (label : String) : String := (label.splitOn "::").getLastD label

/-- The other way around: a value as `decodeValue` reads it. -/
partial def encodeValue (env : Env) (t : Ty) (v : V) : Except String Json := do
  let all := fun (ts : List Ty) (vs : List V) => do
    unless ts.length == vs.length do throw "arity"
    (ts.zip vs).mapM fun (t, v) => encodeValue env t v
  let many := fun (js : List Json) => Json.arr js.toArray
  let text := fun (vs : List V) => vs.mapM fun
    | .int (.ofNat n) => pure (Char.ofNat n)
    | _ => throw "character"
  match t, v with
  | .bool, .bool b => pure (.bool b)
  | .int, .int z | .nat, .int z | .range .., .int z => pure (.num ⟨z, 0⟩)
  | .bits signed width, .int z =>
    let tag := (if signed then "i" else "u") ++ toString width
    pure (.mkObj [("type", .str tag), ("value", .str (toString z))])
  | .float w, v => do
    let some w := floatWidth w | throw "float width"
    let some b := Ieee.ofV w v | throw "float"
    pure (Ieee.writeFloat w b)
  | .rat, .con _ [.int n, .int d] => pure (.str (if d == 1 then toString n else s!"{n}/{d}"))
  | .char, v => do pure (.str (String.ofList (← text [v])))
  | .text, .con 0 vs => do pure (.str (String.ofList (← text vs)))
  | .tuple ts, .con 0 vs => do pure (many (← all ts vs))
  | .set t, .list vs | .seq t, .list vs => do pure (many (← vs.mapM (encodeValue env t)))
  | .map k t, .list vs => do pure (many (← vs.mapM fun
      | .con 0 [a, b] => do pure (many (← all [k, t] [a, b]))
      | _ => throw "entry"))
  | .opt _, .con 0 [] => pure (.str "None")
  | .opt t, .con 1 [v] => do pure (.mkObj [("Some", ← encodeValue env t v)])
  | .data d, .con i vs => do
    let named := fun (fs : List (String × Ty)) => do
      pure (Json.mkObj ((fs.map (·.1)).zip (← all (fs.map (·.2)) vs)))
    let rows ← typed (signature env d)
    match ← typed (decl env d) with
    | .atoms ls =>
      let some x := ls[i]? | throw "constructor"
      pure (.str (bareName x))
    | .struct _ => named (rows.headD [])
    | .variant cs =>
      let some c := cs[i]? | throw "constructor"
      let x := bareName c.name.text
      let fs := (nth rows i).getD []
      if fs.isEmpty then pure (.str x) else
      let js ← match fs, vs with
        | [("", t)], [v] => encodeValue env t v
        | ("", _) :: _, vs => pure (many (← all (fs.map (·.2)) vs))
        | fs, _ => named fs
      pure (.mkObj [(x, js)])
  | _, _ => throw "value"

/-- The names of a model, and the type of its states. -/
def stateType (g : Graph) (m : String) : Except String (Env × Ty) := do
  let (plan, _) ← prepare g m
  let .ok (_, items) := entryItems plan.view.graph | throw "unit"
  let .ok model := selectModel m items | throw "selection"
  let es := entriesOf model
  let .ok (_, env) := environment items es | throw "environment"
  let some (e, _) := setting es "init" | throw "init"
  let some (owner, _) := pair e | throw "init"
  let some d := declAt env owner.text | throw "state"
  pure (env, .data d)

/-- The states of the engine's trace, last first. -/
def engineTrace (g : Graph) (m path : String) : IO (List V) := do
  let text ← IO.FS.readFile path
  let read : Except String (List V) := do
    let (env, t) ← stateType g m
    let report ← Json.parse text
    let steps ← (← report.getObjVal? "trace").getArr?
    steps.toList.reverse.mapM fun s => do decodeValue env t (← s.getObjVal? "state")
  match read with
  | .ok vs => pure vs
  | .error e => throw (.userError s!"witness: {e}")

/-- A lasso of the engine: its states first to last, named as in a trace, and the place that the last one goes
back to, or none if it stutters. Never read one with `engineTrace`, which reverses. -/
def engineLasso (g : Graph) (m : String) (j : Json) : Except String (Loop V) := do
  let (env, t) ← stateType g m
  let states ← (← (← j.getObjVal? "states").getArr?).toList.mapM (decodeValue env t)
  let ending ← match ← j.getObjVal? "back" with
    | .null => pure Ending.stutters
    | .num ⟨.ofNat to, 0⟩ => pure (.back to)
    | _ => throw "lasso ending"
  match Loop.of states ending with
  | some l => pure l
  | none => throw "the lasso goes back to no state"

/-- The same lasso as a result reports it. It must read back as the one that was proved. -/
def lassoReport (g : Graph) (m : String) (l : Loop V) : Except String Json := do
  let (env, t) ← stateType g m
  let states ← l.states.mapM (encodeValue env t)
  let j := Json.mkObj [("states", .arr states.toArray),
    ("back", match l.ending with | .stutters => .null | .back to => .num to)]
  unless (← engineLasso g m j) = l do throw "the lasso does not read back"
  pure j

end F0.V11
