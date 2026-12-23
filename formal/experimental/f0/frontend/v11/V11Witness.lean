import V11Cert

/-!
# Traces from the Rust engine

Reads the trace in a `spock check --json` report as states of a loaded model. Untrusted, like the
search: a decoded trace counts only once the kernel has replayed it. So a model with more states
than the search may visit can still get a counterexample.
-/

namespace F0.V11
open Lean Surface SourceSem

private def typed {α} : M α → Except String α
  | .ok a => .ok a
  | .error _ => .error "type"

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
  | .float _, .num ⟨z, e⟩ =>
    if z % 10 ^ e == 0 then pure (.int (z / 10 ^ e)) else throw "inexact float"
  | .char, .str x => match x.toList with
    | [c] => pure (.int c.toNat)
    | _ => throw "character"
  | .text, .str x => pure (.list (x.toList.map fun c => .int c.toNat))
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

/-- The states of the engine's trace, last first. -/
def engineTrace (g : Graph) (m path : String) : IO (List V) := do
  let text ← IO.FS.readFile path
  let read : Except String (List V) := do
    let (plan, _) ← prepare g m
    let .ok (_, items) := entryItems plan.view.graph | throw "unit"
    let .ok model := selectModel m items | throw "selection"
    let es := model.entries.filter fun | .refines .. => false | _ => true
    let .ok (_, env) := environment items es | throw "environment"
    let some (e, _) := setting es "init" | throw "init"
    let some (owner, _) := pair e | throw "init"
    let some d := declAt env owner.text | throw "state"
    let report ← Json.parse text
    let steps ← (← report.getObjVal? "trace").getArr?
    steps.toList.reverse.mapM fun s => do decodeValue env (.data d) (← s.getObjVal? "state")
  match read with
  | .ok vs => pure vs
  | .error e => throw (.userError s!"witness: {e}")

end F0.V11
