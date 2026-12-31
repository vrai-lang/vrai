import TraceInput
import SemQuote

/-!
# Experimental numbered observations of a supplied V11 path

The reader checks structured parser output. Parsing, capture and quotation are
outside the kernel. The path and all observation tests use the same loaded
model. A rejected path leaves the existence of other matching runs open.
-/

namespace F0.V11.TraceChanges
open TraceInput
open Lean (Json)
set_option Elab.async false

inductive PathStep where
  | field (name : Surface.Ident)
  | component (index : Nat) (span : Surface.Span)
  | index (key : Surface.Expr)
  deriving Lean.ToExpr

structure Change where
  path : List PathStep
  value : Surface.Expr
  span : Surface.Span
  deriving Lean.ToExpr

structure Row where
  line : Nat
  number : String
  origin : Nat
  length : Nat
  changes : List Change
  deriving Lean.ToExpr

structure Envelope where
  bytes : Nat
  rows : List Row
  deriving Lean.ToExpr

namespace Wire
open Surface

def step (j : Json) : D PathStep := do
  let (k, v) ← variant j
  match k with
  | "Field" => return .field (← decodeIdent v)
  | "Component" =>
    let (i, s) ← Surface.pair nat decodeSpan v
    unless i < 4294967296 do throw "component outside u32"
    return .component i s
  | "Index" => return .index (← decodeExpr v)
  | _ => throw "unknown path step"

def encStep : PathStep → Json
  | .field n => tag "Field" (encIdent n)
  | .component i s => tag "Component" (.arr #[jnat i, encSpan s])
  | .index e => tag "Index" (encExpr e)

def encChange (c : Change) : Json :=
  obj [("path", jlist encStep c.path), ("value", encExpr c.value), ("span", encSpan c.span)]

def encRow (r : Row) : Json :=
  obj [("line", jnat r.line), ("number", .str r.number), ("origin", jnat r.origin),
       ("length", jnat r.length), ("changes", jlist encChange r.changes)]

def encode (e : Envelope) : Json :=
  obj [("bytes", jnat e.bytes), ("rows", jlist encRow e.rows)]

-- Check nested expression and path spans too, including index_span and
-- component pairs. Real spans are nonempty byte intervals in their change.
partial def spans (outer : Span) (j : Json) : D Unit := do
  match j with
  | .arr xs => for x in xs do spans outer x
  | .obj fields =>
    match (j.getObjVal? "lo").bind nat, (j.getObjVal? "hi").bind nat with
    | .ok lo, .ok hi =>
      unless outer.lo ≤ lo ∧ lo < hi ∧ hi ≤ outer.hi do throw "span outside change"
    | _, _ => pure () -- a range expression also has lo and hi children
    if let .ok _ := j.getObjVal? "index_span" then
      let i ← nat (← fld j "index")
      unless i < 4294967296 do throw "expression component outside u32"
    for (_, v) in fields.toList do spans outer v
  | _ => pure ()

def change (j : Json) : D Change := do
  let s ← decodeSpan (← fld j "span")
  spans s j
  let path ← list step (← fld j "path")
  let .field _ :: _ := path | throw "expected field first"
  return ⟨path, ← decodeExpr (← fld j "value"), s⟩

def row (j : Json) : D Row := do
  let line ← nat (← fld j "line")
  let number ← str (← fld j "number")
  let origin ← nat (← fld j "origin")
  let length ← nat (← fld j "length")
  let changes ← list change (← fld j "changes")
  unless !number.isEmpty && number.toList.all Char.isDigit && !changes.isEmpty do
    throw "empty or unnumbered row"
  let mut last := 0
  for c in changes do
    unless last ≤ c.span.lo ∧ c.span.hi ≤ length do throw "unordered or out-of-bounds change"
    last := c.span.hi
  return ⟨line, number, origin, length, changes⟩

def decode (j : Json) : D Envelope := do
  let e : Envelope := ⟨← nat (← fld j "bytes"), ← list row (← fld j "rows")⟩
  if e.rows.isEmpty then throw "empty trace"
  if e.bytes ≥ 4294967296 then throw "invalid trace extent"
  let mut line := 0
  let mut last := 0
  for r in e.rows do
    let gap := if line == 0 then r.line else r.line - line + 1
    unless line < r.line ∧ last + gap + r.number.utf8ByteSize ≤ r.origin ∧
        r.origin + r.length ≤ e.bytes do throw "invalid row extent"
    line := r.line
    last := r.origin + r.length
  unless encode e == j do throw "trace did not round-trip"
  return e

end Wire

open Lean in
elab "changes% " file:str : term => do
  match Json.parse (← IO.FS.readFile file.getString) >>= Wire.decode with
  | .ok e => return toExpr e
  | .error why => throwError "{file.getString}: {why}"

/-- The program and the un-erased field table come from the very same
graph and model. stateType resolves the init receiver in its environment. -/
theorem layout_bound {g m p layout} (h : loadLayout g m = some (p, layout)) :
    (read g m).toOption = some p ∧
    ∃ env d fs, (stateType g m).toOption = some (env, Ty.data d) ∧
      (decl env d).toOption = some (.struct fs) ∧ (fieldTypes env fs).toOption = some layout := by
  unfold loadLayout at h
  obtain ⟨q, loaded, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨env, t⟩, typed, h⟩ := Option.bind_eq_some_iff.mp h
  cases t <;> try contradiction
  rename_i d
  obtain ⟨declaration, found, h⟩ := Option.bind_eq_some_iff.mp h
  cases declaration <;> try contradiction
  rename_i fs
  obtain ⟨fields, named, h⟩ := Option.bind_eq_some_iff.mp h
  change some (q, fields) = some (p, layout) at h
  cases h
  exact ⟨loaded, env, d, fs, typed, found, named⟩

inductive Reason where
  | model | row | overlap | path | field | arity | bounds | negative | expression
  deriving DecidableEq, Repr

structure Difference where
  line : Nat
  field : String
  index : Nat
  seen : Int
  actual : Int
  deriving DecidableEq, Repr

inductive Result where
  | unsupported (reason : Reason)
  | illegal
  | agrees
  | differs (first : Difference)
  deriving DecidableEq, Repr

private def literal (e : Surface.Expr) : Except Reason (Option Int) := do
  -- The parser represents i64::MIN directly, other negatives with unary negation.
  match e with
  | .mk (.unary .neg _) _ => throw .negative
  | _ => pure ()
  let some x := scalar e | throw .expression
  match x with
  | some z =>
    if z < 0 then throw .negative
    if z > 9223372036854775807 then throw .expression
  | none => pure ()
  return x

private def compareSlot (line : Nat) (field : String) (vs : List V) (i : Nat)
    (e : Surface.Expr) : Except Reason (Option Difference) := do
  let some (.int z) := nth vs i | throw .bounds
  let x ← literal e
  if column i x vs then return none
  let some seen := x | throw .expression
  return some ⟨line, field, i, seen, z⟩

private def compareChange (layout : Layout) (s : V) (line : Nat) (c : Change) :
    Except Reason (Option Difference) := do
  let .field name :: rest := c.path | throw .path
  let some vs := tupleAt layout name.text s | throw .field
  match rest with
  | [] =>
    let .mk (.tuple es) _ := c.value | throw .expression
    unless es.length == vs.length do throw .arity
    -- Validate every slot even when a previous literal already differs.
    let ds ← es.zipIdx.mapM fun (e, i) => compareSlot line name.text vs i e
    if aligned element es vs then return none
    let some d := ds.findSome? id | throw .expression
    return some d
  | [.component i _] => compareSlot line name.text vs i c.value
  | _ => throw .path

private def overlaps (a b : Change) : Bool :=
  match a.path, b.path with
  | .field x :: xs, .field y :: ys =>
    x.text == y.text && match xs, ys with
      | [.component i _], [.component j _] => i == j
      | _, _ => true
  | _, _ => true

private def inspectRow (layout : Layout) (r : Row) (s : V) :
    Except Reason (Option Difference) := do
  if r.changes.isEmpty then throw .row
  let mut prior : List Change := []
  let mut first : Option Difference := none
  for c in r.changes do
    if prior.any (overlaps c) then throw .overlap
    prior := c :: prior
    let d ← compareChange layout s r.line c
    first := first.orElse fun _ => d
  return first

def tests (layout : Layout) (e : Envelope) : List (List (V → Bool)) :=
  e.rows.map fun r => r.changes.map fun c => fun s =>
    match compareChange layout s r.line c with
    | .ok none => true
    | _ => false

/-- Check the entire supplied path, including clean V11 diagnostics, before
reporting any mismatch. No separate choice of witness per change or row. -/
def check (g : Surface.Graph) (m : String) (e : Envelope) (states : List V) : Result :=
  match loadLayout g m with
  | none => .unsupported .model
  | some (p, layout) =>
    if e.rows.isEmpty then .unsupported .row
    else if states.length != e.rows.length || !legal p states.reverse then .illegal
    else
      match (e.rows.zip states).mapM (fun (r, s) => inspectRow layout r s) with
      | .error reason => .unsupported reason
      | .ok ds =>
        match ds.findSome? id with
        | some d => .differs d
        | none => if candidate p (tests layout e) states then .agrees else .illegal

theorem agrees_sound {g m e states} (h : check g m e states = .agrees) :
    ∃ p layout, loadLayout g m = some (p, layout) ∧ p.path states.reverse ∧
      (tests layout e).length = states.length ∧ ∀ row v, (row, v) ∈ (tests layout e).zip states →
        ∀ test ∈ row, test v = true := by
  unfold check at h
  split at h <;> try contradiction
  rename_i p layout loaded
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i ok
  exact ⟨p, layout, loaded, candidate_sound ok⟩

end F0.V11.TraceChanges
