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

def literal (e : Surface.Expr) : Except Reason (Option Int) := do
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

def overlaps (a b : Change) : Bool :=
  match a.path, b.path with
  | .field x :: xs, .field y :: ys =>
    x.text == y.text && match xs, ys with
      | [.component i _], [.component j _] => i == j
      | _, _ => true
  | _, _ => true

-- The same width lookup as tupleAt, before there is any state to project.
private def width (layout : Layout) (name : String) : Option Nat :=
  if distinct (layout.map Prod.fst) && layout.all (fun f => intField f.2) then
    match position (· == name) (layout.map Prod.fst) with
    | some i =>
      match nth layout i with
      | some (field, .tuple ts) => if field = name then some ts.length else none
      | _ => none
    | none => none
  else none

private theorem width_sound {layout name n} (h : width layout name = some n) :
    distinct (layout.map Prod.fst) = true ∧
    layout.all (fun f => intField f.2) = true ∧
    ∃ i ts, position (· == name) (layout.map Prod.fst) = some i ∧
      nth layout i = some (name, .tuple ts) ∧ ts.length = n := by
  unfold width at h
  split at h <;> try contradiction
  rename_i valid
  split at h <;> try contradiction
  rename_i i pos
  split at h <;> try contradiction
  rename_i field ts slot
  split at h <;> try contradiction
  rename_i eq
  subst field
  exact ⟨(Bool.and_eq_true_iff.mp valid).1, (Bool.and_eq_true_iff.mp valid).2,
    i, ts, pos, slot, Option.some.inj h⟩

private def validateAll {α : Type} (f : α → Except Reason Unit) : List α → Except Reason Unit
  | [] => .ok ()
  | x :: xs => match f x with
    | .error why => .error why
    | .ok () => validateAll f xs

private theorem validated {α : Type} {f : α → Except Reason Unit} {xs : List α}
    (h : validateAll f xs = .ok ()) : ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [validateAll] at h
    split at h <;> try contradiction
    rename_i ok
    exact List.forall_mem_cons.mpr ⟨ok, ih h⟩

private def slot (e : Surface.Expr) : Except Reason Unit :=
  match literal e with
  | .ok _ => .ok ()
  | .error why => .error why

private def mask (n : Nat) (rest : List PathStep) (e : Surface.Expr) : Except Reason Unit :=
  match rest with
  | [] => match e with
    | .mk (.tuple es) _ => if es.length = n then validateAll slot es else .error .arity
    | _ => .error .expression
  | [.component i _] => if i < n then slot e else .error .bounds
  | _ => .error .path

private def validateChange (layout : Layout) (c : Change) : Except Reason Unit :=
  match c.path with
  | .field name :: rest =>
    match width layout name.text with
    | some n => mask n rest c.value
    | none => .error .field
  | _ => .error .path

/-- Holes use the same indexed slot as literals, including in a whole tuple. -/
def ValidMask (n : Nat) (rest : List PathStep) (e : Surface.Expr) : Prop :=
  (rest = [] ∧ ∃ es span, e = .mk (.tuple es) span ∧ es.length = n ∧
    ∀ x ∈ es, ∃ value, literal x = .ok value) ∨
  (∃ i span, rest = [.component i span] ∧ i < n ∧ ∃ value, literal e = .ok value)

def ValidChange (layout : Layout) (c : Change) : Prop :=
  distinct (layout.map Prod.fst) = true ∧
  layout.all (fun f => intField f.2) = true ∧
  ∃ name rest i ts, c.path = .field name :: rest ∧
    position (· == name.text) (layout.map Prod.fst) = some i ∧
    nth layout i = some (name.text, .tuple ts) ∧ ValidMask ts.length rest c.value

private theorem slot_sound {e} (h : slot e = .ok ()) : ∃ value, literal e = .ok value := by
  unfold slot at h
  split at h <;> try contradiction
  rename_i value eq
  exact ⟨value, eq⟩

private theorem mask_sound {n rest e} (h : mask n rest e = .ok ()) : ValidMask n rest e := by
  unfold mask at h
  split at h <;> try contradiction
  · split at h <;> try contradiction
    rename_i es span
    split at h <;> try contradiction
    rename_i len
    exact Or.inl ⟨rfl, es, span, rfl, len, fun x hx => slot_sound (validated h x hx)⟩
  · rename_i i span
    split at h <;> try contradiction
    rename_i bound
    exact Or.inr ⟨i, span, rfl, bound, slot_sound h⟩

private theorem change_sound {layout c} (h : validateChange layout c = .ok ()) :
    ValidChange layout c := by
  unfold validateChange at h
  split at h <;> try contradiction
  rename_i name rest path
  split at h <;> try contradiction
  rename_i n found
  obtain ⟨unique, ints, i, ts, pos, field, rfl⟩ := width_sound found
  exact ⟨unique, ints, name, rest, i, ts, path, pos, field, mask_sound h⟩

private def validateWrites (layout : Layout) (prior : List Change) : List Change → Except Reason Unit
  | [] => .ok ()
  | c :: cs =>
    if prior.any (overlaps c) then .error .overlap
    else match validateChange layout c with
      | .error why => .error why
      | .ok () => validateWrites layout (c :: prior) cs

def validateRow (layout : Layout) (r : Row) : Except Reason Unit :=
  if r.changes.isEmpty then .error .row else validateWrites layout [] r.changes

def ValidRow (layout : Layout) (r : Row) : Prop :=
  r.changes.isEmpty = false ∧ (∀ c ∈ r.changes, ValidChange layout c) ∧
    r.changes.Pairwise (fun earlier later => overlaps later earlier = false)

private theorem writes_sound {layout prior cs} (h : validateWrites layout prior cs = .ok ()) :
    (∀ c ∈ cs, ValidChange layout c) ∧
    cs.Pairwise (fun earlier later => overlaps later earlier = false) ∧
    ∀ c ∈ cs, ∀ b ∈ prior, overlaps c b = false := by
  induction cs generalizing prior with
  | nil => simp
  | cons c cs ih =>
    rw [validateWrites] at h
    split at h <;> try contradiction
    rename_i disjoint
    split at h <;> try contradiction
    rename_i valid
    obtain ⟨tail, pairs, fresh⟩ := ih h
    refine ⟨List.forall_mem_cons.mpr ⟨change_sound valid, tail⟩,
      List.pairwise_cons.mpr ⟨fun d hd => fresh d hd c (by simp), pairs⟩, ?_⟩
    have freshHead := List.any_eq_false.mp (Bool.eq_false_iff.mpr disjoint)
    refine List.forall_mem_cons.mpr ⟨fun b hb => Bool.eq_false_iff.mpr (freshHead b hb), ?_⟩
    exact fun d hd b hb => fresh d hd b (List.mem_cons_of_mem _ hb)

theorem row_sound {layout r} (h : validateRow layout r = .ok ()) : ValidRow layout r := by
  unfold validateRow at h
  split at h <;> try contradiction
  rename_i nonempty
  obtain ⟨valid, pairs, _⟩ := writes_sound h
  exact ⟨Bool.eq_false_iff.mpr nonempty, valid, pairs⟩

-- Scan past differences to retain later errors, but keep the first difference.
private def inspectAll {α : Type} (f : α → Except Reason (Option Difference)) :
    List α → Except Reason (Option Difference)
  | [] => .ok none
  | x :: xs =>
    match f x with
    | .error why => .error why
    | .ok d => match inspectAll f xs with
      | .error why => .error why
      | .ok later => .ok (d.orElse fun _ => later)

private def inspectRow (layout : Layout) (r : Row) (s : V) : Except Reason (Option Difference) :=
  match validateRow layout r with
  | .error why => .error why
  | .ok () => inspectAll (compareChange layout s r.line) r.changes

/-- Keep errors visible to a future search reader. Only a supplied candidate
uses the Boolean projection below, where a failed read cannot be evidence. -/
def observe (layout : Layout) (r : Row) (c : Change) (s : V) : Except Reason (Option Difference) :=
  compareChange layout s r.line c

private def matchesChange (layout : Layout) (r : Row) (c : Change) (s : V) : Bool :=
  match observe layout r c s with
  | .ok none => true
  | _ => false

private def tests (layout : Layout) (e : Envelope) : List (List (V → Bool)) :=
  e.rows.map fun r => r.changes.map (matchesChange layout r)

structure Plan where private mk ::
  program : Program
  layout : Layout
  envelope : Envelope

/-- Compare a supplied witness after preparation. False also covers a state
that cannot be projected. A search must retain errors from `observe` on each
proposed state, since discarding such a state could produce a false no-match.
Only a passing candidate is evidence for `prepared_agrees`. -/
def Plan.tests (plan : Plan) := TraceChanges.tests plan.layout plan.envelope

/-- Input is the ordered envelope from Wire.decode. No path or search budget
is consulted, even for the last change of the last observation. -/
def prepare (g : Surface.Graph) (m : String) (e : Envelope) : Except Reason Plan :=
  match loadLayout g m with
  | none => .error .model
  | some (p, layout) =>
    if e.rows.isEmpty then .error .row
    else match validateAll (validateRow layout) e.rows with
      | .error why => .error why
      | .ok () => .ok ⟨p, layout, e⟩

/-- Malformed wire data and unsupported observations remain distinct. -/
inductive InputError where
  | malformed (why : String)
  | unsupported (why : Reason)

def readPlan (g : Surface.Graph) (m : String) (j : Json) : Except InputError Plan :=
  match Wire.decode j with
  | .error why => .error (.malformed why)
  | .ok e => match prepare g m e with
    | .error why => .error (.unsupported why)
    | .ok plan => .ok plan

private theorem prepare_parts {g m e plan} (h : prepare g m e = .ok plan) :
    loadLayout g m = some (plan.program, plan.layout) ∧ plan.envelope = e ∧
    e.rows.isEmpty = false ∧ ∀ r ∈ e.rows, validateRow plan.layout r = .ok () := by
  unfold prepare at h
  split at h <;> try contradiction
  rename_i p layout loaded
  split at h <;> try contradiction
  rename_i nonempty
  split at h <;> try contradiction
  rename_i valid
  cases h
  exact ⟨loaded, rfl, Bool.eq_false_iff.mpr nonempty, validated valid⟩

theorem prepare_sound {g m e plan} (h : prepare g m e = .ok plan) :
    loadLayout g m = some (plan.program, plan.layout) ∧
    Bound g m plan.program.scope plan.program ∧ plan.envelope = e ∧
    e.rows.isEmpty = false ∧ ∀ r ∈ e.rows, ValidRow plan.layout r := by
  obtain ⟨loaded, same, nonempty, rows⟩ := prepare_parts h
  refine ⟨loaded, ⟨?_, rfl⟩, same, nonempty, fun r hr => row_sound (rows r hr)⟩
  have readOk := (layout_bound loaded).1
  cases eq : read g m with
  | error _ =>
    rw [eq] at readOk
    contradiction
  | ok p =>
    rw [eq] at readOk
    change some p = some plan.program at readOk
    rw [Option.some.inj readOk]

theorem readPlan_sound {g m j plan} (h : readPlan g m j = .ok plan) :
    Wire.decode j = .ok plan.envelope ∧ prepare g m plan.envelope = .ok plan := by
  unfold readPlan at h
  split at h <;> try contradiction
  rename_i e decoded
  split at h <;> try contradiction
  rename_i q prepared
  cases h
  rw [(prepare_parts prepared).2.1]
  exact ⟨decoded, prepared⟩

/-- Check the entire supplied path, including clean V11 diagnostics, before
reporting any mismatch. No separate choice of witness per change or row. -/
def check (g : Surface.Graph) (m : String) (e : Envelope) (states : List V) : Result :=
  match loadLayout g m with
  | none => .unsupported .model
  | some (p, layout) =>
    if e.rows.isEmpty then .unsupported .row
    else if states.length != e.rows.length || !legal p states.reverse then .illegal
    else
      match inspectAll (fun pair : Row × V => inspectRow layout pair.1 pair.2) (e.rows.zip states) with
      | .error reason => .unsupported reason
      | .ok (some d) => .differs d
      | .ok none => if candidate p (tests layout e) states then .agrees else .illegal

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
  rename_i ok
  exact ⟨p, layout, loaded, candidate_sound ok⟩

private theorem inspect_clear {α : Type} {f : α → Except Reason (Option Difference)} {xs : List α}
    (h : ∀ x ∈ xs, f x = .ok none) : inspectAll f xs = .ok none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp h
    simp only [inspectAll, head, ih tail, Option.orElse]

private theorem candidate_clear {p layout} {e : Envelope} {states}
    (rows : ∀ r ∈ e.rows, validateRow layout r = .ok ())
    (ok : candidate p (tests layout e) states = true) :
    inspectAll (fun pair : Row × V => inspectRow layout pair.1 pair.2) (e.rows.zip states) =
      .ok none := by
  have each := (candidate_sound ok).2.2
  apply inspect_clear
  rintro ⟨r, s⟩ mem
  change inspectRow layout r s = .ok none
  rw [inspectRow, rows r (List.of_mem_zip mem).1]
  apply inspect_clear
  intro c hc
  have paired : (r.changes.map (matchesChange layout r), s) ∈ (tests layout e).zip states := by
    rw [tests, List.zip_map_left]
    exact List.mem_map.mpr ⟨(r, s), mem, rfl⟩
  have pass := each _ _ paired (matchesChange layout r c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
  unfold matchesChange observe at pass
  split at pass <;> first | assumption | contradiction

/-- Only a successful candidate crosses this bridge. It retains exactly the
loaded scope and a clean diagnostic at every state of this one path. -/
theorem prepared_agrees {g m e plan states} (prepared : prepare g m e = .ok plan)
    (ok : candidate plan.program plan.tests states = true) :
    check g m e states = .agrees ∧ Bound g m plan.program.scope plan.program ∧
    plan.program.path states.reverse ∧ ∀ v ∈ states.reverse, plan.program.diagnostic v = .ok none := by
  obtain ⟨loaded, same, nonempty, rows⟩ := prepare_parts prepared
  have clean : legal plan.program states.reverse = true := by
    unfold candidate at ok
    exact (Bool.and_eq_true_iff.mp ok).1
  refine ⟨?_, (prepare_sound prepared).2.1, legal_sound clean⟩
  unfold Plan.tests at ok
  rw [same] at ok
  have len := (candidate_sound ok).2.1
  rw [tests, List.length_map] at len
  have clear := candidate_clear rows ok
  simp [check, loaded, nonempty, len, clean, clear, ok]

theorem readPlan_agrees {g m j plan states} (input : readPlan g m j = .ok plan)
    (ok : candidate plan.program plan.tests states = true) :
    Wire.decode j = .ok plan.envelope ∧ check g m plan.envelope states = .agrees ∧
    Bound g m plan.program.scope plan.program ∧ plan.program.path states.reverse ∧
    ∀ v ∈ states.reverse, plan.program.diagnostic v = .ok none := by
  obtain ⟨decoded, prepared⟩ := readPlan_sound input
  exact ⟨decoded, prepared_agrees prepared ok⟩

end F0.V11.TraceChanges
