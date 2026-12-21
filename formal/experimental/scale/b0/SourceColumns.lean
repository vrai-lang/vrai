import ScaleAgreement
import SourceIndex

/- Keep the independent source obligation. Specialize the frozen language
   agreement theorem once, rather than reducing the source interpreter on
   every row. The column projection, input round trip, exact output record
   and every predicate are checked by the kernel. -/
namespace F0029.SourceColumns
open B0 SourceIndex
open SourceSem (Ctx Val)
set_option Elab.async false

structure Columns where
  width : Nat
  owner : String
  names : List String
  writes : List (B0.Term width)
  tests : List (B0.Term width)

def layout (q : Reading) : Columns :=
  ⟨q.program.fields.length, q.source.record.name.text, q.program.fields.map Surface.Ident.text,
   List.ofFn q.program.next, q.program.requests.map fun r => (q.program.predicates.get r.target).body⟩

-- No well-formedness premise on x. Only an exact re-encoding can pass.
def unpack (n : Nat) (x : Val) : B0.State n :=
  let vs : List Val := match x with
    | .record _ _ values => values.toList
    | _ => []
  fun (i : Fin n) => match vs[i.val]? with
    | some (Val.bool b) => b
    | _ => false

def encode (p : Columns) (bs : List Bool) : Val :=
  .record p.owner p.names (.ofList (bs.map Val.bool))

def row (p : Columns) (t : Table) (x : Val) (js : List Addr) : Bool :=
  let σ := unpack p.width x
  decide (x = encode p (List.ofFn σ)) &&
    targets t [encode p (p.writes.map (eval σ))] js && (p.tests.map (eval σ)).all id

def rows (p : Columns) (t : Table) : List Val → List (List Addr) → Bool
  | [], [] => true
  | x :: xs, js :: rest => row p t x js && rows p t xs rest
  | _, _ => false

def block (p : Columns) (proposal : Plan) (k : Nat) : Bool :=
  match proposal.table[k]?, proposal.hints[k]? with
  | some xs, some hs => rows p proposal.table xs hs
  | _, _ => false

variable {q : Reading} {c : Ctx} {t : Table}

private def Evaluation (q : Reading) (c : Ctx) : Prop :=
  ∀ σ, SourceSem.step c (sourceEncode q σ) = .done [sourceEncode q (advance q.program σ)] false ∧
    SourceSem.preds c (sourceEncode q σ) =
      (observations q.program σ).map fun b => SourceSem.predOf (.ok (.bool b))

private theorem one (agree : Evaluation q c) {x : Val} {js : List Addr}
    (h : row (layout q) t x js = true) :
    targets t (SourceSem.successors c x) js = true ∧ SourceSem.diagnose c x = .ok none := by
  let σ := unpack q.program.fields.length x
  have out : encode (layout q) ((layout q).writes.map (eval σ)) =
      sourceEncode q (advance q.program σ) := by
    change encode (layout q) ((List.ofFn q.program.next).map (eval σ)) = _
    rw [List.map_ofFn]
    rfl
  have obs : (layout q).tests.map (eval σ) = observations q.program σ := by
    simp only [layout, List.map_map, Function.comp_def, observations]
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨eq, move⟩, checks⟩ := h
  change x = sourceEncode q σ at eq
  change targets t [encode (layout q) ((layout q).writes.map (eval σ))] js = true at move
  change ((layout q).tests.map (eval σ)).all id = true at checks
  rw [out] at move
  rw [obs] at checks
  obtain ⟨step, pred⟩ := agree σ
  rw [eq]
  constructor
  · rw [SourceSem.successors, step]
    exact move
  · exact (diagnose_iff (xs := observations q.program σ) step pred).mpr (List.all_eq_true.mp checks)

private theorem allRows (agree : Evaluation q c) {xs : List Val} {hs : List (List Addr)}
    (h : rows (layout q) t xs hs = true) : checked c t xs hs = true := by
  induction xs generalizing hs with
  | nil => cases hs <;> first | rfl | contradiction
  | cons x xs ih =>
    cases hs with
    | nil => cases h
    | cons js rest =>
      simp only [rows, Bool.and_eq_true] at h
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨one agree h.1, ih h.2⟩

theorem piece {g m} {p : Columns} {proposal : Plan} {k : Nat}
    (spec : SpecB0 g m q) (bound : Within installed q) (exactColumns : p = layout q)
    (h : block p proposal k = true) : SourceIndex.piece g m proposal k = true := by
  subst p
  obtain ⟨ctx, load, _, _, _, _, agree⟩ := source_agrees spec (installed_language bound)
  unfold SourceIndex.piece
  rw [load]
  unfold block at h
  cases a : proposal.table[k]? with
  | none => rw [a] at h; cases h
  | some xs =>
    cases b : proposal.hints[k]? with
    | none => rw [a, b] at h; cases h
    | some hs =>
      rw [a, b] at h
      exact allRows (q := q) (c := ctx) (t := proposal.table) (xs := xs) (hs := hs) agree h

private def test : Columns := ⟨1, "S", ["b"], [.neg (.read 0)], [.lit true]⟩
private def x := encode test [false]
private def t1 := [[x, encode test [true]]]
example : row test t1 x [(0,1)] = true := by decide +kernel
example : row test t1 (.record "S" ["b"] (.cons (.int 0) .nil)) [(0,1)] = false := by decide +kernel
example : row test t1 (.record "Other" ["b"] (.cons (.bool false) .nil)) [(0,1)] = false := by decide +kernel
example : row test t1 x [(0,0)] = false := by decide +kernel
example : row ⟨1, "S", ["b"], [.read 0], [.lit true]⟩ t1 x [(0,1)] = false := by decide +kernel
example : row {test with tests := [.lit false]} t1 x [(0,1)] = false := by decide +kernel
example : rows test t1 [x] [] = false := by decide +kernel
example : rows test t1 [] [[(0,1)]] = false := by decide +kernel

#print axioms piece
end F0029.SourceColumns
