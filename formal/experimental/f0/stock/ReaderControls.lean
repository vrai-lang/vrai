import StockInput

namespace Stock.ReaderControls
open SourceSem Surface InductiveFrame
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- Mutate the quoted AST so invalid syntax cannot be rejected by the exporter
-- before the Lean boundary is exercised. Mark the expected diagnostic site.
private def mark : Span := ⟨42,43⟩
private def ident (s : String) : Ident := ⟨s,mark⟩
private def path (names : List String) : Expr := .mk (.path ⟨names.map ident,mark⟩) mark
private def ref (name : String) := path ["State",name]
private def seq (xs : List Expr) : Expr := .mk (.seq xs) mark

private def mutate (f : Item → List Item) : Graph :=
  { original with files := original.files.map fun u =>
    { u with ast := {items := u.ast.items.flatMap f} } }

private def replace (value : Expr) (keep := false) : Graph :=
  mutate fun
    | .model m => [.model {m with entries := m.entries.flatMap fun
      | e@(.set k _ _) => if m.name.text == "conserved" && k.text == "inductive"
          then (if keep then [e] else []) ++ [.set k value mark] else [e]
      | e => [e]}]
    | i => [i]

private def changeFn (f : FnItem → List FnItem) : Graph :=
  mutate fun
    | .impl i => [.impl {i with items := i.items.flatMap fun fn =>
        if fn.name.text == "conservation" then f fn else [fn]}]
    | i => [i]

private def rejects (g : Graph) (reason : Reason) : Bool :=
  match loadView g "conserved" with
  | .error e => decide (e.reason = reason)
  | _ => false

private def atMark (g : Graph) (reason : Reason) : Bool :=
  match loadView g "conserved" with
  | .error e => decide (e.reason = reason) && e.site == mark
  | _ => false

theorem syntax_controls :
    atMark (replace (seq []) true) .repeatedKey ∧
    atMark (replace (seq [])) .malformed ∧
    atMark (replace (ref "conservation")) .malformed ∧
    atMark (replace (.mk (.set [ref "conservation"]) mark)) .malformed ∧
    atMark (replace (seq [.mk (.call (ref "conservation") []) mark])) .malformed ∧
    atMark (replace (seq [path ["conservation"]])) .malformed ∧
    atMark (replace (seq [path ["Other","conservation"]])) .owner ∧
    atMark (replace (seq [ref "conservation",ref "missing"])) .method ∧
    atMark (replace (seq [ref "conservation",ref "conservation"])) .repeatedMethod ∧
    atMark (replace (seq [ref "reserve"])) .signature ∧
    atMark (replace (seq [ref "within_stock"])) .unsupported := by decide +kernel

theorem resolution_controls :
    rejects (mutate fun | i@(.struct _) => [i,i] | i => [i]) .owner ∧
    rejects (changeFn fun f => [f,f]) .method ∧
    rejects (changeFn fun f => [{f with selfParam := none}]) .signature ∧
    rejects (changeFn fun f => [{f with typeParams := [ident "T"]}]) .signature ∧
    rejects (changeFn fun f => [{f with params := [.mk (ident "x") f.ret mark]}]) .signature ∧
    rejects (changeFn fun f =>
      [{f with ret := .mk (.path ⟨[ident "Int"],mark⟩ []) mark}]) .signature := by decide +kernel

-- Exact graph equality, including the sibling model, all spans and graph identity.
private def withoutKey : Graph :=
  mutate fun
    | .model m => if m.name.text != "conserved" then [.model m] else
      [.model {m with entries := m.entries.filter fun
      | .set k _ _ => k.text != "inductive"
      | _ => true}]
    | i => [i]

theorem stock_projection :
    let a := ((input original).get isolated).metadata
    a.index = 6 ∧ a.refs.map (·.fn.name.text) = ["conservation","nonnegative"] ∧
      operational original "conserved" (some a) = withoutKey := by
  exact ⟨rfl,rfl,rfl⟩

theorem compatibility :
    ViewSafe Ledger.small "conserved" ∧
    loadView Ledger.million "conserved" = .ok (load Ledger.million "conserved") ∧
    loadView original "missing" = .ok (.gap (.name "missing")) := by
  exact ⟨(unchanged (g := Ledger.small) (m := "conserved") rfl).2.2.2.mpr Ledger.small_safe,
    rfl,rfl⟩

end Stock.ReaderControls
