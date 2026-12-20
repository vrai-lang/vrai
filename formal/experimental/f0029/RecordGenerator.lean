import ParametricGenerator
import RecordRules

/- Generate from the resolved tree, with no input identifiers in the emitted
syntax. All equations are checked against Source at a variable size. -/
namespace F0029.Induction.Parametric.Record
open Columns Machine TypedTLA

-- A nullary tag and a Bool payload both lower to .bool. Propose the
-- finite list only for an unambiguous, wholly nullary declaration.
-- Initialization and every return must still establish membership.
def enumTags (graph : _root_.Surface.Graph) : Shape → List String
  | .named name t@(.sum ..) => Id.run do
    let declarations := graph.files.flatMap fun f => f.ast.items.filterMap fun
      | .type ⟨id,[],.variant cs,_⟩ => if id.text == name then some cs else none
      | _ => none
    let [cs] := declarations | return []
    unless cs.all (fun c => match c.payload with | .none => true | _ => false) do return []
    let .ok ts := tags t | return []
    return if ts.length == cs.length then ts else []
  | _ => []

def layout (graph : _root_.Surface.Graph) : Shape → Build Cell
  | .pair a b => return .pair (← layout graph a) (← layout graph b)
  | .set _ => return .symbolicSet ""
  | s@(.named _ (.sum ..)) => return .tag "" (enumTags graph s)
  | .int => return .number ""
  | _ => throw "expected variant, integer or set column after the atom table"

partial def rowBounds : Cell → List String
  | .pair a b => rowBounds a ++ rowBounds b
  | .tag x (a :: rest) => [prop x "∈" (list (a :: rest))]
  | _ => []

def domainCode (graph : _root_.Surface.Graph) (value : Shape) (row : Cell) : String :=
  let tail := rowBounds row
  let table := match enumTags graph value with
    | [] => []
    | ts => ["(∀ i : Fin n, f i ∈ " ++ list ts ++ ")"]
  "def wellFormed {n : Nat} (" ++ (if table.isEmpty then "_" else "f") ++
    " : Fin n → Val) (" ++ (if tail.isEmpty then "_" else "x") ++
    " : Row) : Prop := " ++ andAll (table ++ tail)

def context (row : Cell) (env : Locals) (logical : Bool) : Env :=
  (env.map fun (x,i) => (x,Cell.value (if logical then "(key i" ++ i ++ ")" else "v" ++ i))) ++
    [("self",.pair (.value "(Val.map m)") row)]

-- A raw occurrence uses the interpreter key. In the proposition it is
-- the image of a Fin index, including inside a sum constructor.
partial def test (row : Cell) (env : Locals) : Machine.Term → Build Test
  | .conj a b => return connective (← test row env a) (← test row env b) true
  | .disj a b => return connective (← test row env a) (← test row env b) false
  | .negate e => do
    let a ← test row env e
    return ⟨app "notR" a.raw,"(¬ " ++ a.claim ++ ")",app "Reflect.neg" a.proof⟩
  | .all x .primary e => do
    let i := toString env.length
    let a ← test row ((x,i)::env) e
    let body := "(fun v" ++ i ++ " => " ++ a.raw ++ ")"
    return ⟨app "every" body "(sortVals (atoms n))",
      "(∀ i" ++ i ++ " : Fin n, " ++ a.claim ++ ")",
      "(Reflect.all (n := n) (g := " ++ body ++ ") (fun i" ++ i ++
        " => let v" ++ i ++ " := key i" ++ i ++ "; " ++ a.proof ++ "))"⟩
  | e@(.eq (.index ..) _) | e@(.member (.index ..) _) => Parametric.predicate env e
  | e@(.eq ..) | e@(.member ..) => do
    let .predicate r _ ← symbolic 0 (context row env false) e | throw "expected scalar test"
    let .predicate _ p ← symbolic 0 (context row env true) e | throw "expected scalar claim"
    return ⟨r,p,app "Record.decided" p⟩
  | _ => throw "unsupported record predicate"

structure Tree where
  raw : String
  proof : Code
  obligations : Code
  offer : String

def fieldsOf (row : Cell) (env : Locals) (logical : Bool) (tail : Machine.Term) : Build String := do
  let values ← symbolic 0 (context row env logical) tail
  unless values.fields.length == (types row).length do throw "expected complete record"
  return tuple values.fields

-- One local theorem per enabled return. The table proof is independent
-- of the other fields, even if a single action changes both at once.
def leaf (row : Cell) (env : Locals) (path : List Bool) (guardTest : Test)
    (table tail : Machine.Term) : Build Tree := do
  let (entries,post,stored) ← match table with
    | .left (.name "self") => pure ("m","f","t")
    | .update (.left (.name "self")) k v => do
      let i ← localKey env k
      let a ← literal (← valOf v)
      pure ("(updateMapEntries m v" ++ i ++ " " ++ a ++ ")",
            "(write f i" ++ i ++ " " ++ a ++ ")", "(t.store i" ++ i ++ " " ++ a ++ ")")
    | _ => throw "expected unchanged table or one key update"
  let raw := "(Record.state encode " ++ entries ++ " " ++ (← fieldsOf row env false tail) ++ ")"
  let next ← fieldsOf row env true tail
  let id := suffixId "keep" path
  let actor := if env.isEmpty then "" else " (i0 : Fin n)"
  let args := if env.isEmpty then "" else " i0"
  let result := post ++ " " ++ next
  let vc := "theorem " ++ id ++ " {n : Nat} (f : Fin n → Val) (x : Row)" ++ actor ++
    " (prior : wellFormed f x ∧ invariant f x) (ok : " ++ guardTest.claim ++ ") : wellFormed " ++
    result ++ " ∧ invariant " ++ result ++ " := by preserve_record"
  let give := "exact AllResults.give (Record.asserted (reads n h) " ++ stored ++
    " (" ++ id ++ " f x" ++ args ++ " prior ok))"
  return ⟨app "reqR" guardTest.raw ("([" ++ raw ++ "],false)"),
    ["refine Reflect.guard " ++ guardTest.proof ++ " ?_", "intro ok",give], [vc],
    app "Record.Offers.guard" guardTest.proof (app "Record.Offers.give" raw)⟩

partial def tree (row : Cell) (env : Locals) (path : List Bool) : Machine.Step → Build Tree
  | .letVal x a b | .call _ x _ a b => do
    tree row ((x,← localKey env a)::env) path b
  | .either l r => do
    let a ← tree row env (path ++ [false]) l
    let b ← tree row env (path ++ [true]) r
    return ⟨app "together" a.raw b.raw, ["apply AllResults.both"] ++ a.proof ++ b.proof,
      a.obligations ++ b.obligations,app "Record.Offers.either" a.offer b.offer⟩
  | .over z .primary b => do
    unless env.isEmpty do throw "nested record actor choice"
    let a ← tree row [(z,"0")] path b
    let body := "(fun v0 => " ++ a.raw ++ ")"
    return ⟨app "collect" body "(sortVals (atoms n))",
      ["apply actors", "intro i0"] ++ a.proof, a.obligations,
      "(Record.Offers.actor (n := n) (g := " ++ body ++ ") (fun i0 => let v0 := key i0; " ++ a.offer ++ "))"⟩
  | .require p (.give (.join table tail)) => do leaf row env path (← test row env p) table tail
  | _ => throw "expected a guarded record return"

def generate (c : Checked g name) (steps : Bool) : Build (Code × Nat) := do
  let .pair (.map .atom value) rest := c.source.plan.state | throw "expected leading atom table"
  let row := columns (← layout g rest)
  let .give (.join (.tabulate _ .primary init) tail) := c.source.entry
    | throw "expected uniform initial table"
  let a ← literal (← valOf init)
  let initial := tuple (← unpack row (← valOf tail))
  let checks ← c.source.checks.mapM (test row [])
  let b ← tree row [] [] c.source.plan.next
  let count := b.obligations.length
  if steps then
    let introRow := "    intro m f x t prior\n    rw [next_eq]\n    "
    return (b.obligations ++ [
      "theorem step (n : Nat) (h : 0 < n) : Preservation (instanceAtSize n h) (Record.rep n encode wellFormed) ∧ " ++
      "Safety (instanceAtSize n h) (Record.rep n encode wellFormed) := by\n" ++
      "  apply Record.advance (reads n h)\n  ·\n" ++ introRow ++ String.intercalate "\n    " b.proof ++
      "\n  ·\n" ++ introRow ++ "have offered := " ++ b.offer ++
      "\n    refine offered ?_\n    progress_record h"],count)
  let proof := checks.foldr (fun p q => app "Record.consChecks" p.proof q) "Record.nilChecks"
  return ([
    "abbrev Row := " ++ String.intercalate " × " (types row),
    "def encode (x : Row) : Val := " ++ row.raw,
    domainCode g value row,
    "def invariant {n : Nat} (f : Fin n → Val) (x : Row) : Prop := " ++ andAll (checks.map (·.claim)),
    "theorem reads (n : Nat) (h : 0 < n) : Record.Reads (instanceAtSize n h) encode (@invariant n) := by\n" ++
      "  intro m f x t\n  have eqn : (instanceAtSize n h).source.observations (Record.state encode m x) = " ++
      list (checks.map (·.raw)) ++ " := by unfold Source.observations; rw [instanceSize]; kernel_rfl\n" ++
      "  unfold observed\n  rw [eqn]\n  exact " ++ proof,
    "theorem base (n : Nat) (h : 0 < n) : Initialization (instanceAtSize n h) (Record.rep n encode wellFormed) := by\n" ++
      "  apply Record.start (reads n h) (x := " ++ initial ++ ") (a := " ++ a ++
      ") (by kernel_rfl) (by kernel_rfl) (by unfold Source.initial; rw [instanceSize]; kernel_rfl)\n" ++
      "  simp [wellFormed,invariant]",
    "theorem next_eq (n : Nat) (h : 0 < n) (m : Entries) (x : Row) : " ++
      "(instanceAtSize n h).source.successors (Record.state encode m x) = " ++ b.raw ++
      " := by\n  unfold Source.successors\n  rw [instanceSize]\n  kernel_rfl"
    ],count)

end F0029.Induction.Parametric.Record
