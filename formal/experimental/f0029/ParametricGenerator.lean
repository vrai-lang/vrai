import InductionClaims
import ParametricLogic
import Std.Data.String.ToNat

/- Propose equations, logical obligations and proof terms from the
resolved expressions. The kernel checks the equations against actual
source evaluation at symbolic size. No names from the input are spliced. -/
namespace F0029.Induction.Parametric
open Columns Machine TypedTLA

def declarationsIn (g : _root_.Surface.Graph) : List String :=
  let functionNames := fun (f : _root_.Surface.FnItem) =>
    f.name.text :: f.params.map fun | .mk x _ _ => x.text
  g.files.flatMap fun f => f.ast.items.flatMap fun
    | .type t => t.name.text :: (match t.def_ with
      | .variant cs => cs.map (·.name.text)
      | _ => [])
    | .struct t => t.name.text :: t.fields.map (·.name.text)
    | .fn f => functionNames f
    | .impl d => d.items.flatMap functionNames
    | .model m => [m.name.text]
    | _ => []

/-- Exactly the positive canonical suffixes over this particular stem.
Parsing alone also accepts leading zeroes and separators. -/
def generatedLabel (stem x : String) : Bool :=
  let k := Nat.ofDigitChars 10 (x.toList.drop stem.length) 0
  k != 0 && x == stem ++ k.repr

theorem generatedLabel_succ (stem : String) (i : Nat) :
    generatedLabel stem (stem ++ (i+1).repr) = true := by
  have suffix : (stem ++ (i+1).repr).toList.drop stem.length = (i+1).repr.toList := by
    rw [String.toList_append, ← String.length_toList (s := stem), List.drop_left]
  unfold generatedLabel
  rw [suffix, Nat.toList_repr, Nat.ofDigitChars_ten_toDigits]
  simp

def freshLabels (g : _root_.Surface.Graph) (stem : String) : Bool :=
  (declarationsIn g).all fun x => !generatedLabel stem x

theorem freshLabel {g : _root_.Surface.Graph} {stem : String}
    (ok : freshLabels g stem = true) (i : Nat) :
    stem ++ (i+1).repr ∉ declarationsIn g := by
  intro h
  have excluded := List.all_eq_true.mp ok _ h
  simp only [generatedLabel_succ, Bool.not_true, Bool.false_eq_true] at excluded

structure Test where
  raw : String
  claim : String
  proof : String

abbrev Locals := List (String × String)

def localKey (env : Locals) : Machine.Term → Build String
  | .piece (.inline (.mk (.path ⟨[x],_⟩) _)) =>
    match env.lookup x.text with
    | some k => .ok k
    | none => .error "unknown index"
  | _ => .error "expected index binder"

def valOf (e : Machine.Term) : Build Val := do
  let .ok v := fixed 0 [] e | throw "expected closed value"
  return v

def testRead (env : Locals) (a b : Machine.Term) (member : Bool) : Build Test := do
  let .index _ k := a | throw "expected table read"
  let i ← localKey env k
  let (value,op,cond,lemmaName) ← if member then do
    let .set vs ← valOf b | throw "expected fixed set"
    let xs := list (← vs.mapM literal)
    pure (xs,"memR", "∈", "mem")
  else do pure (← literal (← valOf b),"eqR","=","eq")
  let rhs := if member then app "Val.set" value else value
  let get := "(ofOpt (mapLookup m v" ++ i ++ "))"
  return ⟨app op get (app "EvalRes.ok" rhs),prop ("f i" ++ i) cond value,
    "(Reflect." ++ lemmaName ++ " t i" ++ i ++ " " ++ value ++ ")"⟩

def connective (a b : Test) (conj : Bool) : Test :=
  ⟨app (if conj then "andR" else "orR") a.raw b.raw,
   prop a.claim (if conj then "∧" else "∨") b.claim,
   app (if conj then "Reflect.both" else "Reflect.either") a.proof b.proof⟩

partial def predicate (env : Locals) : Machine.Term → Build Test
  | .eq a b => testRead env a b false
  | .member a b => testRead env a b true
  | .conj a b => do pure (connective (← predicate env a) (← predicate env b) true)
  | .disj a b => do pure (connective (← predicate env a) (← predicate env b) false)
  | .negate e => do
    let a ← predicate env e
    return ⟨app "notR" a.raw,"(¬ " ++ a.claim ++ ")",app "Reflect.neg" a.proof⟩
  | .all x .primary e => do
    let i := toString env.length
    let a ← predicate ((x,i)::env) e
    let body := "(fun v" ++ i ++ " => " ++ a.raw ++ ")"
    return ⟨app "every" body "(sortVals (atoms n))",
      "(∀ i" ++ i ++ " : Fin n, " ++ a.claim ++ ")",
      "(Reflect.all (n := n) (g := " ++ body ++ ") (fun i" ++ i ++
        " => let v" ++ i ++ " := key i" ++ i ++ "; " ++ a.proof ++ "))"⟩
  | _ => throw "unsupported quantified predicate"

structure Branches where
  raw : String
  proof : Code
  obligations : Code

-- Reflect each guard at its evaluation point. A write may depend on
-- several successful tests along an else-if path.
partial def branches (env : Locals) (path : List Bool) (guards : List (String × String)) :
    Machine.Step → Build Branches
  | .letVal x a b | .call _ x _ a b => do
    branches ((x,← localKey env a)::env) path guards b
  | .either l r => do
    let a ← branches env (path ++ [false]) guards l
    let b ← branches env (path ++ [true]) guards r
    return ⟨app "together" a.raw b.raw, ["apply AllResults.both"] ++ a.proof ++ b.proof,
      a.obligations ++ b.obligations⟩
  | .require e next => do
    let g ← predicate env e
    let h := "enabled" ++ toString guards.length
    let b ← branches env path ((g.claim,h)::guards) next
    return ⟨app "reqR" g.raw b.raw,
      ["refine Reflect.guard " ++ g.proof ++ " ?_", "intro " ++ h] ++ b.proof,b.obligations⟩
  | .give (.name "self") =>
    return ⟨"([Val.map m],false)",["exact AllResults.give (asserted (reads n h) t prior)"],[]⟩
  | .give (.update (.name "self") k v) => do
    let head :: rest := guards | throw "expected guarded single-key write"
    let (condition,hyp) := rest.foldl (fun (p,x) (q,y) =>
      (prop p "∧" q, app "And.intro" x y)) head
    let i ← localKey env k
    let a ← literal (← valOf v)
    let name := suffixId "keep" path
    let vc := "theorem " ++ name ++ " {n : Nat} (f : Fin n → Val) (i0 : Fin n) " ++
      "(prior : invariant f) (enabled : " ++ condition ++ ") : invariant (write f i" ++ i ++
      " " ++ a ++ ") := by preserve_pair prior enabled i0"
    let post := "([Val.map (updateMapEntries m v" ++ i ++ " " ++ a ++ ")],false)"
    return ⟨post,["exact AllResults.give (asserted (reads n h) (t.store i" ++ i ++ " " ++ a ++
         ") (" ++ name ++ " f i0 prior " ++ hyp ++ "))"], [vc]⟩
  | _ => throw "expected guarded single-key write"

def generate (c : Checked g name) (steps : Bool) : Build (Code × Nat) := do
  let [.all x .primary (.all y .primary body)] := c.source.checks | throw "expected one binary universal"
  let p ← predicate [] (.all x .primary (.all y .primary body))
  let .give (.tabulate _ .primary e) := c.source.entry | throw "expected uniform initialization"
  let a ← literal (← valOf e)
  let .over z .primary action := c.source.plan.next | throw "expected one actor binding"
  let b ← branches [(z,"0")] [] [] action
  let count := b.obligations.length
  if steps then
    return (b.obligations ++ [
      "theorem step (n : Nat) (h : 0 < n) : Preservation (instanceAtSize n h) (represented n) ∧ " ++
      "Safety (instanceAtSize n h) (represented n) := by\n" ++
      "  apply advance (reads n h) (exactAt n h).terminal\n  intro m f t prior\n" ++
      "  rw [next_eq]\n  apply actors\n  intro i0\n  " ++ String.intercalate "\n  " b.proof],count)
  return ([
    "def invariant {n : Nat} (f : Fin n → Val) : Prop := " ++ p.claim,
    "theorem reads (n : Nat) (h : 0 < n) : Reads (instanceAtSize n h) (@invariant n) := by\n" ++
      "  intro m f t\n  refine Reflect.reads (r := " ++ p.raw ++ ") (by unfold Source.observations; rw [instanceSize]; kernel_rfl) ?_\n" ++
      "  exact " ++ p.proof,
    "theorem base (n : Nat) (h : 0 < n) : Initialization (instanceAtSize n h) (represented n) := by\n" ++
      "  apply start (reads n h) (a := " ++ a ++ ") (by kernel_rfl) (by kernel_rfl) (by unfold Source.initial; rw [instanceSize]; kernel_rfl)\n" ++
      "  simp [invariant]",
    "theorem next_eq (n : Nat) (h : 0 < n) (m : Entries) : " ++
      "(instanceAtSize n h).source.successors (.map m) = collect (fun v0 => " ++ b.raw ++
      ") (sortVals (atoms n)) := by\n  unfold Source.successors\n  rw [instanceSize]\n  kernel_rfl"
    ],count)

end F0029.Induction.Parametric
