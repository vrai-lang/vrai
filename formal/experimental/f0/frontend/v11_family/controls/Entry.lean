import V11Cert
import FamilyBreak

set_option maxRecDepth 65536
open Surface F0.V11 F0.V11.Family FamilyStatementV11

def cache : Graph := inputGraph% "cache.json"
example : (domains cache "two_procs" "Adr").map List.length = [1] := rfl

-- An imported constructor's local spelling is fresh at the entry. A single
-- allowed list that makes the linker reject the graph rules out every claim.
private def collision : List Ident := [⟨"Rd", default⟩]
private theorem blocked :
    readC (withAtoms cache "two_procs" "Adr" collision) "two_procs" =
      .error (.admission "modules: ambiguous name Rd") := kernel_rfl%

theorem cacheCollision (scope ks pending dl) :
    ¬ FamilyClaim cache "two_procs" "Adr" scope ks pending dl := by
  have free : fresh cache "Adr" collision = true := kernel_rfl%
  intro h
  obtain ⟨_, _, _, c, ⟨load, _⟩, _⟩ := h.every 1 (by decide) collision rfl free
  cases blocked.symm.trans load

def source : Graph := inputGraph% "entry.json"
example : varies source "sample" "Adr" = true := rfl
example : varies source "imported" "Adr" = false := rfl
example : varies source "inherited" "Adr" = false := rfl
example : varies { source with entry := "missing" } "sample" "Adr" = false := rfl

def importsOf (g : Graph) := g.files.filter (·.path != g.entry)
example : importsOf (withAtoms source "sample" "Adr" [⟨"new", default⟩]) = importsOf source := rfl

-- Even a second file with no model must disqualify an otherwise unique match.
def doubled : Graph := { source with files := source.files ++
  (source.files.filter (·.path == source.entry)).map fun f => { f with ast := ⟨[]⟩ } }
example : varies doubled "sample" "Adr" = false := rfl

def repeated : Graph := { source with files := source.files.map fun f =>
  { f with ast := ⟨f.ast.items.map fun
    | .model x => .model { x with entries := x.entries ++ x.entries }
    | i => i⟩ } }
example : varies repeated "sample" "Adr" = false := rfl

-- Inspect the imported type through the same alias resolution as the elaborator.
open Lean in
run_meta do
  let g ← graphAt "cache.json"
  let pair : List Surface.Ident := [⟨"leftAddr", default⟩, ⟨"rightAddr", default⟩]
  for m in ["two_procs", "live"] do
    let resized := withAtoms g m "Adr" pair
    unless (domains resized m "Adr").map (·.map (·.text)) == [pair.map (·.text)] do
      throwError "wrong entry list"
    let [other] := importsOf g | throwError "expected one import"
    let imported := { resized with entry := other.path }
    unless (domains imported m "Adr").map List.length == [3] do throwError "changed imported list"
    let .ok (_, _, items, es) := F0.V11.canonical resized m | throwError "cache link"
    let .ok ds := declsOf items es | throwError "cache declarations"
    let env := initialEnv items [] ds
    let some i := qualifier env (other.path ++ "#Adr") | throwError "missing imported Adr"
    let .ok (.atoms names) := decl env i | throwError "expected atoms"
    unless names == pair.map (·.text) do throwError "wrong effective Adr"

-- The imported spec counts addresses during initialization. Its own sample has
-- three, the entry overrides a base of three with one, and only two violates.
open Lean in
run_meta do
  let g ← graphAt "entry.json"
  for n in [1, 2, 3] do
    let xs := (List.range n).map fun i => (⟨s!"addr{i}", default⟩ : Surface.Ident)
    unless fresh g "Adr" xs do throwError "reserved test name"
    let c ← match readC (withAtoms g "sample" "Adr" xs) "sample" with
      | .ok c => pure c
      | .error e => throwError Search.describe e
    match Search.explore c 10 with
    | .closed [_] => if n == 2 then throwError "missed size two"
    | .failed tr (.predicateFalse 0) _ =>
      unless n == 2 && brokenC c tr (.predicateFalse 0) do throwError "wrong violation"
    | _ => throwError "unexpected outcome at {n}"
