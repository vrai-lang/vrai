import B1InventoryControls
import B1Cross

namespace B1.Controls

-- Exact byte positions bind each reference to its declaration. Test data
-- only, never consumed by the resolver.
def links (r : Reading) (s : Lex.Space) :=
  (r.uses.filter (·.space == s)).map fun u => (u.token.lo, u.target.declared.lo)

def selected (id m : String) : IO Reading := do
  let g ← graph id
  let call := strict m
  let some r := scope g call | throw (IO.userError s!"B1 scope refused {id}")
  unless accepts g call r.layout do throw (IO.userError s!"{id} did not cross")
  return r

#eval do
  let die ← selected "die_hard" "die_hard"
  unless links die .helper == [(703,318),(859,318)] &&
      (links die .lexical).drop 4 == [(758,697),(784,697),(931,851),(952,851)] do
    throw (IO.userError "pour arguments or shorthand")
  for id in ["dup00","dup01","dup10","dup11","arms40","conflict","nested","call_guard",
             "call_pred","capture","minimum","edge","neg","lexical"] do
    discard (selected id "probe")
  let sorted ← selected "ordered" "probe"
  unless links sorted .helper == [(113,32),(215,92),(243,32),(250,92)] do
    throw (IO.userError "nested calls or independent helper scope")
  for (id,targets) in [("shadow",[(131,116),(153,127)]),
      ("formal",[(59,34),(63,34),(66,55)]),
      ("branch_local",[(159,152),(170,116),(182,127),(188,116)])] do
    let r ← selected id "probe"
    unless links r .lexical == targets do throw (IO.userError s!"{id} binder changed")
  for id in ["chain","cross_sort"] do
    let g ← graph id
    let c := strict "probe"
    let some h := header g c | throw (IO.userError "wrong rejection stage")
    unless (h.layout c).isSome && (Lex.resolveAll h).isNone && (scope g c).isNone do
      throw (IO.userError s!"expected lexical rejection of {id}")
  IO.println "scalar scope: both shifts, declared links, helper order and shadowing checked"

elab "blockGraph% " id:str : term => do
  F0029.quoteGraph (← IO.FS.readFile (id.getString ++ "/graph.json"))

def passes (g : Surface.Graph) (m : String) : Bool :=
  let c := strict m
  match scope g c with
  | some r => accepts g c r.layout
  | _ => false

set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option pp.maxSteps 120
example : passes (blockGraph% "dup00") "probe" = true := by decide +kernel
example : passes (blockGraph% "dup11") "probe" = true := by decide +kernel
example : passes (blockGraph% "die_hard") "die_hard" = true := by decide +kernel
end B1.Controls
