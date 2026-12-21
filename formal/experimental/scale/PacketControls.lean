import Schedule

/- Keep the loaded IR and source row fixed. Give the *same* row checker
   a missing address, no targets, an invalid index, or a different value at
   the original address. The positive checks ensure each mutation matters. -/
namespace F0029.Indexed.Sample
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

run_cmd do mark "begin"
def d : Proposal := indexedIR% 64
run_cmd do mark "ready"

private def hints := (d.hints.headD []).take 1

private def probe (t : Table) (hs : List (List Addr)) : Bool :=
  match SpockIR.Ctx.load d.program, d.rows with
  | .ok c, x :: _ => checked c t [x] hs
  | _, _ => false

theorem retained : probe d.table hints = true := by decide +kernel
theorem missingEdge : probe d.table [[]] = false := by decide +kernel
theorem missingTarget : probe [] hints = false := by decide +kernel
theorem badIndex : probe d.table [[(d.table.length, 0)]] = false := by decide +kernel
theorem changedValue :
    probe (d.table.map fun block => block.map fun _ => .bool false) hints = false := by
  decide +kernel

#print axioms retained
#print axioms missingEdge
#print axioms missingTarget
#print axioms badIndex
#print axioms changedValue
end F0029.Indexed.Sample
