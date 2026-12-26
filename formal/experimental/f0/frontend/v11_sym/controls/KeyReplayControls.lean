import KeyReplay

open F0.V11 F0.V11.Sym F0.V11.Sym.Keys

namespace KeyReplayControls

-- A three-key domain, a nonzero lower bound and a map in the second
-- field exercise the replay independently of the source integration case.
def ids : List V := [.int 4, .int 5, .int 6]
def flag : Core := .op (.proj 0) [.var 1]
def table : Core := .op (.proj 1) [.var 1]
def testRule (key value : Core) : Rule :=
  ⟨ids, 1, .bool true, 0, [flag, .op .put [table, key, value]]⟩

def initialTable : V := .list (ids.map fun i => pairOf i (.bool true))
def program (a : Rule) : Program :=
  { scope := .full, prog := ⟨[], [a.action], []⟩, next := 0, invariants := [],
    state := .never, bounded := false, deadlock := false,
    starts := [.con 0 [.bool false, initialTable]] }

def normal := program (testRule (.var 0) (.lit (.bool false)))
#guard verify normal ⟨3⟩
#guard !verify normal ⟨2⟩
#guard !verify normal ⟨4⟩
-- All writes to 4 would leave 5 and 6 enabled indefinitely.
#guard !verify (program (testRule (.lit (.int 4)) (.lit (.bool false)))) ⟨3⟩
#guard !verify (program (testRule (.var 0) (.lit (.bool true)))) ⟨3⟩
#guard !verify (program (testRule (.var 0) (.op .get [table, .lit (.int 9)]))) ⟨3⟩
#guard !verify { normal with starts := [] } ⟨3⟩
#guard !verify { normal with deadlock := true } ⟨3⟩
#guard !verify { normal with invariants := [0] } ⟨3⟩
#guard !verify { normal with starts := [.con 0 [.bool false, .list []]] } ⟨3⟩

-- The first write is valid. The second leaves the payload range, or
-- overflows the checked counter before the returned record exists.
def counting (start upper : Int) : Program :=
  let next := Core.op (.arith .add true 64) [flag, .lit (.int 1)]
  let a : Rule := ⟨ids, 1, .int 0, 0, [next, .op .put [table, .var 0, flag]]⟩
  let init := V.list (ids.map fun i => pairOf i (.int 0))
  { normal with
    prog := ⟨[], [a.action], [[[.never, .map (.range 4 6) (.range 0 upper)]]]⟩
    state := .data 0
    bounded := true
    starts := [.con 0 [.int start, init]] }

#guard verify (counting 1 3) ⟨3⟩
#guard !verify (counting 1 1) ⟨3⟩
#guard !verify (counting 1 2) ⟨3⟩
#guard verify (counting 9223372036854775804 9223372036854775807) ⟨3⟩
#guard !verify (counting 9223372036854775806 9223372036854775807) ⟨3⟩

#print axioms F0.V11.Sym.Keys.replay_ok
#print axioms F0.V11.Sym.Keys.verify_safe
#print axioms F0.V11.Sym.Keys.source_safe

def check (dump file model : String) : IO Unit := do
  let json ← IO.Process.run { cmd := dump, args := #[s!"spock/specs/{file}.spock"] }
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  let .ok p := read g model | throw (.userError "source refused")
  let some cert := propose p | throw (.userError "unsupported action")
  unless checkSource g model cert do throw (.userError "replay refused")
  if checkSource g model ⟨cert.rounds - 1⟩ then throw (.userError "accepted a truncated certificate")
  IO.println s!"{file}::{model} full source replay with {cert.rounds} symbolic steps, truncated proof refused"

end KeyReplayControls

def main (args : List String) : IO Unit := do
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  KeyReplayControls.check dump "increment_abstract" "two_threads"
