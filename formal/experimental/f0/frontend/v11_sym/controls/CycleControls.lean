import KeyCycles

open F0.V11 F0.V11.Sym.Cycles

namespace CycleControls

-- A three-label system on noncontiguous keys. Two distinct actions
-- lead to the collective guard. The reset also changes the order of
-- the labels that occur in the initial map.
def ids : List V := [.int 4, .int 9]
def table (x y : Int) : V :=
  .con 2 [.list [pairOf (.int 4) (.int x), pairOf (.int 9) (.int y)]]
def first : Move := ⟨0, ids, 2, .int 10, .int 11⟩
def second : Move := ⟨1, ids, 2, .int 11, .int 12⟩
def finish : Sync := ⟨2, ids, .int 12, .lit (table 11 10)⟩

def protocol (x y z : Act) : Program :=
  { scope := .full, next := 3, invariants := [], starts := [table 10 11]
    state := .data 0, bounded := true, deadlock := true
    prog := ⟨[], [x, y, z, .arms [first.action, second.action, finish.action]],
      [[[], [], [.map (.range 4 9) (.range 10 12)]]]⟩ }

def readAt (st i : Nat) (n : Int) : Core :=
  .op .eq [.op .get [.op (.proj 0) [.var st], .var i], .lit (.int n)]

def propertyBody (after : Int) : Core :=
  .all (.lit (.list ids)) (.all (.lit (.list ids))
    (.ite (readAt 3 1 10) (.ite (readAt 3 0 12) (readAt 2 0 after) (.lit (.bool true)))
      (.lit (.bool true))))

def context (b : Program) (body : Core) : StepContext :=
  ⟨⟨b, []⟩, { b with prog := { b.prog with funcs := [body] } }, none, [⟨0, "test", 0⟩]⟩

def base := protocol first.body second.body finish.body
def accepts (p : Program) := verify (context p (propertyBody 12))
#guard accepts base
-- A reachable changing step keeps the ready process at 12, never 11.
def broken := context base (propertyBody 11)
#guard mem (table 10 12) (base.edges (table 10 11))
#guard mem (table 11 12) (base.edges (table 10 12))
#guard match broken.judge ⟨table 10 12, table 11 12⟩ with
  | .ok (some (.stepPropertyFalse 0)) => true
  | _ => false
#guard !verify broken
-- Only a collective step can violate this property. Every local
-- transition out of the ready label is a stutter.
def onReset : Core :=
  .all (.lit (.list ids)) (.all (.lit (.list ids))
    (.ite (readAt 3 0 12) (readAt 2 0 12) (.lit (.bool true))))
#guard !verify (context base onReset)
#guard mem (table 11 10) (base.edges (table 12 12))
#guard match (context base onReset).judge ⟨table 12 12, table 11 10⟩ with
  | .ok (some (.stepPropertyFalse 0)) => true
  | _ => false
#guard !verify (context base (.lit (.bool false)))
#guard !accepts { base with invariants := [0] }
#guard !accepts { base with starts := [] }
#guard !accepts { base with starts := [.con 2 [.list [pairOf (.int 4) (.int 10)]]] }
#guard !accepts { base with starts := [table 10 13] }

def wrongKey : Act :=
  .require (test first.src) (.ret (.con 2
    [.op .put [.op (.proj 0) [.var 1], .lit (.int 4), .lit first.dst]]))
#guard !accepts (protocol wrongKey second.body finish.body)
-- A move into 11 with no guard for 11 can lead to deadlock.
#guard !accepts (protocol first.body { second with src := .int 10 }.body finish.body)
#guard !accepts (protocol first.body { second with dst := .int 13 }.body finish.body)
#guard !accepts (protocol first.body second.body { finish with ids := [.int 4] }.body)
#guard !accepts (protocol first.body second.body { finish with result := .lit (table 10 13) }.body)
#guard !accepts (protocol first.body second.body { finish with result := .var 1 }.body)

#print axioms F0.V11.Sym.Cycles.verify_safe
#print axioms F0.V11.Sym.Cycles.automatic_safe

end CycleControls
