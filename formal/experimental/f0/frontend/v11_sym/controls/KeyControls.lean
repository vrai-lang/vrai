import SymKeys

open F0.V11 F0.V11.Sym F0.V11.Sym.Keys

namespace KeyControls

def prog : Prog := ⟨[], [], []⟩
def cube : Cube := ⟨[.fin [.int 1, .int 2, .int 3], .int], []⟩
def env : List Sv := [.cell 0, .cell 1]
def off : V := .con 0 []
def on : V := .con 1 []
def slot (n : Int) (v : V) : V := pairOf (.int n) v
def table (v : V) : Core := .lit (.list [slot 1 off, slot 2 v, slot 3 off])
def get (m q : Core) : Core := .op .get [m, q]
def write (m k v : Core) : Core := .op .put [m, k, v]
def update := write (table off) (.var 0) (.lit on)
def pending {α} : Sx α → Bool
  | .need _ => true
  | _ => false
def fault {α} : Sx α → Bool
  | .fault => true
  | _ => false
def gives (v : V) : Sr → Bool
  | .ok (.val x) => x.same v
  | _ => false

def old := sev prog cube 8 env
def check := checked prog cube 8 env

-- The unchanged evaluator still asks to split both reads.
#guard pending (old (get (table off) (.var 0)))
#guard pending (old (get update (.var 0)))
#guard gives off (check (get (table off) (.var 0)))
#guard gives on (check (get update (.var 0)))
#guard gives off (check (get (write update (.var 0) (.lit off)) (.var 0)))

-- One read and one write, instantiated at different keys. Wrong slots,
-- stale payloads and unconditionally forwarding an unrelated write all fail.
def atKeys (p q : Int) : Nat → V
  | 0 => .int p
  | _ => .int q

def selects (e : Core) (p q : Int) (expected : Option V) : Bool :=
  match select prog cube env 8 e with
  | .ok r => match r.inst (atKeys p q), expected with
    | some a, some b => a.same b
    | none, none => true
    | _, _ => false
  | _ => false

def mixed := get (table on) (.var 0)
def other := get update (.var 1)
#guard pending (check mixed)
#guard selects mixed 1 1 (some off)
#guard selects mixed 2 1 (some on)
#guard pending (check other)
#guard selects other 1 1 (some on)
#guard selects other 1 2 (some off)
#guard !selects other 1 2 (some on)
#guard selects other 2 2 (some on)
#guard selects other 2 4 none

-- A gap in the key interval, no range proof, malformed entries, or
-- too little fuel must not yield a decided success.
def hole := get (.lit (.list [slot 1 off, slot 3 off])) (.var 0)
#guard pending (check hole)
#guard selects hole 2 1 none
#guard pending (check (get (table off) (.var 1)))
#guard fault (check (get (.lit (.list [])) (.var 0)))
#guard pending (check (get (write (.lit (.list [off])) (.var 0) (.lit on)) (.var 0)))
#guard pending (checked prog cube 2 env (get update (.var 0)))

-- A proved distinct query skips the new value, preserving a hit or a miss.
def outside := Core.lit (.int 4)
def extended := write (.lit (.list [slot 4 off])) (.var 0) (.lit on)
#guard gives off (check (get extended outside))
#guard fault (check (get update outside))

-- The outer write shadows the inner one, but its payload must still run.
def bad := get (.lit (.list [])) (.lit (.int 0))
def hidden := write (write update (.var 0) bad) (.var 0) (.lit on)
#guard pending (old (get hidden (.var 0)))
#guard fault (check (get hidden (.var 0)))

-- The consumer must refuse a false guard and one true at only some ids.
def action (m : Core) (expected : V) : Act :=
  .require (.op .eq [get m (.var 0), .lit expected]) (.ret (.con 0 [update]))
#guard (step prog cube 8 env (action (table off) off)).isSome
#guard (step prog cube 8 env (action (table off) on)).isNone
#guard (step prog cube 8 env (action (table on) off)).isNone

-- No finite domain is needed for a read at the exact write key.
#guard gives on (check (get (write (table off) (.var 1) (.lit on)) (.var 1)))

#print axioms F0.V11.Sym.Keys.evalMap_agrees
#print axioms F0.V11.Sym.Keys.select_agrees
#print axioms F0.V11.Sym.Keys.checked_agrees
#print axioms F0.V11.Sym.Keys.preserve
#print axioms F0.V11.Sym.Keys.step_ok

end KeyControls
