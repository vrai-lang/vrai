import V11HandleQuote
import V11Refuse
import CanonicalQuote

/-!
# The four models with local handlers

`init_order::m`, `two_counters::m`, `keyed_log::mem` and `keyed_log::tail` of `spock/examples/effects`: each is
safe, and the claim leaves nothing out. Then what their operations do, and the models of `token_ring`, which
have no verdict. `controls/handle/run.py` compiles this beside freshly exported graphs.
-/

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace F0.V11.HandleTargets
open Surface (Graph)
open F0.V11.Handle

/-! ## init_order::m -/

def initOrder.graph : Graph := inputGraph% "init_order.json"
def initOrder.normal : Normal := normal% "init_order.json" "m"
def initOrder.program : Program := handled% "init_order.json" "m"

theorem initOrderNormal : normalize initOrder.graph "m" = .ok initOrder.normal := kernel_rfl%
theorem initOrderBound : BoundH initOrder.graph "m" .full initOrder.normal ⟨initOrder.program, []⟩ :=
  ⟨initOrderNormal, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-! ## two_counters::m -/

def twoCounters.graph : Graph := inputGraph% "two_counters.json"
def twoCounters.normal : Normal := normal% "two_counters.json" "m"
def twoCounters.program : Program := handled% "two_counters.json" "m"

theorem twoCountersNormal : normalize twoCounters.graph "m" = .ok twoCounters.normal := kernel_rfl%
theorem twoCountersBound : BoundH twoCounters.graph "m" .full twoCounters.normal ⟨twoCounters.program, []⟩ :=
  ⟨twoCountersNormal, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-! ### Both, by one state set -/

/- The kernel keeps what it evaluated until a theorem is done, so each quarter is one. -/
def counters.t00 : Tree := subtree% "init_order_m.cert.json" "00"
def counters.t01 : Tree := subtree% "init_order_m.cert.json" "01"
def counters.t10 : Tree := subtree% "init_order_m.cert.json" "10"
def counters.t11 : Tree := subtree% "init_order_m.cert.json" "11"
def counters.v0 : V := treeroot% "init_order_m.cert.json" "0"
def counters.v1 : V := treeroot% "init_order_m.cert.json" "1"
def counters.v : V := treeroot% "init_order_m.cert.json" ""
def counters : Tree :=
  .node (.node counters.t00 counters.v0 counters.t01) counters.v (.node counters.t10 counters.v1 counters.t11)

abbrev CountersAlike (t : Tree) : Prop := Alike initOrder.program twoCounters.program counters t

theorem counters00 : CountersAlike counters.t00 := (kernel_rfl% : counters.t00.every (twin _ _ _) = true)
theorem counters01 : CountersAlike counters.t01 := (kernel_rfl% : counters.t01.every (twin _ _ _) = true)
theorem counters10 : CountersAlike counters.t10 := (kernel_rfl% : counters.t10.every (twin _ _ _) = true)
theorem counters11 : CountersAlike counters.t11 := (kernel_rfl% : counters.t11.every (twin _ _ _) = true)

theorem countersTwins : initOrder.program.Safe ∧ twoCounters.program.Safe ∧
    Twins initOrder.program twoCounters.program :=
  twins (all := counters) kernel_rfl% kernel_rfl%
    (.node (.node counters00 kernel_rfl% counters01) kernel_rfl% (.node counters10 kernel_rfl% counters11))

theorem initOrderSafe : SafeH initOrder.graph "m" .full := ⟨_, _, initOrderBound, countersTwins.1⟩
theorem twoCountersSafe : SafeH twoCounters.graph "m" .full := ⟨_, _, twoCountersBound, countersTwins.2.1⟩

/-- The order of the constructors, of the literal and of the declaration makes no difference: the same starts,
the same reached states, and the same successors in the same order. -/
theorem initOrderTwins : Twins initOrder.program twoCounters.program := countersTwins.2.2

/-! ### Fields and keys -/

/-- A state from `left`, `right` and the two cells. -/
def cells (left right zero one : Int) : V :=
  .con 0 [.con 0 [.int left], .con 0 [.int right],
    .list [.con 0 [.int 0, .con 0 [.int zero]], .con 0 [.int 1, .con 0 [.int one]]]]

def counter (n : Int) : V := .con 0 [.int n]
def pair (a b : V) : V := .con 0 [a, b]

def initOrder.act (owner name : String) (args : List V) : Option (List V) :=
  gives initOrder.program (place initOrder.normal.graph owner name) args

theorem countersStart : initOrder.program.starts = [cells 0 0 0 0] := kernel_rfl%

/-- `left.add(1)` gives 1. -/
theorem addOnce : initOrder.act "Cell" "add" [counter 0, .int 1] = some [pair (counter 1) (.int 1)] := kernel_rfl%

/-- The second `add(1)` runs on what the first gave, and gives 2. -/
theorem addTwice : initOrder.act "Cell" "add" [counter 1, .int 1] = some [pair (counter 2) (.int 2)] := kernel_rfl%

theorem bumpLeft : initOrder.act "State" "bump_left" [cells 0 0 0 0, .int 1] = some [cells 1 0 0 0] := kernel_rfl%

/-- Two operations in one step, both on `right`. -/
theorem bumpRight : initOrder.act "State" "bump_right" [cells 1 0 0 0, .int 1] = some [cells 1 2 0 0] := kernel_rfl%

/-- An operation at one key leaves the other key and the other fields. -/
theorem bumpCell : initOrder.act "State" "bump_cell" [cells 1 2 0 0, .int 1] = some [cells 1 2 0 1] := kernel_rfl%

/-! ## keyed_log::mem -/

def mem.graph : Graph := inputGraph% "keyed_log.json"
def mem.normal : Normal := normal% "keyed_log.json" "mem"
def mem.program : Program := handled% "keyed_log.json" "mem"

theorem memNormal : normalize mem.graph "mem" = .ok mem.normal := kernel_rfl%
theorem memBound : BoundH mem.graph "mem" .full mem.normal ⟨mem.program, []⟩ :=
  ⟨memNormal, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def memStates : Tree := tree% "keyed_log_mem.cert.json"
theorem memSafe : SafeH mem.graph "mem" .full :=
  safeH (all := memStates) memBound kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)

/-! ## keyed_log::tail -/

def tail.graph : Graph := inputGraph% "keyed_log.json"
def tail.normal : Normal := normal% "keyed_log.json" "tail"
def tail.program : Program := handled% "keyed_log.json" "tail"

theorem tailNormal : normalize tail.graph "tail" = .ok tail.normal := kernel_rfl%
theorem tailBound : BoundH tail.graph "tail" .full tail.normal ⟨tail.program, []⟩ :=
  ⟨tailNormal, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def tailStates : Tree := tree% "keyed_log_tail.cert.json"
theorem tailSafe : SafeH tail.graph "tail" .full :=
  safeH (all := tailStates) tailBound kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)

/-! ### What a log holds -/

/-- A state from the round, what was read at each key, and the two logs. -/
def logs (round s0 s1 : Int) (l0 l1 : V) : V :=
  .con 0 [.int round, .list [.con 0 [.int 0, .int s0], .con 0 [.int 1, .int s1]],
    .list [.con 0 [.int 0, l0], .con 0 [.int 1, l1]]]

def entries (xs : List Int) : V := .con 0 [.list (xs.map .int)]
def last (x : Int) : V := .con 0 [.int x]

def mem.act (name : String) (args : List V) : Option (List V) :=
  gives mem.program (place mem.normal.graph "State" name) args
def tail.act (name : String) (args : List V) : Option (List V) :=
  gives tail.program (place tail.normal.graph "State" name) args

/-- The two handlers keep different things from the start on. -/
theorem memStart : mem.program.starts = [logs 0 0 0 (entries []) (entries [])] := kernel_rfl%
theorem tailStart : tail.program.starts = [logs 0 0 0 (last 0) (last 0)] := kernel_rfl%

/-- An empty log reads as 0, although `seen` held something else. -/
theorem memEmpty : mem.act "read" [logs 0 7 7 (entries []) (entries []), .int 0] =
    some [logs 0 0 7 (entries []) (entries [])] := kernel_rfl%
theorem tailEmpty : tail.act "read" [logs 0 7 7 (last 0) (last 0), .int 0] =
    some [logs 0 0 7 (last 0) (last 0)] := kernel_rfl%

/-- A write at key 1 stays there: key 0 still reads 0, and key 1 reads what was written. -/
theorem memWrite : mem.act "write" [logs 0 0 0 (entries []) (entries []), .int 1] =
    some [logs 1 0 0 (entries []) (entries [1])] := kernel_rfl%
theorem memReadOne : mem.act "read" [logs 1 0 0 (entries []) (entries [1]), .int 1] =
    some [logs 1 0 1 (entries []) (entries [1])] := kernel_rfl%
theorem memReadZero : mem.act "read" [logs 1 0 1 (entries []) (entries [1]), .int 0] =
    some [logs 1 0 1 (entries []) (entries [1])] := kernel_rfl%

/-- `last` and then `append` in one step: the entry is one more than the last one, at the same key. One handler
keeps both entries, the other only the new one. -/
theorem memBump : mem.act "bump" [logs 1 0 0 (entries []) (entries [1]), .int 1] =
    some [logs 2 0 0 (entries []) (entries [1, 2])] := kernel_rfl%
theorem tailBump : tail.act "bump" [logs 1 0 0 (last 0) (last 1), .int 1] =
    some [logs 2 0 0 (last 0) (last 2)] := kernel_rfl%

/-- The guard runs before the operation, so a step that is not enabled gives nothing. -/
theorem memGuard : mem.act "write" [logs 3 0 0 (entries []) (entries []), .int 1] = some [] := kernel_rfl%

/-! ## Without their handlers

The unchanged reader has no meaning for the original sources. So the verdicts above are only about models whose
handlers were put in by `normalize`. -/

theorem initOrderAlone : Silent initOrder.graph "m" := silent_of_unread kernel_rfl%
theorem twoCountersAlone : Silent twoCounters.graph "m" := silent_of_unread kernel_rfl%
theorem memAlone : Silent mem.graph "mem" := silent_of_unread kernel_rfl%
theorem tailAlone : Silent tail.graph "tail" := silent_of_unread kernel_rfl%

/-! ## token_ring

The model refines a spec in a second file, and a program of several files has no normal form here. -/

def ring : Graph := inputGraph% "token_ring.json"

theorem ringBag : SilentH ring "bag" := silentH_of_refused (why := "effects in several files") kernel_rfl%
theorem ringFifo : SilentH ring "fifo" := silentH_of_refused (why := "effects in several files") kernel_rfl%
theorem ringLossy : SilentH ring "lossy" := silentH_of_refused (why := "effects in several files") kernel_rfl%
theorem ringLive : SilentH ring "live" := silentH_of_refused (why := "effects in several files") kernel_rfl%

end F0.V11.HandleTargets
