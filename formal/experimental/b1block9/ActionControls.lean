import ActionRoots
import GaugeControls

namespace B1.V1.Actions.Controls
open Surface F0029 Receiver Gauge

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option pp.maxSteps 90

-- Synthetic action syntax over the existing exported Gauge frame.
def id (x : String) : Ident := ⟨x,default⟩
def int (i : Int) : Expr := .mk (.int i) default
def flag (b : Bool) : Expr := .mk (.bool b) default
def ref (x : String) : Expr := .mk (.path ⟨[id x],default⟩) default
def add (a b : Expr) : Expr := .mk (.binary .add a b) default
def old := Receiver.field (id "amount") default default
def self : Expr := .mk .selfValue default
def update (e : Expr) : Expr :=
  .mk (.struct ⟨[id "Gauge"],default⟩ [] [(id "amount",some e)] (some self)) default
def full : Expr :=
  .mk (.struct ⟨[id "Gauge"],default⟩ []
    [(id "amount",some (int 7)),(id "trip",some (flag false))] none) default
def arms (xs : List Expr) : Expr := .mk (.any [] (.arms xs)) default
def seq (ss : List Stmt) (tail := full) : Expr := .mk (.block (.mk ss tail default)) default
def bind (x : String) (e : Expr) := localLet (id x) default default default e
def test (e : Expr) := Stmt.require e default

def overflow := add (int 9223372036854775807) old
def enabled (b : Bool) := seq [test (flag b),bind "unused" overflow]
def brokenGuard := seq [test (.mk (.binary .lt overflow (int 0)) default)]
def shadow := seq [bind "amount" (add old (int 1)),
  bind "amount" (add (ref "amount") old),
  test (.mk (.binary .eq (ref "amount") (int 15)) default)]
  (update (ref "amount"))
def one := arms [update old]
def many := arms [one,arms [shadow,one],enabled false]
def mixed := arms [enabled true,many,brokenGuard]
def malformed := bind "unused" (ref "missing")
def missing := seq [test (flag false),malformed]
def afterFault := seq [bind "bad" overflow,malformed]

def env := globalsEnv d.h d.cs
def layout := actionLayout d.l []
def source (e : Expr) (n := 511) := SourceSem.run n d.ctx (initial d.ctx (state 7 true)) e
def code (e : Expr) (n := 128) := Machine.walk [] true n layout [] e
def target (e : Expr) : Option Machine.Outcomes := do
  let step ← code e
  let _ ← Machine.check (Machine.Context.receiver (packed d.cs)) (packed d.cs) step
  return step.run 0 (ambient (state 7 true))

def Observation (e : Expr) (rows : List Int) (fault : Bool) : Prop :=
  (Lex.resolve 127 env true e).isSome = true ∧
  (measure (prices d.h) 241 true true e).isSome = true ∧
  source e = .done (rows.map fun i => record "Gauge" (state i true)) fault ∧
  target e = some (rows.map (fun i => value (state i true)),fault)

theorem singleton : Observation one [7] false ∧ code one = code (update old) :=
  ⟨⟨by rfl',by rfl',by rfl',by rfl'⟩,by rfl'⟩

theorem ordered :
    Machine.hint layout (add old (int 1)) = none ∧
    Observation shadow [15] false ∧ Observation many [7,15,7] false ∧
    Observation mixed [7,15,7] true := by
  unfold Observation
  repeat' first | apply And.intro | rfl'

theorem disabled_and_fault :
    Observation (enabled false) [] false ∧
    Observation (enabled true) [] true ∧
    Observation brokenGuard [] true ∧
    Observation (arms [enabled true,one]) [7] true ∧
    Observation (arms [one,brokenGuard]) [7] true := by
  unfold Observation
  repeat' first | apply And.intro | rfl'

theorem static :
    source missing = .done [] false ∧
    Lex.resolve 127 env true missing = none ∧ code missing = none ∧
    source afterFault = .done [] true ∧
    Lex.resolve 127 env true afterFault = none ∧ code afterFault = none ∧
    code (arms []) = none ∧ Lex.resolve 127 env true (arms []) = none ∧
    measure (prices d.h) 241 true true (arms []) = none := by
  repeat' first | apply And.intro | rfl'

theorem gaps :
    code many 3 = none ∧ (code many 4).isSome = true ∧
    source (enabled true) 2 = .gap .fuel ∧
    (∀ out, ¬ Agrees d.cs d.ctx (source (enabled true) 2) out) := by
  have low : source (enabled true) 2 = .gap .fuel := by rfl'
  refine ⟨by rfl',by rfl',low,?_⟩
  intro _ p
  obtain ⟨_,_,bad,_⟩ := p
  rw [low] at bad
  contradiction

def startup (e : Expr) : Option Machine.Outcomes := do
  let step ← readBody [] false layout [] e
  let _ ← Machine.check (fun _ => none) (packed d.cs) step
  return step.run 0 (fun _ => none)

theorem no_receiver :
    (Lex.writes (Lex.resolve 127) {env with receiver := false} true full).isSome = true ∧
    startup full = some ([value (state 7 false)],false) ∧
    SourceSem.run 511 d.ctx ⟨[],none,[]⟩ full = .done [record "Gauge" (state 7 false)] false ∧
    Lex.writes (Lex.resolve 127) {env with receiver := false} true (update old) = none ∧
    readBody [] false layout [] (update old) = none := by
  repeat' first | apply And.intro | rfl'

end B1.V1.Actions.Controls
