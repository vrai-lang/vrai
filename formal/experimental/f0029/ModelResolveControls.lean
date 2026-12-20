import FrameControls
import ModelResolve

namespace F0029.Machine.Controls
open Surface

def graph? := Frame.Controls.exported.toOption

-- Type binders and value ranges have different endpoint checks. In
-- particular an invalid upper literal cannot be rescued by subtraction.
def anonymousRange (lo hi : Int) (incl : Bool) : Option TypedTLA.EvalRes := do
  let l : Layout := { atom := "", variants := [], owner := "Slots", outer := none,
                      tags := [], fields := ["v"] }
  let t := TypeExpr.mk (.range (.mk (.int lo) default) (.mk (.int hi) default) incl) default
  let (_,d) ← binder l (.mk (.mk (.path ⟨[⟨"k",default⟩],default⟩) default) (.type t) default)
  return d.eval 0 (fun _ => none)

#guard anonymousRange (-1) 0 true == some (.ok (.set [.int (-1), .int 0]))
#guard anonymousRange 2 4 false == some (.ok (.set [.int 2, .int 3]))
#guard (anonymousRange 0 9223372036854775808 false).isNone
#guard (anonymousRange 0 (-9223372036854775808) false).isNone
#guard (anonymousRange (-9223372036854775809) 0 true).isNone

def editItems (g : Graph) (edit : List Item → List Item) : Graph :=
  { g with files := g.files.map fun f => { f with ast := ⟨edit f.ast.items⟩ } }

def methods (g : Graph) (edit : List FnItem → List FnItem) : Graph :=
  editItems g (·.map fun
    | .impl i => .impl { i with items := edit i.items }
    | x => x)

def change (g : Graph) (key : String) (f : FnItem → FnItem) : Graph :=
  methods g (·.map fun d => if d.name.text == key then f d else d)

def load (g : Graph) (name := "two_procs") : Option Program := do
  resolve g (← (Frame.select g name).toOption)

def ready (g : Graph) (name : String) : Bool :=
  match load g name with
  | some p => p.owner == "State" && p.helpers.map (·.key) == ["read","write"] &&
    p.predicates.map Prod.fst == ["no_lost_update","terminated"] &&
    decide (p.state.core = .pair .int (.pair (.map .atom (.sum .bool (.sum .bool .bool))) (.map .atom .int)))
  | none => false

#guard graph?.any fun g => ready g "one_proc" && ready g "two_procs"
#guard graph?.any fun g => (load (methods g fun fs => fs ++ fs)).isNone
#guard graph?.any fun g => (load (change g "read" fun f => {f with selfParam := none})).isNone
#guard graph?.any fun g => (load (change g "terminated" fun f => {f with isSpec := true})).isNone
#guard graph?.any fun g => (load (change g "write" fun f => {f with params := []})).isNone
#guard graph?.any fun g => (load (change g "init" fun f => {f with kind := .fn})).isNone
#guard graph?.any fun g => (load (change g "next" fun f => {f with kind := .fn})).isNone
#guard graph?.any fun g => (load (methods g (·.filter fun f => f.name.text != "read"))).isNone
#guard graph?.any fun g => (load (editItems g (·.map fun
  | .struct s => .struct {s with fields := s.fields ++ s.fields}
  | x => x))).isNone

end F0029.Machine.Controls
