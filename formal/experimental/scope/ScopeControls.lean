import ScopeLedger
import ScopeFixtures
import Surface.Json

/-!
# Controls on exported sources

Executable checks over `surface_ast_dump` exports. They are evaluated by the elaborator,
not proved in the kernel. The general facts they instantiate are the theorems of
`ScopeFirst`, `ScopeInventory`, `ScopeClassify` and `ScopeLedger`.
-/

namespace Scope.Controls
open Surface Scope

def graph (s : String) : Option Graph := (Lean.Json.parse s >>= Surface.decodeGraph).toOption

/-- The depth bound: 127 syntax levels. The deepest input in the corpus nests 19, and the
resolver spends at most two of its 256 levels per syntax level. See the classifier note. -/
def lim : Limits := ⟨127⟩

/-- An opted-in invocation of a model. -/
def call (m : String) (opts : List (String × String) := []) : Invocation :=
  ⟨m, ("experimental-certify", "finite") :: opts⟩

def run (lim : Limits) (g : Option Graph) (m : String) (opts : List (String × String) := []) : Option Outcome :=
  g.map fun g => classifyInput lim g (call m opts)

def Outcome.inv? : Outcome → Option Inventory
  | .inScope i => some i
  | .refused _ => none

def Outcome.refusal? : Outcome → Option Refusal
  | .refused r => some r
  | .inScope _ => none

def inScope (o : Option Outcome) : Bool := (o.bind Outcome.inv?).isSome

def refused (o : Option Outcome) (p : Refusal → Bool) : Bool := ((o.bind Outcome.refusal?).map p).getD false

def withEntries (g : Graph) (m : String) (f : List ModelEntry → List ModelEntry) : Graph :=
  { g with files := g.files.map fun file => { file with ast := ⟨file.ast.items.map fun
    | .model mi => if mi.name.text = m then .model { mi with entries := f mi.entries } else .model mi
    | it => it⟩ } }

def mutate (s : String) (m : String) (f : List ModelEntry → List ModelEntry) : Option Graph :=
  (graph s).map (withEntries · m f)

open Fixtures

/-! Named in-scope witnesses, whatever any translator does. -/

#guard inScope (run lim (graph lostUpdate) "two_procs")
#guard inScope (run lim (graph lostUpdate) "one_proc")
#guard inScope (run lim (graph helperBound) "bins")
#guard inScope (run lim (graph lifts) "lifts")
#guard inScope (run lim (graph localLet) "counters")
#guard inScope (run lim (graph bindings) "bounded")

/-! Inventory: requests, generated checks and policies are kept exactly. -/

def inv (s m : String) : Option Inventory := (run lim (graph s) m).bind Outcome.inv?

#guard ((inv lostUpdate "two_procs").map fun i =>
  i.invariants.map (·.key) == [["State", "no_lost_update"]] && i.generated.isEmpty &&
    i.deadlock.enabled == false && i.bindings.isEmpty) == some true

-- One generated range check, from `Map<Bin, 0..=1>`, and an explicit deadlock policy.
#guard ((inv helperBound "bins").map fun i =>
  i.generated.map (·.name.text) == ["fill"] && i.deadlock.enabled) == some true

-- A repeated invariant keeps both occurrences, with indices 0 and 1.
#guard ((inv localLet "counters").map fun i =>
  i.invariants.map (fun o => (o.key, o.index)) ==
    [(["State", "bounded"], 0), (["State", "bounded"], 1)]) == some true

-- Dropping the duplicate is visible to reconciliation.
#guard ((inv localLet "counters").map fun i =>
  (i.entries.filterMap fun
    | .requests r => some ((dropElem r 1).elems.length, r.elems.length)
    | _ => none) == [(1, 2)]) == some true

-- Bindings and closed assumptions are inventoried before any test.
#guard ((inv bindings "bounded").map fun i =>
  i.bindings.map (·.name.text) == ["LIMIT"] && i.assumptions.map (·.key) == [["limit_ok"]] &&
    i.deadlock.enabled) == some true

-- A changed binding changes the inventory and stays in scope.
def bump : List ModelEntry → List ModelEntry :=
  List.map fun
    | .const n (.mk (.int 2) s) sp => .const n (.mk (.int 3) s) sp
    | e => e

#guard (((mutate bindings "bounded" bump).map fun g => classifyInput lim g (call "bounded")).bind
  Outcome.inv? |>.map fun i => i.bindings.map fun b => match b.value with
    | .mk (.int n) _ => n
    | _ => 0) == some [3]

/-! First refusals, each with its source witness. -/

-- The caller declared before its callees.
#guard refused (run lim (graph helperForward) "bins") fun
  | .forwardCall "route" "clear" _ => true
  | _ => false

-- Swap init and next: `Order` names the first displaced entry, its index and both keys.
def swap : List ModelEntry → List ModelEntry
  | a :: i :: n :: rest => a :: n :: i :: rest
  | es => es

#guard refused ((mutate lostUpdate "two_procs" swap).map fun g => classifyInput lim g (call "two_procs")) fun
  | .order 1 _ "init" "next" => true
  | _ => false

-- An unsupported sibling with no temporal goals: a deferred state constraint.
def constrain (es : List ModelEntry) : List ModelEntry :=
  es ++ [.set ⟨"constraints", default⟩ (.mk (.seq [.mk (.path ⟨[⟨"State", default⟩, ⟨"terminated", default⟩], default⟩) default]) default) default]

#guard refused ((mutate lostUpdate "two_procs" constrain).map fun g => classifyInput lim g (call "two_procs")) fun
  | .request 5 0 "constraints" _ => true
  | _ => false

-- A nonempty strengthening list.
def strengthen (es : List ModelEntry) : List ModelEntry :=
  es ++ [.set ⟨"inductive", default⟩ (.mk (.seq [.mk (.path ⟨[⟨"State", default⟩, ⟨"terminated", default⟩], default⟩) default]) default) default]

#guard refused ((mutate lostUpdate "two_procs" strengthen).map fun g => classifyInput lim g (call "two_procs")) fun
  | .strengthening 5 _ => true
  | _ => false

-- A compound constant value, and the graph-only literal 2^63.
def tuple : List ModelEntry → List ModelEntry :=
  List.map fun
    | .const n (.mk _ s) sp => .const n (.mk (.tuple [.mk (.int 1) s, .mk (.int 2) s]) s) sp
    | e => e

def huge : List ModelEntry → List ModelEntry :=
  List.map fun
    | .const n (.mk _ s) sp => .const n (.mk (.int 9223372036854775808) s) sp
    | e => e

#guard refused ((mutate bindings "bounded" tuple).map fun g => classifyInput lim g (call "bounded")) fun
  | .constValue "LIMIT" "tuple" _ => true
  | _ => false

#guard refused ((mutate bindings "bounded" huge).map fun g => classifyInput lim g (call "bounded")) fun
  | .literal _ => true
  | _ => false

-- Settings outside the request options.
#guard refused (run lim (graph lostUpdate) "two_procs" [("set", "N=3")]) fun
  | .setting "set" => true
  | _ => false
#guard refused (run lim (graph lostUpdate) "two_procs" [("max-distinct", "2000")]) fun
  | .setting "max-distinct" => true
  | _ => false
#guard inScope (run lim (graph lostUpdate) "two_procs" [("experimental-certify", "finite"), ("max-distinct", "512")])

-- A missing model is a frame refusal, not a translator stop.
#guard refused (run lim (graph lostUpdate) "three_procs") fun
  | .frame 0 "three_procs" _ => true
  | _ => false

-- A generated check from a bounded variant payload is a request, so the model is in scope.
#guard inScope (run lim (graph payload) "modes")
#guard ((inv payload "modes").map fun i => i.generated.map (·.name.text) == ["mode"] &&
  i.slots.map (Slot.physical i.bounded) == [0]) == some true

-- A second impl of the state struct is refused, so none of its bodies goes unread.
def twice (g : Graph) : Graph :=
  { g with files := g.files.map fun file => { file with ast := ⟨file.ast.items.flatMap fun
    | .impl i => [.impl i, .impl i]
    | it => [it]⟩ } }

#guard refused ((graph lostUpdate).map fun g => classifyInput lim (twice g) (call "two_procs")) fun
  | .declaration "State" _ => true
  | _ => false

-- A quantifier over a state collection is not over a fixed domain.
def overState : List Item → List Item :=
  List.map fun
    | .impl i => .impl { i with items := i.items.map fun f =>
        if f.name.text = "terminated" then
          { f with body := .mk [] (.mk (.quant .all [.mk (.mk (.path ⟨[⟨"p", default⟩], default⟩) default)
              (.in_ (.mk (.field (.mk .selfValue default) ⟨"pc", default⟩) default)) ⟨7, 9⟩]
              (.mk [] (.mk (.bool true) default) default)) default) default }
        else f }
    | it => it

#guard refused ((graph lostUpdate).map fun g => classifyInput lim
    { g with files := g.files.map fun file => { file with ast := ⟨overState file.ast.items⟩ } }
    (call "two_procs")) fun
  | .expression "binder domain" ⟨7, 9⟩ => true
  | _ => false

-- Subtraction: set difference through field reads and through a local binding is refused;
-- integer subtraction through a local binding, a range field and an `Int` field is admitted.
#guard refused (run lim (graph setsField) "sets") fun
  | .expression "set difference" _ => true
  | _ => false
#guard refused (run lim (graph setsLocal) "sets") fun
  | .expression "set difference" _ => true
  | _ => false
#guard inScope (run lim (graph setsInts) "sets")
-- Integer subtraction through a helper result, a table lookup, a binder and a parameter.
#guard inScope (run lim (graph subShapes) "shapes")

/-! The first graduation admits literal range aliases and finite set union. -/

#guard inScope (run lim (graph guarded) "guarded")
#guard inScope (run lim (graph guarded) "exposed")
#guard inScope (run lim (graph publish) "workers")
-- The alias bound is a generated check: `values` carries the key alias and its value range.
#guard ((run lim (graph guarded) "guarded").bind Outcome.inv?).map (·.generated.length) = some 3

/-! Still excluded, each with a witnessed refusal. -/

#guard refused (run lim (graph setsMeet) "sets") fun
  | .expression "set or bit operator" _ => true
  | _ => false
#guard refused (run lim (graph aliasComputed) "computed") fun
  | .bounds "Slot" _ => true
  | _ => false
#guard refused (run lim (graph topFn) "topfn") fun
  | .declaration "same" _ => true
  | _ => false

/-! Review regressions. -/

-- Set difference under a length read, between two set fields.
#guard refused (run lim (graph setsLen) "sets") fun
  | .expression "set difference" _ => true
  | _ => false
-- A parameterized variant is refused, and its payload bound is still kept by the inventory.
#guard refused (run lim (graph genericVariant) "modes") fun
  | .generic "Mode" _ => true
  | _ => false
#guard ((graph genericVariant).map fun g =>
    let items := (g.files.head?.map (·.ast.items)).getD []
    (modelsNamed items "modes").map fun m => (inventory lim.depth items m).generated.length) = some [1]
-- Sequences hold integers only.
#guard refused (run lim (graph seqBool) "flags") fun
  | .declaration "Seq" _ => true
  | _ => false
-- The generic helper has exactly one static function.
#guard refused (run lim (graph genericTwo) "cells") fun
  | .generic "Cell" _ => true
  | _ => false
-- Two refusals of one rank: the earlier one in the source wins, here the closed function
-- before the state impl.
#guard refused (run lim (graph pushOrder) "pushes") fun
  | .expression "method push" s => s.lo < 130
  | _ => false
-- The invocation must opt in, and a `model` option must name the selected model.
#guard refused ((graph lostUpdate).map fun g => classifyInput lim g ⟨"two_procs", []⟩) fun
  | .setting "experimental-certify" => true
  | _ => false
#guard refused (run lim (graph lostUpdate) "two_procs" [("model", "one_proc")]) fun
  | .setting "model" => true
  | _ => false
#guard inScope (run lim (graph lostUpdate) "two_procs" [("model", "two_procs")])
-- A bare or auto opt-in with a witness resolves to replay, and a family to parametric:
-- neither is a finite run.
#guard refused ((graph lostUpdate).map fun g =>
    classifyInput lim g ⟨"two_procs", [("experimental-certify", ""), ("witness", "w.json")]⟩) fun
  | .setting "witness" => true
  | _ => false
#guard refused (run lim (graph lostUpdate) "two_procs" [("family", "Proc")]) fun
  | .setting "family" => true
  | _ => false
#guard inScope ((graph lostUpdate).map fun g =>
    classifyInput lim g ⟨"two_procs", [("experimental-certify", "auto")]⟩)
#guard refused ((graph lostUpdate).map fun g =>
    classifyInput lim g ⟨"two_procs", [("experimental-certify", "replay")]⟩) fun
  | .setting "experimental-certify" => true
  | _ => false

/-! Second review regressions. -/

-- Model constants: union is admitted, difference and variant values are not.
#guard inScope (run lim (graph constUnion) "m")
#guard refused (run lim (graph constDiff) "m") fun
  | .expression "set difference" _ => true
  | _ => false
#guard refused (run lim (graph constVariant) "m") fun
  | .constValue "M" "variant" _ => true
  | _ => false
-- Sequence literals hold integers, whether or not a Seq type is written.
#guard refused (run lim (graph seqBoolLit) "m") fun
  | .expression "sequence" _ => true
  | _ => false
#guard refused (run lim (graph seqSeq) "m") fun
  | .expression "sequence" _ => true
  | _ => false
-- The generic helper is specialized at scalars, and its result has the specialization's kind.
#guard refused (run lim (graph genericSet) "m") fun
  | .generic "Box" _ => true
  | _ => false
#guard inScope (run lim (graph genericSub) "m")

/-! Both sides of the depth bound. -/

def depthOf (s m : String) : Nat :=
  ((List.range 64).find? fun d => inScope (run ⟨d⟩ (graph s) m)).getD 0

#guard depthOf lostUpdate "two_procs" > 0
#guard inScope (run ⟨depthOf lostUpdate "two_procs"⟩ (graph lostUpdate) "two_procs")
#guard refused (run ⟨depthOf lostUpdate "two_procs" - 1⟩ (graph lostUpdate) "two_procs") fun
  | .depth _ => true
  | _ => false

/-! Ledger rows. -/

/-- Stubs, not translator runs. `recordedRefusal` restates the round 5 record that the
translator refused these selections; no translator runs here. -/
def recordedRefusal : Translator := fun _ _ => false
def acceptsAll : Translator := fun _ _ => true

def rowOf (s m : String) (tr : Translator) : Option Row :=
  (graph s).map fun g => row tr lim g (call m)

def isDefect : Option Row → Bool
  | some .defect => true
  | _ => false

def isExcluded : Option Row → Bool
  | some (.excluded _) => true
  | _ => false

-- Round 5 recorded the helper-choice selections refused at declarations. Under the ledger
-- that refusal is a completeness defect, not an exclusion.
#guard isDefect (rowOf helperBound "bins" recordedRefusal)
#guard isDefect (rowOf lifts "lifts" recordedRefusal)
#guard isDefect (rowOf localLet "counters" recordedRefusal)
-- A translator that accepts the forward call does not make it in scope.
#guard isExcluded (rowOf helperForward "bins" acceptsAll)

end Scope.Controls
