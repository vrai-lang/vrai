import B0Evidence
import RustSearch
import B0Order
import B0Controls

namespace F0029.B0.Fixture
open Surface
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def strictCall (m : String) : Scope.Invocation :=
  ⟨m,[("experimental-certified-run",""),("experimental-require-certification",""),("model",m)]⟩

def linked (g : Graph) (m : String) : Bool :=
  ((Scope.admitted RustSearch.limits g (strictCall m)).map (·.mode)) == some .engineLinked

def reverseItems : Graph :=
  {graph with files := graph.files.map fun f => {f with ast := ⟨f.ast.items.reverse⟩}}

/-- The exporter emits the model first. Only the top-level item order
    changes in reverseItems. Both must reach the same certification mode. -/
theorem both_orders :
    RustSearch.strict "three_rms" (strictCall "three_rms").options = true ∧
    passes installed graph = true ∧ passes installed reverseItems = true ∧
    linked graph "three_rms" = true ∧ linked reverseItems "three_rms" = true := by
  decide +kernel

def changeImpl (fn : ImplItem → List Item) : Graph :=
  let change : Item → List Item
    | .impl i => fn i
    | it => [it]
  {graph with files := graph.files.map fun f => {f with ast := ⟨f.ast.items.flatMap change⟩}}

def refusedDeclaration (g : Graph) (name : String) : Bool :=
  match Scope.classifyInput RustSearch.limits g (strictCall "three_rms") with
  | .refused (.declaration key _) => key == name
  | _ => false

/-- A second impl still fails the declaration gate. An invalid member
    inside a single impl is now reported at that member. -/
theorem phase_controls :
    refusedDeclaration (changeImpl fun i => [.impl i,.impl i]) "Lamps" = true ∧
    refusedDeclaration (changeImpl fun i => [.impl {i with items := i.items.map fun f =>
      if f.name.text == "contexts" then {f with isSpec := true} else f}]) "contexts" = true ∧
    linked reordered "dawn" = true := by decide +kernel

theorem swap_produced : ∃ q c, SpecB0 graph "three_rms" q ∧ swap q = true ∧
    Machine.produce graph "three_rms" = some c ∧
    OriginAgreement q c.source ∧ RequestAgreement q c.source := by
  obtain ⟨q,spec,room,_,obs⟩ := eligible
  obtain ⟨c,success⟩ := produce_complete_of_source spec (installed_language room)
  exact ⟨q,c,spec,obs,success⟩

theorem reindexed_produced : ∃ q c, SpecB0 reordered "dawn" q ∧
    Machine.produce reordered "dawn" = some c ∧
    OriginAgreement q c.source ∧ RequestAgreement q c.source := by
  have ok := permutation
  unfold reindexed at ok
  split at ok <;> try contradiction
  rename_i q hit
  obtain ⟨spec,room⟩ := classify_ok.mp hit
  obtain ⟨c,success⟩ := produce_complete_of_source spec (installed_language room)
  exact ⟨q,c,spec,success⟩

run_cmd Induction.audit ``declaration_pass
run_cmd Induction.audit ``phase_controls
run_cmd Induction.audit ``both_orders
run_cmd Induction.audit ``swap_produced
run_cmd Induction.audit ``reindexed_produced
#print axioms declaration_pass
#print axioms phase_controls
#print axioms both_orders
#print axioms swap_produced
#print axioms reindexed_produced
end F0029.B0.Fixture
