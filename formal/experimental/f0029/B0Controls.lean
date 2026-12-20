import B0Admission
import B0Fixture
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace F0029.B0.Fixture
open Surface
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

def tight : Limits :=
  {layout := 4, resolver := 4, block := 1, inspection := 6, evaluation := 6,
   translation := 14, typeCheck := 2, packet := some 6}

def passes (l : Limits) (g : Graph) : Bool :=
  match classify l g "three_rms" with
  | .ok q => swap q
  | .excluded _ => false

theorem eligible : ∃ q, SpecB0 graph "three_rms" q ∧ Within installed q ∧
    Within tight q ∧ swap q = true := by
  have h : passes installed graph = true := by decide +kernel
  have e : passes tight graph = true := by decide +kernel
  unfold passes at h e
  split at h <;> try contradiction
  rename_i q ok
  split at e <;> try contradiction
  rename_i p atLimit
  obtain ⟨spec,room⟩ := classify_ok.mp ok
  obtain ⟨spec',edge⟩ := classify_ok.mp atLimit
  cases reading_unique spec spec'
  exact ⟨q,spec,room,edge,h⟩

def short (l : Limits) (b : Budget) (n : Nat) : Bool :=
  match classify l graph "three_rms" with
  | .excluded ⟨.limit resource used cap, some _⟩ =>
    decide (resource = b ∧ used = n + 1 ∧ cap = n)
  | _ => false

/-- Each limit can be the first refusal, with all other charges in budget. -/
theorem edges :
    short {tight with layout := 3} .layout 3 &&
    short {tight with resolver := 3} .resolver 3 &&
    short {tight with block := 0} .block 0 &&
    short {tight with inspection := 5} .inspection 5 &&
    short {tight with evaluation := 5} .evaluation 5 &&
    short {tight with translation := 13} .translation 13 &&
    short {tight with typeCheck := 1} .typeCheck 1 &&
    short {tight with packet := some 5} .packet 5 := by decide +kernel

/-- Source-level boundaries under the fixed profiles. No large generated
    record or packet needs to be run to test the budget arithmetic. -/
theorem defaultEdges (s : Span) :
    (enforce language [⟨.layout,998+2,s⟩]).run = .ok () ∧
    (enforce language [⟨.layout,999+2,s⟩]).run =
      .excluded ⟨.limit .layout 1001 1000,some s⟩ ∧
    (enforce installed [⟨.packet,127,s⟩]).run = .ok () ∧
    (enforce installed [⟨.packet,128,s⟩]).run =
      .excluded ⟨.limit .packet 128 127,some s⟩ ∧
    (enforce language [⟨.packet,128,s⟩]).run = .ok () := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def edit (name : String) (change : Expr → Expr) (g : Graph) : Graph :=
  let update (f : FnItem) :=
    let .mk ss e s := f.body
    if f.name.text == name then {f with body := .mk ss (change e) s} else f
  let item : Item → Item
    | .impl i => .impl {i with items := i.items.map update}
    | it => it
  {g with files := g.files.map fun f => {f with ast := ⟨f.ast.items.map item⟩}}

def nonliteral : Expr → Expr
  | .mk (.struct p [] ((k,some e) :: rest) none) s =>
    .mk (.struct p [] ((k,some (.mk (.unary .not e) (spanOf e))) :: rest) none) s
  | e => e

def unsupported (e : Expr) := Expr.mk (.binary .or e e) (spanOf e)

def clash : Expr → Expr
  | .mk (.field _ f) s => .mk (.field (.mk .selfValue s) f) s
  | e => e

def refusal (g : Graph) (expected : Cause) (l : Limits := installed) : Bool :=
  match classify l g "three_rms" with
  | .excluded ⟨why,some _⟩ => decide (why = expected)
  | _ => false

/-- A failure in the unrequested predicate is still a source failure.
    The initial-value rule wins over a later invalid predicate and a limit. -/
theorem exclusions :
    refusal (edit "contexts" unsupported graph) .expression &&
    refusal (edit "daylight" clash graph) .recordingConflict &&
    refusal (edit "start" nonliteral (edit "contexts" unsupported graph)) .literalRequired
      {installed with layout := 0} := by
  decide +kernel

def misspell : Expr → Expr
  | .mk (.field self field) s => .mk (.field self {field with text := "mist"}) s
  | e => e

/-- Keep the four-byte field site, even though the enclosing read and
    the later malformed method both have different spans. -/
theorem exactSite :
    classify installed (edit "daylight" misspell (edit "contexts" unsupported graph)) "three_rms" =
      .excluded ⟨.unknownField "mist", some ⟨296,300⟩⟩ := by rfl

/-- Reverse the three independent declaration schedules. Keep field
    assignments and request sites in their original written order. -/
def reordered : Graph :=
  let item : Item → Item
    | .struct s => .struct {s with fields := s.fields.reverse}
    | .impl i => .impl {i with items := i.items.reverse}
    | .model m => .model {m with name := {m.name with text := "dawn"}}
    | it => it
  {graph with
    files := graph.files.map fun f => {f with ast := ⟨f.ast.items.reverse.map item⟩}
    models := ["dawn"]
    lowered := [("dawn",some "ignored")]}

def reindexed : Bool :=
  match classify installed reordered "dawn" with
  | .ok q =>
    let p := q.program
    let after := advance p p.initial
    p.fields.map Ident.text == ["east","west"] &&
    List.ofFn p.initial == [true,false] && List.ofFn after == [false,true] &&
    p.requests.map (·.target.val) == [1,1,2] &&
    observations p p.initial == [true,true,true] &&
    observations p after == [true,true,false]
  | .excluded _ => false

theorem permutation : reindexed = true := by decide +kernel

run_cmd do
  for decl in [``position_get, ``simultaneous, ``Reads.accepted, ``Reads.unique,
      ``tabulate_get, ``source_iff, ``boundary, ``installed_language, ``classify_ok,
      ``classify_excluded, ``disjoint, ``exclusion, ``reading_unique, ``classify_independent,
      ``inhabited, ``eligible, ``edges, ``defaultEdges, ``exclusions, ``exactSite, ``permutation] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "unchecked proof or unapproved axiom for {decl}"

#print axioms classify_ok
#print axioms exclusion
#print axioms permutation
#print axioms eligible
#print axioms edges
#print axioms exclusions
#print axioms exactSite
end F0029.B0.Fixture
