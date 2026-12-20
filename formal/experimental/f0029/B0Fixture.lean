import B0Origin
import SurfaceQuote

/-! Native source control. The exporter and JSON quotation provide syntax
    only. Kernel reduction checks the reading of the actual quoted graph. -/
namespace F0029.B0.Fixture
open Surface
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

elab "b0Swap%" : term => do
  quoteGraph (← IO.FS.readFile "b0.json")

def graph : Graph := b0Swap%

def swap (q : Reading) : Bool :=
  let p := q.program
  let after := advance p p.initial
  let ids := inventory p
  p.fields.map Ident.text == ["west","east"] &&
  List.ofFn p.initial == [false,true] &&
  List.ofFn after == [true,false] &&
  List.ofFn (advance p after) == [false,true] &&
  p.predicates.map (·.decl.name.text) == ["daylight","exclusive","contexts"] &&
  p.requests.map (·.target.val) == [1,1,0] &&
  ids.map (·.entry) == [2,2,2] && ids.map (·.index) == [0,1,2] &&
  ids.map (·.written.member.text) == ["exclusive","exclusive","daylight"] &&
  ids.all (fun o => o.declaration.name.text == o.written.member.text) &&
  observations p p.initial == [true,true,true] &&
  observations p after == [true,true,false]

def check (g : Graph) : Bool :=
  match (source g "three_rms").run with
  | .ok q => swap q
  | .excluded _ => false

theorem inhabited : ∃ q, SpecB0 graph "three_rms" q ∧ swap q = true := by
  have h : check graph = true := by decide +kernel
  unfold check at h
  split at h
  · rename_i q ok
    exact ⟨q,source_iff.mp (Rules.ok_iff.mp ok),h⟩
  · contradiction

#print axioms inhabited
end F0029.B0.Fixture
