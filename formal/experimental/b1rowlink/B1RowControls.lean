import B1RowExamples

namespace B1.V1.RowAdapter.Tests
open F0029 RustSearch Pipeline.Lowering Scheduled Sample Examples SetupProof

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 100

def original := (header die.graph (call die)).get (by rfl')
def meter := (header front.graph (call front)).get (by rfl')
def gaugeHeader := (header gauge.graph (call gauge)).get (by rfl')

def replace (p : SpockIR.Program) (owner : String) (fs : List SpockIR.Field) :=
  {p with types := #[⟨owner,.struct fs⟩]}

def swapped := replace front.program "Meter" [⟨"y",1⟩,⟨"x",1⟩]
def crossed := replace front.program "Other" [⟨"x",1⟩,⟨"y",1⟩]
def shorter := replace front.program "Meter" [⟨"x",1⟩]
def otherKind := replace gauge.program "Gauge" [⟨"right",2⟩,⟨"live",1⟩,⟨"left",1⟩]
def erased := replace die.program "State" [⟨"big",1⟩,⟨"small",1⟩]

-- All values in the original packet still typecheck after swapping the
-- two Int declarations, changing only the owner, or erasing both ranges.
theorem declarations :
    aligned meter front.program front.rows = true ∧
    front.rows.all (vtB swapped (stateTy swapped)) = true ∧ layout meter swapped = false ∧
    front.rows.all (vtB crossed (stateTy crossed)) = true ∧ layout meter crossed = false ∧
    die.rows.all (vtB erased (stateTy erased)) = true ∧ layout original erased = false ∧
    layout meter shorter = false ∧ layout gaugeHeader otherKind = false := by
  decide +kernel

-- stateTy defaults to the index of Bool despite the valid state definition.
def fallback := {front.program with tys := #[.bool,.int]}
def copied := {front.program with
  state := 1
  tys := front.program.tys.push (.defn 1)
  types := front.program.types ++ front.program.types}

theorem indices :
    stateTy fallback = 0 ∧ vtB fallback (stateTy fallback) (.bool false) = true ∧
    layout meter fallback = false ∧ layout meter copied = true ∧
    aligned meter copied front.rows = false ∧
    aligned meter copied [.struct 1 [.int 0,.int 0]] = true ∧
    aligned meter front.program [.struct 0 [.int 0]] = false ∧
    aligned meter front.program [.struct 0 [.int 0,.int 0,.int 0]] = false ∧
    aligned gaugeHeader gauge.program [.struct 0 [.int 1,.int 0,.int 7]] = false := by
  decide +kernel

-- A row with a representable out-of-bounds integer is still available
-- to both diagnoses. The generated failure beats false and deadlock.
def outside := SpockIR.Val.struct 0 [.int 3,.bool false,.int 6]

def diagnose := do
  let a ← admit gauge.graph (call gauge)
  let .ready ctx _ := SourceSem.load gauge.graph (call gauge).model | none
  let v ← sourceState gauge.program outside
  return (SourceSem.diagnose ctx v,Finite.diagnose a.core (bk gauge.program outside))

theorem generated :
    Violation.RowLink gaugeHeader gauge.program outside ∧
    diagnose = some (.ok (some (.predicateFalse 0)),some .generated) :=
  ⟨rowLink (by decide +kernel) (by decide +kernel),by rfl'⟩

-- Isolate the nonempty/unique checks by changing both descriptions
-- together. This does not require admission of malformed source graphs.
def duplicateHeader := {meter with state := {meter.state with
  fields := meter.state.fields.take 1 ++ meter.state.fields.take 1}}
def duplicate := replace front.program "Meter" [⟨"x",1⟩,⟨"x",1⟩]

theorem malformed :
    fields duplicate (columns duplicateHeader.state) [⟨"x",1⟩,⟨"x",1⟩] = true ∧
    layout duplicateHeader duplicate = false ∧
    layout {meter with state := {meter.state with fields := []}}
      (replace front.program "Meter" []) = false := by
  decide +kernel

-- The list proof does not impose trace validity or deduplicate a cover.
theorem repeated :
    ∃ ss, Projection original die.program (die.rows ++ die.rows) ss ∧ ss.length = 14 ∧
      ss.take 7 = ss.drop 7 := by
  obtain ⟨ss,proj⟩ := project (h := original) (p := die.program) (xs := die.rows ++ die.rows)
    (by decide +kernel)
  refine ⟨_,proj,?_⟩
  have eq : ss = (sourceRows die.program (die.rows ++ die.rows)).getD [] := by
    rw [proj.read]; rfl
  rw [eq]
  decide +kernel

-- Both values in the third jug state are integers, both even in range
-- after swapping. The new row is well shaped but cannot explain the
-- original core trace. Replay of the modified packet also fails.
def changed := die.rows.set 2 (.struct 0 [.int 3,.int 2])

theorem payload :
    aligned original die.program changed = true ∧
    inspect {die with rows := changed} 0 = some (true,false,1,["State","not_solved"]) ∧
    ∀ ss, sourceRows die.program changed = some ss →
      ¬ Violation.Projects (columns original.state) original.state.name.text
        (coreRows die.program die.rows).reverse ss := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro ss read cross
  obtain ⟨vs,ok⟩ := project (h := original) (p := die.program) (xs := die.rows) (by decide +kernel)
  have eq := (Violation.projectRows ok.each ok.read).unique cross
  have diff : sourceRows die.program die.rows ≠ sourceRows die.program changed := by decide +kernel
  exact diff (ok.read.trans ((congrArg some eq).trans read.symm))

#print axioms declarations
#print axioms indices
#print axioms generated
#print axioms malformed
#print axioms repeated
#print axioms payload
end B1.V1.RowAdapter.Tests
