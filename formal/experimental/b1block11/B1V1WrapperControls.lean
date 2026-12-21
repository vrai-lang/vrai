import B1V1Fixtures

namespace B1.V1.Scheduled.Sample
open F0029.RustSearch

-- Read the observation files on every expansion. The strict metadata
-- still comes from fixture. Vary it before quotation, never by editing
-- a previously quoted Lean term. No wire decoding or byte custody here.
private def reread (edit : String) : IO Wrapper := do
  let x ← IO.ofExcept (fixture (← readObservation "die_hard"))
  let w ← IO.ofExcept (propose x.expected x.retained x.packet x.layout)
  match edit with
  | "same" => return w
  | "schema" => return {w with schema := "vrai.rust-search/1"}
  | "issuer" => return {w with issuer := "vrai.b0-source/1"}
  | "capture" => return {w with capture := marker '8'}
  | _ => throw (IO.userError "unknown wrapper control")

elab "quotedRead% " edit:str : term => do
  return Lean.toExpr (← reread edit.getString)

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 90
set_option Elab.async false

def original : Wrapper := quotedRead% "same"
def repeatedRead : Wrapper := quotedRead% "same"
def wrongSchema : Wrapper := quotedRead% "schema"
def wrongIssuer : Wrapper := quotedRead% "issuer"
def wrongCapture : Wrapper := quotedRead% "capture"

private def baseline := (fixture die).toOption.get (by decide +kernel)
private abbrev Pair := Paired baseline.expected baseline.layout original
private def accepted (w : Wrapper) := w.confirms baseline.expected baseline.layout

theorem matching : Pair repeatedRead :=
  ⟨by kernel_rfl,by decide +kernel⟩

theorem fields : original.schema = "vrai.rust-search/3" ∧ original.issuer = contract ∧
    original.capture = marker '7' ∧ original.result = .invariant jug :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

-- Show each mutation changes precisely one field. Comparing the old
-- pair alone would succeed on every one.
theorem edits :
    wrongSchema = {original with schema := "vrai.rust-search/1"} ∧
    wrongIssuer = {original with issuer := "vrai.b0-source/1"} ∧
    wrongCapture = {original with capture := marker '8'} :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

def unchanged (w : Wrapper) :=
  (w.packet,w.result) = (original.packet,original.result)

theorem outerOnly :
    unchanged wrongSchema ∧ unchanged wrongIssuer ∧ unchanged wrongCapture := by
  unfold unchanged
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

-- A different but valid capture digest passes individual validation.
-- Only full typed equality with the first read detects this substitution.
theorem isolated :
    accepted wrongSchema = false ∧ accepted wrongIssuer = false ∧ accepted wrongCapture = true :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem refusedOuter : ¬ Pair wrongSchema ∧ ¬ Pair wrongIssuer ∧ ¬ Pair wrongCapture := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · exact (by decide +kernel : wrongSchema.schema ≠ original.schema)
      (congrArg (·.schema) h.same)
  · exact (by decide +kernel : wrongIssuer.issuer ≠ original.issuer)
      (congrArg (·.issuer) h.same)
  · exact (by decide +kernel : wrongCapture.capture ≠ original.capture)
      (congrArg (·.capture) h.same)

#eval do
  for w in [original,repeatedRead,wrongCapture] do
    let _ ← IO.ofExcept (w.validate baseline.expected baseline.layout)
  for w in [wrongSchema,wrongIssuer] do
    unless (w.validate baseline.expected baseline.layout).toOption.isNone do
      throw (IO.userError "individual validation ignored the outer tag")

#print axioms matching
#print axioms outerOnly
#print axioms refusedOuter
end B1.V1.Scheduled.Sample
