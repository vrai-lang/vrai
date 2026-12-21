import B1V1Wrapper

/- The private matrix already checked the packet and reply against the
   retained route. Read its fixture for quotation. Identity copies, strict
   flags and hashes remain fixture data. There is no live driver here. -/
namespace B1.V1.Scheduled.Matrix
open F0029.RustSearch
open Lean (Json toJson fromJson?)

private def listing (raw : Json) : Except String Listing := do
  let names ← raw.getObjValAs? (List String) "invariant"
  let name ← raw.getObjValAs? String "model"
  unless raw == Json.mkObj [("model",.str name),("invariant",toJson names),
      ("step_property",.arr #[]),("temporal",.arr #[]),("refinement",.arr #[]),
      ("fairness",toJson (0 : Nat))] do throw "unexpected model inventory"
  return ⟨name,names,[],[],[],0⟩

-- The source graph is retained in the packet. No layout, preflight answer
-- or program choice is read from the classifier projection.
def decodeWire (raw : Json) : Except String (Retained × Packet) := do
  let issuer ← raw.getObjValAs? String "contract"
  unless issuer == contract do throw "wrong B1 contract"
  let w : Wire ← fromJson? raw
  unless w.schema == "vrai.rust-search/3" do throw "wrong packet schema"
  unless (toJson w).setObjVal! "contract" (.str issuer) == raw && w.settings == settings do
    throw "fixture shape or settings"
  let g ← Surface.decodeGraph w.graph
  let program ← SpockIR.decodeProgram w.program
  let requests ← w.requests.mapM (request w.requested)
  let actions ← CertifiedRun.declarations w.program "actions"
  let functions ← CertifiedRun.declarations w.program "fns"
  let model ← (← w.program.getObjVal? "model").getObjValAs? CertifiedRun.Site "span"
  let files ← w.program.getObjValAs? (List String) "files"
  let inventory ← (← w.graph.getObjValAs? (List Json) "inventory").mapM listing
  let kept : Retained := ⟨w.schema,issuer,w.capture,vm,files,model,inventory⟩
  let obs : Observation :=
    ⟨w.observed,← fromJson? w.origin,w.mandatory,w.cached,w.unchecked,w.exit⟩
  let answer ← match w.kind,w.exit with
    | "ok",0 => do
      unless w.rows.isEmpty && w.name.isEmpty && w.origin == .null do throw "mixed closure"
      pure (Answer.closure (← CertifiedRun.readRows program raw "cover"))
    | "invariant",12 => do
      unless w.cover.isEmpty && !w.name.isEmpty && !w.rows.isEmpty &&
        w.origin == toJson w.requested do throw "mixed or unbound trace"
      pure (Answer.invariant w.name (← CertifiedRun.readRows program raw "rows"))
    | _,_ => throw "unsupported kind or exit"
  return (kept,⟨w.requested,obs,w.options,g,program,⟨actions,functions⟩,requests,w.distinct,answer⟩)

-- The parent supplies expected separately. Retain the complete input
-- string as well as its decoded projections. Json.parse rejects duplicate
-- keys and trailing data. Neither the layout nor the result comes from JSON.
def read (expected : CertifiedRun.Identity) (raw : String) : Except String WireRead := do
  let (e,p) ← Json.parse raw >>= decodeWire
  let some l := layoutOf p | throw "no source layout"
  return ⟨← propose expected e p l,raw⟩

-- The reader preserves the exact input and checks against the external
-- pin and the derived layout. This does not equate that input with a
-- sealed parent capture.
theorem lossless {expected raw w} (pass : read expected raw = .ok w) :
    w.raw = raw ∧ w.packet.id = expected ∧
    (Json.parse raw >>= decodeWire) = .ok (w.toRetained,w.packet) ∧
    ∃ l, layoutOf w.packet = some l ∧ Components expected w.toRetained w.packet l w.result := by
  unfold read at pass
  cases d : (Json.parse raw >>= decodeWire) with
  | error e => rw [d] at pass; contradiction
  | ok pair =>
    obtain ⟨e,p⟩ := pair
    rw [d] at pass
    cases lay : layoutOf p with
    | none => simp only [lay,Bind.bind,Except.bind] at pass; contradiction
    | some l =>
      cases result : components expected e p l with
      | error msg => simp [lay,propose,result,Bind.bind,Except.bind] at pass
      | ok proof =>
        simp only [lay,propose,result,Bind.bind,Except.bind,Pure.pure,Except.pure,
          Except.ok.injEq] at pass
        subst w
        exact ⟨rfl,proof.property.identity.2.2.1,rfl,l,lay,proof.property⟩

end B1.V1.Scheduled.Matrix

namespace B1.V1.Scheduled

def quoteWrapper (expected : CertifiedRun.Identity) (input : IO String) :
    Lean.Elab.Term.TermElabM Lean.Expr := do
  return Lean.toExpr (← IO.ofExcept (Matrix.read expected (← input)))

end B1.V1.Scheduled
