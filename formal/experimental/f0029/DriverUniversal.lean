import FamilyInductionEvidence
import FamilyReaders

namespace F0029.Induction.Run

-- The family builder acts directly on the supplied graph.
theorem inputExact : request = raw := by kernel_rfl
theorem certified : Result target := by
  obtain ⟨c,_,proof⟩ := structuralAnchor
  have same := Option.some.inj (proof.result.checked.symm.trans (Machine.produce_complete target))
  exact same ▸ proof.result

set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

elab "requestedFamily%" : term => do
  return Lean.toExpr (← IO.FS.readFile "family")

def requestedFamily : String := requestedFamily%

-- Compute the production selection once with the label list still open.
theorem productionReady (xs : List _root_.Surface.Ident) :
    Family.Ready (withLabels xs) request.2 := by
  exact ⟨of_decide_eq_true (by kernel_rfl),by kernel_rfl,by kernel_rfl,by kernel_rfl,
    of_decide_eq_true (by kernel_rfl),by kernel_rfl,by kernel_rfl⟩

theorem productionAt (n : Nat) (pos : 0 < n) :
    Family.Agreement (graphAt n) request.2 requestedFamily n
      (instanceAtSize n pos).source.frame.header := by
  refine Family.agree (instanceAtSize n pos).source.frame (productionReady _)
    (by kernel_rfl) ⟨header.carrier,labels n,header.atomSpan⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (exactAt n pos).unconditional
    pos (count n) (names n) ?_
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  have same : Parametric.declarationsIn (graphAt n) =
      Parametric.declarationsIn request.1 := by kernel_rfl
  rw [same]
  exact fresh i

theorem productionAnchor :
    Family.Agreement raw.1 raw.2 requestedFamily header.labels.length
      target.source.frame.header := by
  have h := productionAt header.labels.length (by decide +kernel)
  have eq : (instanceAtSize header.labels.length (by decide +kernel)).source.frame.header =
      target.source.frame.header := by kernel_rfl
  rw [eq,original,inputExact] at h
  exact h

theorem agreedEverySize (n : Nat) (pos : 0 < n) :
    let c := instanceAtSize n pos
    Exact c ∧ StructuralSafety c n ∧
      Family.Agreement (graphAt n) request.2 requestedFamily n c.source.frame.header := by
  obtain ⟨exactness,proof⟩ := structuralEverySize n pos
  exact ⟨exactness,proof,productionAt n pos⟩

theorem reported :
    Family.keys raw.1 raw.2 = some (target.source.frame.header.invs.map Frame.Ref.key) :=
  productionAnchor.keys_eq

#print axioms agreedEverySize
#print axioms certified
run_cmd do
  audit ``inputExact
  audit ``certified
  audit ``agreedEverySize
  audit ``productionAnchor
  audit ``reported
  audit ``structuralEverySize
  audit ``structuralAnchor
  audit ``everySize
  audit ``original
  audit ``fresh
  let some refs := Family.keys raw.1 raw.2 | throwError "production model requests"
  let claim := summary.setObjVal! "invariants" (Lean.toJson refs)
  let claim := claim.setObjVal! "carrier" (.str requestedFamily)
  let claim := claim.setObjVal! "stem" (.str stem)
  IO.FS.writeFile "claim.json" (claim.setObjVal! "anchor" (.num header.labels.length)).compress

end F0029.Induction.Run
