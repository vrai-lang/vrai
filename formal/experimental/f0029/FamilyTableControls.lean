import FamilyLinks

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check

def corrupt (t : St) (p : Frame.Ref) (other : String) :=
  {t with resAt := t.resAt.insert (site p) (.fn other)}

def missing (t : St) (p : Frame.Ref) :=
  {t with fnDefs := t.fnDefs.erase (key p)}

theorem mutations {s t h hs} (a : Resolved hs h s t) (p : Frame.Ref) (mem : p ∈ refs h)
    (other : String) (ne : other ≠ key p) :
    linked t p ∧ ¬linked (corrupt t p other) p ∧ ¬linked (missing t p) p ∧
    (Pipeline.Surface.Tr.refFn (missing t p) p.expr).toOption = none := by
  have good := (a.reference p mem).1
  refine ⟨good, ?_, ?_, ?_⟩
  · intro bad
    have hit := bad.1
    simp [corrupt,ne] at hit
  · rintro ⟨_,f,hit⟩
    simp [missing] at hit
  · have hit := good.1
    unfold site at hit
    simp only [Pipeline.Surface.Tr.refFn,Pipeline.Surface.Tr.pathKey,Pipeline.Surface.Tr.refPath,
      Frame.Ref.expr,Bind.bind,Except.bind,pure,Except.pure,missing,hit]
    simp
    rfl

theorem collision (g : Graph) (stem : String) (i : Nat)
    (clash : stem ++ (i+1).repr ∈ Induction.Parametric.declarationsIn g) :
    Induction.Parametric.freshLabels g stem = false := by
  cases eq : Induction.Parametric.freshLabels g stem with
  | false => rfl
  | true => exact False.elim (Induction.Parametric.freshLabel eq i clash)

run_cmd Induction.audit ``mutations
run_cmd Induction.audit ``collision

end F0029.Family.Decl
