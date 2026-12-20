import SemChunks
import SemVerdict

/- A position is a membership witness only after comparing the entire
   state at that position. A collision or out-of-range index cannot stand
   for a missing state. The original conjunction still ranges over every row. -/
namespace SourceSem.Chunks
open Surface

def indexedAt (key : Val → Nat) (g : Graph) (m : String) (cover : List Val) : Val → Bool :=
  match load g m with
  | .ready ctx _ => fun v =>
    (successors ctx v).all (fun w => decide (cover[key w]? = some w)) &&
      decide (diagnose ctx v = .ok none)
  | _ => fun _ => false

variable {g : Graph} {m : String} {cover rows : List Val}

theorem checkedRows (key : Val → Nat)
    (h : rows.all (indexedAt key g m cover) = true) :
    rows.all (checkAt g m cover) = true := by
  rw [List.all_eq_true] at h ⊢
  intro v hv
  have e := h v hv
  unfold indexedAt at e
  unfold checkAt
  cases hl : load g m <;> simp only [hl, Bool.false_eq_true, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at e ⊢
  exact ⟨fun w hw => List.mem_of_getElem? (e.1 w hw), e.2⟩

theorem indexedBlock (key : Val → Nat) {start width : Nat}
    (h : ((cover.drop start).take width).all (indexedAt key g m cover) = true) :
    block g m cover start width = true :=
  checkedRows key h

theorem indexedTail (key : Val → Nat) {start : Nat}
    (h : (cover.drop start).all (indexedAt key g m cover) = true) :
    remaining g m cover start = true :=
  checkedRows key h

/-- A separate, linear check for distinctness. A collision makes this
    premise impossible. Closure and successor membership do not rely on it. -/
theorem dense (key : Val → Nat) {n : Nat} (h : cover.map key = List.range n) :
    cover.length = n ∧ cover.Nodup := by
  have nd : (cover.map key).Nodup := h.symm ▸ List.nodup_range
  refine ⟨by simpa using congrArg List.length h, ?_⟩
  exact List.Pairwise.of_map (S := Ne) key (fun _ _ ne eq => ne (congrArg key eq)) nd

/-- `Checks.typeChecks` ordinarily allows the generated slot to be
    absent. A bounded frame rules that alternative out. -/
theorem generated_required {ctx : Ctx} {v : Val} (b : ctx.frame.bounded = .ok true)
    (ok : Checks ctx v) : generated ctx.frame v = .ok (some (.verdict .holds)) := by
  rcases ok.typeChecks with absent | present
  · unfold Frame.bounded at b
    unfold generated at absent
    cases hm : mapM' (fun (d : FieldDecl) => typeBound ctx.frame bodyDepth d.ty)
        ctx.frame.state.fields with
    | fault => simp [hm, Bind.bind, Res.bind] at b
    | gap reason => simp [hm, Bind.bind, Res.bind] at b
    | ok marks =>
      have yes : marks.any id = true := by
        simpa [hm, Bind.bind, Res.bind, Pure.pure] using b
      simp only [hm, Bind.bind, Res.bind, yes, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at absent
      cases v <;> simp only [reduceCtorEq] at absent
      split at absent <;> simp [Pure.pure] at absent
  · exact present

def hasBounds (g : Graph) (m : String) : Bool :=
  match load g m with
  | .ready ctx _ => decide (ctx.frame.bounded = .ok true)
  | _ => false

theorem allChecks (h : checkSafe g m cover = true) (b : hasBounds g m = true)
    {ctx starts} (ready : load g m = .ready ctx starts) :
    Closure ctx starts cover ∧
      ∀ v ∈ cover, Checks ctx v ∧ generated ctx.frame v = .ok (some (.verdict .holds)) := by
  rw [checkSafe, ready] at h
  rw [hasBounds, ready] at b
  have cl := closedSafe_closure h
  refine ⟨cl, fun v hv => ?_⟩
  have ok := clean_checks (cl.clean v hv)
  exact ⟨ok, generated_required (of_decide_eq_true b) ok⟩

end SourceSem.Chunks
