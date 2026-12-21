import B1SetupEval

namespace B1.V1.SetupProof
open Surface F0029 Receiver
open SourceSem (Res typeBound bodyDepth withinType mapM')

variable {h : Header} {ctx : SourceSem.Ctx} {u : Frame.Input}
  {σ : State (columns h.state)}

private theorem literal (a b : Int) (x y : Span)
    (ok : 0 ≤ a ∧ a ≤ b ∧ b ≤ 9223372036854775807) :
    SourceSem.boundOf (.mk (.int a) x) (.mk (.int b) y) true = .ok (a,b) := by
  have fit : ∀ i : Int, a ≤ i → i ≤ b → SourceSem.inRange i = true := by
    intro i lo hi
    simp only [SourceSem.inRange,SourceSem.minI64,SourceSem.maxI64,Bool.and_eq_true]
    constructor <;> apply decide_eq_true <;> omega
  simp only [SourceSem.boundOf,SourceSem.literalInt,fit a (by omega) (by omega),
    fit b (by omega) (by omega),ite_true]
  rfl

private theorem boundedInt (fr : SourceSem.Frame) (a b z : Int) (x y t : Span)
    (ok : 0 ≤ a ∧ a ≤ b ∧ b ≤ 9223372036854775807) :
    let ty := TypeExpr.mk (.range (.mk (.int a) x) (.mk (.int b) y) true) t
    typeBound fr bodyDepth ty = .ok true ∧
      withinType fr ty (.int z) = .ok (decide (a ≤ z ∧ z ≤ b)) := by
  dsimp only
  constructor
  · rw [bodyDepth,typeBound,literal _ _ _ _ ok]; rfl
  · unfold withinType
    dsimp only
    have both : decide (a ≤ z ∧ z ≤ b) = (decide (a ≤ z) && decide (z ≤ b)) := by
      simp
    rw [SourceSem.ofType,SourceSem.ofTypeAt,literal _ _ _ _ ok,both]
    rfl

-- Retain a mark for *every* declaration until after the source zip.
def mark (x : FieldDecl × Nat) := (interval x).isSome

def inspect (fr : SourceSem.Frame) (names : List String) (vs : List SourceSem.Val)
    (x : FieldDecl × Bool) : Res Bool :=
  let (f,b) := x
  if b then match SourceSem.field f.name.text names vs with
    | some v => withinType fr f.ty v
    | none => .gap (.name f.name.text)
  else pure true

private theorem scalar {a b} (s : Same .int a b) : ∃ z, a = .int z := by
  cases s; exact ⟨_,rfl⟩

theorem fieldRead (p : Prepared h ctx u) (same : Receiver.Matches σ)
    (x : FieldDecl × Nat) (m : x ∈ h.state.fields.zipIdx) :
    typeBound ctx.frame bodyDepth x.1.ty = .ok (mark x) ∧
    inspect ctx.frame ((columns h.state).map Column.key) (List.ofFn fun j => (σ j).1)
      (x.1,mark x) = .ok ((interval x).elim true (holds σ)) := by
  obtain ⟨f,j⟩ := x
  obtain ⟨i,eq,atI,d,_⟩ := fieldAt p m
  have found := (Receiver.named p.schema.unique i σ).2.2
  have pair := same i
  rw [atI] at found pair
  change SourceSem.field f.name.text _ _ = some (σ i).1 at found
  cases f with
  | mk name t sp =>
    generalize (make _).kind = k at d pair
    change Direct t k at d
    cases d with
    | flag | int => exact ⟨rfl,rfl⟩
    | range a b x y t ok =>
      obtain ⟨z,val⟩ := scalar pair
      obtain ⟨tag,verdict⟩ := boundedInt ctx.frame a b z x y t ok
      refine ⟨tag,?_⟩
      rw [← eq]
      simp only [inspect,mark,interval,Option.isSome_some,ite_true,found,val]
      simpa [holds,i.isLt,val] using verdict

private theorem sweep {fr : SourceSem.Frame} {names : List String}
    {vs : List SourceSem.Val} {test : Interval → Bool} (xs : List (FieldDecl × Nat))
    (each : ∀ x ∈ xs, typeBound fr bodyDepth x.1.ty = .ok (mark x) ∧
      inspect fr names vs (x.1,mark x) = .ok ((interval x).elim true test)) :
    let fs := xs.map Prod.fst
    let marks := xs.map mark
    let results := xs.map fun x => (interval x).elim true test
    mapM' (fun (d : FieldDecl) => typeBound fr bodyDepth d.ty) fs = .ok marks ∧
    mapM' (inspect fr names vs) (fs.zip marks) = .ok results ∧
    marks.any id = !(xs.filterMap interval).isEmpty ∧
    results.all id = (xs.filterMap interval).all test := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨tags,rows,any,all⟩ := ih (fun y m => each y (List.mem_cons_of_mem _ m))
    obtain ⟨tag,row⟩ := each x (by simp)
    simp only [List.map_cons,List.zip_cons_cons]
    refine ⟨?_,?_,?_,?_⟩
    · rw [mapM',tag,tags]; rfl
    · rw [mapM',row,rows]; rfl
    · rw [List.any_cons,any]
      cases e : interval x <;> simp [mark,e]
    · rw [List.all_cons,all]
      cases e : interval x <;> simp [e]

private theorem toList (vs : List SourceSem.Val) : (SourceSem.Vals.ofList vs).toList = vs := by
  induction vs <;> simp_all [SourceSem.Vals.ofList,SourceSem.Vals.toList]

def verdict (b : Bool) : SourceSem.Pred := .verdict (if b then .holds else .fails)

-- Follow both source traversals, including unbounded fields and failures
-- of the comparisons. No success premise on the generated predicate.
theorem source (p : Prepared h ctx u) (same : Receiver.Matches σ) :
    let rs := intervals h.state
    ctx.frame.bounded = .ok (!rs.isEmpty) ∧
    SourceSem.generated ctx.frame (Receiver.record ctx.frame.state.name.text σ) =
      .ok (if rs.isEmpty then none else some (verdict (rs.all (holds σ)))) := by
  obtain ⟨tags,rows,any,all⟩ := sweep h.state.fields.zipIdx (fieldRead p same)
  rw [List.zipIdx_map_fst] at tags rows
  have fs : ctx.frame.state.fields = h.state.fields := congrArg StructItem.fields p.source
  dsimp only
  constructor
  · unfold SourceSem.Frame.bounded
    rw [fs,tags,← show _ = !(intervals h.state).isEmpty from any]
    rfl
  · unfold SourceSem.generated
    rw [fs,tags]
    unfold Receiver.record
    simp only [bind,SourceSem.Res.bind,toList]
    rw [any,Bool.not_not]
    unfold intervals
    split
    · rfl
    · erw [rows]
      simp only [all]
      rfl

end B1.V1.SetupProof
