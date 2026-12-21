import B1Setup

namespace B1.V1.SetupProof
open Surface F0029 Receiver

variable {h : Header} {ctx : SourceSem.Ctx} {u : Frame.Input}
  {σ : State (columns h.state)} {n : Nat} {δ : Machine.Calls}

-- The reference comparison uses the source component at the original
-- declaration index, independently of the machine term and tuple path.
def holds {cs : Columns} (row : State cs) (r : Interval) : Bool :=
  if atField : r.site.field < cs.length then
    match (row ⟨r.site.field,atField⟩).1 with
    | .int x => decide (r.lo ≤ x ∧ x ≤ r.hi)
    | _ => false
  else false

private theorem position (p : Prepared h ctx u) (r : Interval) (m : r ∈ intervals h.state) :
    ∃ i : Fin (columns h.state).length, r.site.field = i.val ∧
      ((columns h.state).get i).kind = .int ∧ 0 ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ 9223372036854775807 := by
  obtain ⟨⟨f,j⟩,inFields,hit⟩ := List.mem_filterMap.mp m
  obtain ⟨i,eq,atI,d,_⟩ := fieldAt p inFields
  refine ⟨i,?_⟩
  rw [atI]
  cases f with
  | mk name t sp =>
    generalize (make _).kind = k at d ⊢
    change Direct t k at d
    cases d <;> simp only [interval] at hit <;> try contradiction
    next =>
      cases hit
      exact ⟨eq.symm,rfl,by assumption⟩

private theorem intPair {a b} (s : Same .int a b) :
    ∃ x, a = .int x ∧ b = .int x := by
  cases s
  exact ⟨_,rfl,rfl⟩

-- The same interval arithmetic as InductionRules.int_mem_range, without
-- importing that induction pipeline into this setup-only proof.
private theorem mem (i lo hi : Int) :
    TypedTLA.Val.int i ∈ TypedTLA.makeRangeSet lo hi ↔ lo ≤ i ∧ i ≤ hi := by
  unfold TypedTLA.makeRangeSet
  split
  · simp; omega
  rw [TypedTLA.mem_canonSet,List.mem_map]
  simp only [List.mem_range,TypedTLA.Val.int.injEq]
  constructor
  · rintro ⟨j,h,e⟩
    omega
  · intro h
    exact ⟨(i - lo).toNat,by omega,by omega⟩

private theorem literal (z : Int) (fit : 0 ≤ z ∧ z ≤ 9223372036854775807)
    (ρ : TypedTLA.ValEnv) : (Machine.Term.int z).evalIn n δ ρ = .ok (.int z) := by
  change Raw.literal z = _
  exact ite_eq_left (by omega)

theorem member (p : Prepared h ctx u) (same : Receiver.Matches σ)
    (r : Interval) (m : r ∈ intervals h.state) :
    (r.term h.state.fields.length).evalIn n δ (ambient σ) = .ok (.bool (holds σ r)) := by
  obtain ⟨i,eq,k,fit⟩ := position p r m
  have pair := same i
  rw [k] at pair
  obtain ⟨x,left,right⟩ := intPair pair
  have selected := target (p.schema.start p.clean.tags p.clean.constants same) i n δ
  rw [right,path] at selected
  have len : (columns h.state).length = h.state.fields.length := by simp [columns]
  simp only [len] at selected
  rw [Interval.term,Machine.Term.evalIn,eq,selected,Machine.Term.evalIn,
    literal _ (by omega),literal _ (by omega)]
  simp [holds,eq,i.isLt,left,mem]

private theorem combine {rs : List Interval} {t : Machine.Term} {width : Nat}
    {ρ : TypedTLA.ValEnv} {test : Interval → Bool}
    (ok : ∀ r ∈ rs, (r.term width).evalIn n δ ρ = .ok (.bool (test r)))
    (made : Machine.pack Machine.Term.conj (rs.map (Interval.term width)) = some t) :
    t.evalIn n δ ρ = .ok (.bool (rs.all test)) := by
  induction rs generalizing t with
  | nil => contradiction
  | cons x xs ih =>
    have first := ok x (by simp)
    cases xs with
    | nil =>
      change some (x.term width) = some t at made
      cases made
      simpa using first
    | cons y ys =>
      obtain ⟨rest,built⟩ := packedSome (y.term width) (ys.map (Interval.term width))
      have tail := ih (fun r m => ok r (List.mem_cons_of_mem _ m)) built
      rw [List.map_cons,List.map_cons,Machine.pack,built] at made
      change some (.conj (x.term width) rest) = some t at made
      cases made
      rw [Machine.Term.evalIn,first,tail,List.all_cons (a := x)]
      cases test x <;> rfl

theorem evaluate (p : Prepared h ctx u) (same : Receiver.Matches σ) (depth δ) :
    (Machine.stateBounds (base h.state) h.state.fields).map
      (fun ts => ts.map fun t => t.evalIn depth δ (ambient σ)) =
    some (if (intervals h.state).isEmpty then none
      else some (.ok (.bool ((intervals h.state).all (holds σ))))) := by
  rw [(bounds p).1,generated]
  have all := member (n := depth) (δ := δ) p same
  cases eq : intervals h.state with
  | nil => rfl
  | cons r rs =>
    obtain ⟨t,made⟩ := packedSome (r.term h.state.fields.length)
      (rs.map (Interval.term h.state.fields.length))
    rw [List.map_cons,made]
    rw [eq] at all
    exact congrArg (some ∘ some) (combine all made)

#print axioms evaluate
end B1.V1.SetupProof
