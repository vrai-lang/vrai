import B1SetupBase

namespace B1.V1.SetupProof
open Surface F0029 Receiver

variable {g : Graph} {c : Scope.Invocation} {h : Header} {q : Candidate}
  {ctx : SourceSem.Ctx} {starts : List SourceSem.Val} {u : Frame.Input}

-- Positions count every source column, including the unbounded ones.
structure Interval where
  site : Scope.CheckId
  lo : Int
  hi : Int

def interval (p : FieldDecl × Nat) : Option Interval :=
  match p.1.ty with
  | .mk (.range (.mk (.int lo) _) (.mk (.int hi) _) true) s =>
    some ⟨⟨p.2,p.1.name.text,0,s.lo,s.hi⟩,lo,hi⟩
  | _ => none

def intervals (st : StructItem) := st.fields.zipIdx.filterMap interval

def Interval.term (n : Nat) (r : Interval) : Machine.Term :=
  .member (B0.selectColumn (.name "self") n r.site.field) (.range (.int r.lo) (.int r.hi))

def generated (st : StructItem) :=
  Machine.pack Machine.Term.conj ((intervals st).map (Interval.term st.fields.length))

private def siteAt (p : FieldDecl × Nat) : Option Scope.CheckId :=
  let (f,i) := p
  match f.ty with
  | .mk (.range ..) s => some ⟨i,f.name.text,0,s.lo,s.hi⟩
  | _ => none

private def check (l : Machine.Layout) (f : FieldDecl) : Option (Option Machine.Term) := do
  Machine.invariant l 0 (← Machine.project f.name.text (.name "self") l.fields) f.ty

private theorem gather (l : Machine.Layout) (n : Nat) (xs : List (FieldDecl × Nat))
    (each : ∀ p ∈ xs, check l p.1 = some ((interval p).map (Interval.term n)) ∧
      siteAt p = (interval p).map Interval.site) :
    ∃ ts, (xs.map Prod.fst).mapM (check l) = some ts ∧
      ts.filterMap id = (xs.filterMap interval).map (Interval.term n) ∧
      xs.filterMap siteAt = (xs.filterMap interval).map Interval.site := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨ts,read,terms,sites⟩ := ih (fun p m => each p (List.mem_cons_of_mem _ m))
    obtain ⟨a,b⟩ := each x (by simp)
    refine ⟨(interval x).map (Interval.term n) :: ts,?_,?_,?_⟩
    · simp [List.mapM_cons,a,read]
    · cases v : interval x <;> simp [v,terms]
    · cases v : interval x <;> simp [b,v,sites]

theorem fieldAt (p : Prepared h ctx u) {f : FieldDecl} {j : Nat}
    (m : (f,j) ∈ h.state.fields.zipIdx) :
    ∃ i : Fin (columns h.state).length, i.val = j ∧ (columns h.state).get i = make f ∧
      Direct f.ty (make f).kind ∧
      Machine.project f.name.text (.name "self") (base h.state).fields = some (path i) := by
  have found : h.state.fields[j]? = some f := List.mem_zipIdx_iff_getElem?.mp m
  obtain ⟨inRange,rfl⟩ := List.getElem?_eq_some_iff.mp found
  let i : Fin (columns h.state).length := ⟨j,by simpa [columns] using inRange⟩
  have atI : (columns h.state).get i = make h.state.fields[j] := List.getElem_map _
  have d := p.direct _ (List.get_mem (columns h.state) i)
  have proj := p.schema.project i
  rw [atI] at d proj
  exact ⟨i,rfl,atI,d,proj⟩

theorem bounds (p : Prepared h ctx u) :
    Machine.stateBounds (base h.state) h.state.fields = some (generated h.state) ∧
    frameBounds ctx.frame = (intervals h.state).map Interval.site := by
  have all := gather (base h.state) h.state.fields.length h.state.fields.zipIdx
  have each : ∀ x ∈ h.state.fields.zipIdx,
      check (base h.state) x.1 = some ((interval x).map (Interval.term h.state.fields.length)) ∧
      siteAt x = (interval x).map Interval.site := by
    rintro ⟨f,j⟩ m
    obtain ⟨i,eq,_,d,proj⟩ := fieldAt p m
    unfold check
    dsimp only
    rw [proj,path,eq]
    rw [show (columns h.state).length = h.state.fields.length by simp [columns]]
    cases f with
    | mk name t sp =>
      generalize (make _).kind = k at d
      change Direct t k at d
      cases d <;> exact ⟨rfl,rfl⟩
  obtain ⟨ts,read,terms,sites⟩ := all each
  rw [List.zipIdx_map_fst] at read
  constructor
  · change (do let ts ← h.state.fields.mapM (check (base h.state))
               return Machine.pack Machine.Term.conj (ts.filterMap id)) = _
    rw [read]
    change some (Machine.pack Machine.Term.conj (ts.filterMap id)) = _
    rw [terms]; rfl
  · unfold frameBounds
    rw [p.source]
    exact sites

end B1.V1.SetupProof
