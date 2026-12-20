import ReadBackObserve

namespace F0029.RustSearch.ReadBack.Views
open Pipeline Pipeline.Lowering SpockIR

variable {p : Packet} (d : Views p)

abbrev Point := Val × SourceSem.Val
def start : Point := (d.a.first,d.a.initial)
def edges (z : Point) := (d.outputs z.1).zip (d.images z.1)

abbrev CoreReach (m : Pipeline.Model) := TypedTLA.Reachable m.Init m.Next

/-- The same position is reached in every presentation. -/
structure Reached (z : Point) : Prop where
  original : SourceSem.Reachable d.a.ctx [d.a.initial] z.2
  ir : IRReach d.a.ir z.1
  projected : TypedTLA.Reachable d.e.core.source.starts d.e.core.source.follows (bk p.program z.1)
  core : CoreReach d.e.core.model (bk p.program z.1)
  production : CoreReach d.prod (bk p.program z.1)

theorem first {b} (init : d.Init) (h : d.AtRow d.a.first d.a.initial b) :
    d.Reached d.start := by
  obtain ⟨_,_,_,st,_⟩ := d.unpack h
  refine ⟨.start List.mem_cons_self, .init d.a.startsIR List.mem_cons_self st,
    .init ?_, .init ?_, .init ?_⟩
  · unfold Machine.Source.starts; rw [(d.initial init).2.2]; exact List.mem_cons_self
  · unfold Model.Init; rw [init.2.2.1]; exact List.mem_cons_self
  · unfold Model.Init; rw [init.2.2.2]; exact List.mem_cons_self

theorem advance {z w : Point} {b} (r : d.Reached z) (h : d.AtRow z.1 z.2 b)
    (edge : w ∈ d.edges z) : d.Reached w := by
  have e : w.1 ∈ d.outputs z.1 ∧ w.2 ∈ d.images z.1 := List.of_mem_zip edge
  have mem : bk p.program w.1 ∈ coreRows p.program (d.outputs z.1) :=
    List.mem_map_of_mem e.1
  obtain ⟨_,run,_,_,inside,_,src,proj,_,core,prod⟩ := d.unpack h
  refine ⟨.step r.original ?_, .step r.ir run e.1 (inside _ e.1),
    .step r.projected (.inl ?_), .step r.core (.inl ?_), .step r.production (.inl ?_)⟩
  · unfold SourceSem.Follows; rw [src]; exact e.2
  · unfold Machine.Source.follows; rw [proj]; exact mem
  · rw [core]; exact mem
  · rw [prod]; exact mem

/-- Structural equality is required here. The IR's ordinary comparison
    ignores nominal tags. -/
scoped instance memPoint (x : Point) (xs : List Point) : Decidable (x ∈ xs) :=
  decidable_of_iff (xs.any (fun y => decide (y = x)) = true) (by simp)

/-- Each row after the first needs an earlier parent in the supplied
    order. No additional search or fixed point is computed. -/
def earlier (seen : List Point) : List Point → Bool
  | [] => true
  | z :: rest =>
    (seen.any fun q => decide (z ∈ d.edges q)) && earlier (z :: seen) rest

theorem earlier_sound (seen rest : List Point)
    (checked : d.earlier seen rest = true)
    (past : ∀ z ∈ seen, d.Reached z ∧ d.AtRow z.1 z.2 true)
    (next : ∀ z ∈ rest, d.AtRow z.1 z.2 true) :
    ∀ z ∈ rest, d.Reached z := by
  induction rest generalizing seen with
  | nil => simp
  | cons z zs ih =>
    simp only [earlier, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨q,mem,edge⟩,tail⟩ := checked
    have got := d.advance (past q mem).1 (past q mem).2 edge
    intro w m
    rcases List.mem_cons.mp m with rfl | m
    · exact got
    · apply ih _ tail _ (fun _ a => next _ (List.mem_cons_of_mem _ a)) _ m
      intro u h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨got,next _ List.mem_cons_self⟩
      · exact past _ h

/-- Both zip projections and the two closure directions are explicit.
    Terminal rows are allowed. Edge lists are never filtered. -/
abbrev Full : Prop :=
  d.pairs.map Prod.fst = raw p.answer ∧
  d.pairs.map Prod.snd = d.a.initial :: d.a.more ∧
  d.start ∈ d.pairs ∧
  ∀ z ∈ d.pairs,
    (d.edges z).map Prod.fst = d.outputs z.1 ∧
    (d.edges z).map Prod.snd = d.images z.1 ∧ ∀ w ∈ d.edges z, w ∈ d.pairs

structure Complete : Prop where
  init : d.Init
  full : d.Full
  agreement : ∀ z ∈ d.pairs, d.AtRow z.1 z.2 true
  reachable : ∀ z ∈ d.pairs, d.Reached z

theorem finish (init : d.Init) (full : d.Full)
    (order : d.earlier [d.start] d.pairs.tail = true)
    (rows : d.pairs.all (fun (x,y) => d.check x y true) = true) :
    d.Complete := by
  have all : ∀ z ∈ d.pairs, d.AtRow z.1 z.2 true :=
    fun z h => (d.check_iff).mp (List.all_eq_true.mp rows z h)
  refine ⟨init,full,all,?_⟩
  have startRow := all _ full.2.2.1
  have startReached := d.first init startRow
  have eq : d.pairs = d.start :: d.pairs.tail := by
    unfold pairs; rw [d.a.answer]; rfl
  intro z m
  rw [eq] at m
  rcases List.mem_cons.mp m with rfl | m
  · exact startReached
  · refine d.earlier_sound _ _ order ?_ (fun q h => all q (List.mem_of_mem_tail h)) _ m
    simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨startReached,startRow⟩

namespace Complete
variable {d : Views p} (c : d.Complete)
include c

theorem source {y} (h : SourceSem.Reachable d.a.ctx [d.a.initial] y) :
    ∃ x, (x,y) ∈ d.pairs := by
  induction h with
  | start mem =>
    cases List.mem_singleton.mp mem
    exact ⟨_,c.full.2.2.1⟩
  | @step v w _ step ih =>
    obtain ⟨u,mem⟩ := ih
    obtain ⟨_,_,_,_,_,_,same,_⟩ := d.unpack (c.agreement _ mem)
    obtain ⟨_,snd,closed⟩ := c.full.2.2.2 _ mem
    unfold SourceSem.Follows at step
    rw [same,← snd] at step
    obtain ⟨⟨x,y⟩,inEdges,rfl⟩ := List.mem_map.mp step
    exact ⟨x,closed _ inEdges⟩

theorem ir {x} (h : IRReach d.a.ir x) :
    ∃ y, (x,y) ∈ d.pairs := by
  induction h with
  | init init mem _ =>
    cases Except.ok.inj (d.a.startsIR.symm.trans init)
    cases List.mem_singleton.mp mem
    exact ⟨_,c.full.2.2.1⟩
  | step _ run edge _ ih =>
    obtain ⟨y,mem⟩ := ih
    obtain ⟨_,same,_⟩ := d.unpack (c.agreement _ mem)
    obtain ⟨fst,_,closed⟩ := c.full.2.2.2 _ mem
    cases Except.ok.inj (same.symm.trans run)
    rw [← fst] at edge
    obtain ⟨⟨x,v⟩,inEdges,rfl⟩ := List.mem_map.mp edge
    exact ⟨v,closed _ inEdges⟩

/-- Cover both core models and the typed source of the projected one,
    including TypedTLA's reflexive step. -/
private theorem erased {I R} {v : TypedTLA.Val} (h : TypedTLA.Reachable I R v)
    (one : ∀ x, I x → x = bk p.program d.a.first)
    (more : ∀ z ∈ d.pairs, ∀ w, R (bk p.program z.1) w →
      w ∈ coreRows p.program (d.outputs z.1)) :
    ∃ z ∈ d.pairs, bk p.program z.1 = v := by
  induction h with
  | init mem => exact ⟨_,c.full.2.2.1,(one _ mem).symm⟩
  | step _ h ih =>
    rcases h with step | rfl
    · obtain ⟨z,mem,rfl⟩ := ih
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (more z mem _ step)
      obtain ⟨fst,_,closed⟩ := c.full.2.2.2 _ mem
      rw [← fst] at hx
      obtain ⟨w,edge,rfl⟩ := List.mem_map.mp hx
      exact ⟨w,closed w edge,rfl⟩
    · exact ih

theorem core {v} (h : CoreReach d.e.core.model v) : ∃ z ∈ d.pairs, bk p.program z.1 = v := by
  apply c.erased h
  · intro x m; unfold Model.Init at m; rw [c.init.2.2.1] at m; exact List.mem_singleton.mp m
  · intro z m w step
    obtain ⟨_,_,_,_,_,_,_,_,_,n,_⟩ := d.unpack (c.agreement z m)
    rwa [n] at step

theorem production {v} (h : CoreReach d.prod v) : ∃ z ∈ d.pairs, bk p.program z.1 = v := by
  apply c.erased h
  · intro x m; unfold Model.Init at m; rw [c.init.2.2.2] at m; exact List.mem_singleton.mp m
  · intro z m w step
    obtain ⟨_,_,_,_,_,_,_,_,_,_,n⟩ := d.unpack (c.agreement z m)
    rwa [n] at step

theorem projected {v} (h : TypedTLA.Reachable d.e.core.source.starts d.e.core.source.follows v) :
    ∃ z ∈ d.pairs, bk p.program z.1 = v := by
  apply c.erased h
  · intro x m
    unfold Machine.Source.starts at m
    rw [(d.initial c.init).2.2] at m
    exact List.mem_singleton.mp m
  · intro z m w step
    obtain ⟨_,_,_,_,_,_,_,n,_⟩ := d.unpack (c.agreement z m)
    unfold Machine.Source.follows at step
    rw [n] at step
    exact step

end Complete

/-- Read the first yielded pair across both action evaluators, the
    typed projection and both translations. A pair of lists with the
    same members in different orders would not suffice. -/
abbrev FirstYield (z w : Point) : Prop :=
  ∃ us vs, d.a.ir.successors z.1 = .ok (w.1 :: us) ∧
    SourceSem.step d.a.ctx z.2 = .done (w.2 :: vs) false ∧
    d.e.core.source.successors (bk p.program z.1) = (coreRows p.program (w.1 :: us),false) ∧
    ∀ m ∈ [d.e.core.model,d.prod], m.evA (Model.env (bk p.program z.1)) m.next =
      (coreRows p.program (w.1 :: us),false)

theorem firstYield {z w : Point} {b} (h : d.AtRow z.1 z.2 b)
    (hd : (d.edges z).head? = some w) : d.FirstYield z w := by
  obtain ⟨_,run,_,_,_,_,_,projected,_,_,_⟩ := d.unpack h
  obtain ⟨_,_,_,_,step,_,_,_,_,_,_,_,_,_,_,c,t⟩ := h
  unfold edges at hd
  cases hu : d.outputs z.1 with
  | nil => rw [hu] at hd; contradiction
  | cons u us =>
    cases hv : d.images z.1 with
    | nil => rw [hv] at hd; simp at hd
    | cons v vs =>
      rw [hu,hv] at hd
      have eq : (u,v) = w := Option.some.inj hd
      have ueq : u = w.1 := congrArg Prod.fst eq
      have veq : v = w.2 := congrArg Prod.snd eq
      rw [ueq] at hu
      rw [veq] at hv
      rw [hu] at run projected
      rw [hv] at step
      refine ⟨us,vs,run,step,projected,?_⟩
      intro m mem
      rw [← hu]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact c.2.2.1
      · exact t.2.2.1

end F0029.RustSearch.ReadBack.Views
