import SpecializationAllocation

namespace Independence.Body
open Surface Cases Source

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option pp.maxSteps 400

def profile (r : Row) (e : Expr) (tree : Sites e) : Profile :=
  { r.profile with fn := item r e, tail := e, sites := tree, body := rfl }

def Good (r : Row) (e : Expr) (tree : Sites e) :=
  ∃ t xs, Valid r e t xs ∧ covers xs tree

variable {r : Row} {e : Expr} {s t : Check.St} {tree : Sites e}

theorem Good.lower (h : Good r e tree) (i : Nat) (recOn : s.record = true)
    (decl : declared r e s) (fresh : emptyAt s r.key) :
    ∃ t, (Body.lower (pending r e i)).run s = .ok (none,t) ∧
      (profile r e tree).Present t ∧ t.pending = s.pending ∧ t.record = true ∧
      ∀ j, r.key ≠ j → Same j t s := by
  obtain ⟨ty,xs,ok,cover⟩ := h
  obtain ⟨sig,src,a,b⟩ := decl
  refine ⟨_,ok.lower _ _ s sig recOn a b,⟨src,sig,?_⟩,rfl,recOn,?_⟩
  · exact cover.recorded r.key (item r e) (state_observe (p := pending r e i) fresh)
  · intro j ne
    have other := run_foreign ne (active s r (pending r e i)) xs
    exact ⟨rfl,rfl,other.types,other.paths,other.wants,rfl⟩

theorem declared.transfer (h : declared r e s) (same : Same r.key t s) :
    declared r e t := ⟨same.sig.trans h.1,same.defn.trans h.2.1,h.2.2⟩

theorem emptyAt.transfer (h : emptyAt s k) (same : Same k t s) : emptyAt t k := by
  intro sp
  simp only [observe,same.types,same.paths,same.wants,same.ordinary]
  exact h sp

theorem resetPending (k : String) (s : Check.St) (ps : List Check.Pending) :
    Same k {s with pending := ps} s :=
  ⟨rfl,rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,rfl⟩

theorem drain {f : Family} {trees : Bool → Sites e} {xs : List Bool}
    (valid : ∀ a, Good (f.row a) e (trees a)) (recOn : s.record = true)
    (fresh : ∀ k, emptyAt s k) (decl : every (fun a => declared (f.row a) e s) xs)
    (order : scheduled f e s xs) :
    match Batch.finish s with
    | .error _ => False
    | .ok t => every (fun a => reads (profile (f.row a) e (trees a)) t) xs := by
  have reset (pending : List Check.Pending) (eq : s.pending = pending) :
      s = {s with pending := pending} := by rw [← eq]
  match xs with
  | [] =>
    rw [reset _ (show s.pending = [] from order),finishZero]
    trivial
  | [a] =>
    rw [scheduled] at order
    rw [every] at decl
    obtain ⟨t,run,h,last,_⟩ :=
      (valid a).lower (s := {s with pending := []}) 0 recOn decl.1 (fresh _)
    rw [reset _ order,finishOne run last]
    exact ⟨⟨h.source,h.signature,h.writes⟩,trivial⟩
  | [a,b] =>
    rw [scheduled] at order
    rw [every,every] at decl
    obtain ⟨t,run,h,rest,on_,other⟩ :=
      (valid a).lower (s := {s with pending := [pending (f.row b) e 1]}) 0 recOn decl.1 (fresh _)
    have eq : Same (f.row b).key {t with pending := []} s :=
      (resetPending _ _ _).trans ((other _ order.2).trans (resetPending _ _ _))
    obtain ⟨u,next,hb,last,_,back⟩ := (valid b).lower (s := {t with pending := []}) 1 on_ (decl.2.1.transfer eq)
      ((fresh _).transfer eq)
    have ha := ((back _ order.2.symm).trans (resetPending _ t [])).symm.present h
    rw [reset _ order.1,finishTwo run rest next last]
    exact ⟨⟨ha.source,ha.signature,ha.writes⟩,⟨hb.source,hb.signature,hb.writes⟩,trivial⟩
  | _ :: _ :: _ :: _ => contradiction

theorem deriveRows {f : Family} {trees : Bool → Sites e}
    (valid : ∀ a, Good (f.row a) e (trees a)) :
    Rows (batch f e) (fun a => profile (f.row a) e (trees a)) targets := by
  apply rowsOfTable
  intro log
  suffices step : ∀ xs, prepared f e log xs →
      row (batch f e) (fun a => profile (f.row a) e (trees a)) targets xs log by
    have p := allocation f e log
    exact ⟨step _ p.1, step _ p.2.1, step _ p.2.2.1, step _ p.2.2.2.1, step _ p.2.2.2.2.1, trivial⟩
  intro xs ready
  cases h : (batch f e).queue xs with
  | error => simp [prepared,h] at ready
  | ok s =>
    simp only [prepared,h] at ready
    obtain ⟨len,trans,on_,ty,res,want,plain,decl,order⟩ := ready
    have fresh (k) : emptyAt {s with typed := log} k := by
      intro sp
      simp [observe,ty,res,want,plain]
    simp only [row,h]
    exact ⟨len,trans,drain valid on_ fresh decl order⟩

end Independence.Body
