import SpecializationChainRules
import SpecializationGeneral

/-! Plug the extended syntax into the fixed four-signature allocation
proof. The pending queue still contains at most one entry per argument. -/
namespace Independence.Chain
open Surface Body Cases Source

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option cbv.warning false

variable {r : Row} {e : Expr} {tree : Sites e} {s : Check.St}

/-- The expression budget counts the outer function block. The predicted
events must supply the first write at every site read by translation. -/
def Typed (r : Row) (e : Expr) (tree : Sites e) : Prop :=
  ∃ t xs, Types ([] :: scopes r) (checkDepth-1) e r.ret t xs ∧ covers xs tree

attribute [local cbv_opaque] Check.fnBlock run Std.HashMap.get? Check.Opaque.ofType resultState

theorem Typed.lower (h : Typed r e tree) (i : Nat) (on_ : s.record = true)
    (decl : declared r e s) (fresh : emptyAt s r.key) :
    ∃ z, (Body.lower (pending r e i)).run s = .ok (none,z) ∧
      (profile r e tree).Present z ∧ z.pending = s.pending ∧ z.record = true ∧
      ∀ j, r.key ≠ j → Same j z s := by
  obtain ⟨t,xs,ok,cover⟩ := h
  obtain ⟨sig,src,a,b⟩ := decl
  let p := pending r e i
  have fn : Check.fnBlock (.mk [] e default) r.ret =
      Check.block (.mk [] e default) (some r.ret) := by
    generalize hr : r.ret = ty
    have g := hr ▸ r.gr
    cases g <;> rfl
  have body : (Check.fnBlock (.mk [] e default) r.ret).run
      (live r.key (scopes r) (active s r p)) =
      .ok (value t,live r.key (scopes r) (carry (active s r p) (run r.key (active s r p) xs))) := by
    rw [fn,frame]
    exact inBlock (ok.check r.key (by decide) _) default
  refine ⟨resultState s r p xs,?_,⟨src,sig,?_⟩,rfl,on_,?_⟩
  · unfold StateT.run at body
    dsimp only [p,pending] at body ⊢
    have reset : s = {s with record := true} := by rw [← on_]
    rw [reset] at body ⊢
    cbv
    rw [sig]
    cbv
    rw [a,b]
    erw [body]
    rfl
  · exact cover.recorded r.key (item r e) (state_observe (p := p) fresh)
  · intro j ne
    have other := run_foreign ne (active s r p) xs
    exact ⟨rfl,rfl,other.types,other.paths,other.wants,rfl⟩

variable {f : Family} {trees : Bool → Sites e}

private theorem complete (valid : ∀ a, Typed (f.row a) e (trees a))
    (on_ : s.record = true) (fresh : ∀ k, emptyAt s k)
    {xs : List Bool} (decl : every (fun a => declared (f.row a) e s) xs)
    (order : Body.scheduled f e s xs) :
    match Batch.finish s with
    | .error _ => False
    | .ok z => every (fun a => reads (profile (f.row a) e (trees a)) z) xs := by
  have reset (ps : List Check.Pending) (eq : s.pending = ps) :
      s = {s with pending := ps} := by rw [← eq]
  match xs with
  | [] =>
    rw [reset _ order,finishZero]
    trivial
  | [a] =>
    rw [Body.scheduled] at order
    rw [every] at decl
    obtain ⟨_,step,h,last,_⟩ :=
      (valid a).lower (s := {s with pending := []}) 0 on_ decl.1 (fresh _)
    rw [reset _ order,finishOne step last]
    exact ⟨⟨h.source,h.signature,h.writes⟩,trivial⟩
  | [a,b] =>
    rw [Body.scheduled] at order
    rw [every,every] at decl
    obtain ⟨u,first,ha,rest,on',other⟩ :=
      (valid a).lower (s := {s with pending := [pending (f.row b) e 1]}) 0 on_ decl.1 (fresh _)
    have eq : Same (f.row b).key {u with pending := []} s :=
      (resetPending _ _ _).trans ((other _ order.2).trans (resetPending _ _ _))
    obtain ⟨_,second,hb,last,_,back⟩ := (valid b).lower (s := {u with pending := []}) 1
      on' (decl.2.1.transfer eq) ((fresh _).transfer eq)
    have kept := ((back _ order.2.symm).trans (resetPending _ u [])).symm.present ha
    rw [reset _ order.1,finishTwo first rest second last]
    exact ⟨⟨kept.source,kept.signature,kept.writes⟩,⟨hb.source,hb.signature,hb.writes⟩,trivial⟩
  | _ :: _ :: _ :: _ => contradiction

theorem rows (valid : ∀ a, Typed (f.row a) e (trees a)) :
    Rows (batch f e) (fun a => profile (f.row a) e (trees a)) targets := by
  apply rowsOfTable
  intro log
  suffices step : ∀ xs, prepared f e log xs →
      row (batch f e) (fun a => profile (f.row a) e (trees a)) targets xs log by
    have p := allocation f e log
    exact ⟨step _ p.1,step _ p.2.1,step _ p.2.2.1,step _ p.2.2.2.1,step _ p.2.2.2.2.1,trivial⟩
  intro xs ready
  cases h : (batch f e).queue xs with
  | error => simp [prepared,h] at ready
  | ok s =>
    simp only [prepared,h] at ready
    obtain ⟨len,trans,on_,ty,res,want,plain,decl,order⟩ := ready
    have fresh : ∀ k, emptyAt {s with typed := log} k := by
      intro k sp
      simp [observe,ty,res,want,plain]
    rw [row,h]
    exact ⟨len,trans,complete (s := {s with typed := log}) valid on_ fresh decl order⟩

end Independence.Chain
