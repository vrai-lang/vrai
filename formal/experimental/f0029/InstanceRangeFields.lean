import InstanceRangeAlias

namespace F0029.Instance.Ranges
open _root_.Surface _root_.Surface.Check Family.Decl
open Pipeline.Surface.Tr.Fragment (PlainScope)
set_option maxHeartbeats 300000
set_option Elab.async false

def parse : TypeExpr → Option Literal
  | .mk (.range (.mk (.int lo) l) (.mk (.int hi) h) incl) sp =>
    if incl || boundPred? hi == some (hi - 1) then some ⟨lo,hi,l,h,incl,sp⟩ else none
  | _ => none

theorem parsed {e r} (h : parse e = some r) : e = r.expr ∧ r.valid := by
  unfold parse at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i ok
  cases h
  refine ⟨rfl,?_⟩
  intro no
  simp only at no
  simp [no] at ok
  exact ok

structure Alias where
  name : Ident
  target : Literal

namespace Alias
variable (a : Alias)

def legal := a.name.text ≠ "Self" ∧ a.name.text ∉ builtinTypes ∧ bvType? a.name.text = none

structure Active (s : St) : Prop where
  base : PlainScope s
  write : BoundReady s
  lookup : s.names.get? a.name.text = some (.alias a.target.expr 0)
  cached : s.aliasTys.get? a.name.text = some a.target.type

theorem frame (r : Literal) {s} (p : PlainScope s) :
    PlainScope (r.apply s) ∧ (r.apply s).names = s.names ∧
      (r.apply s).aliasTys = s.aliasTys ∧ (r.apply s).aliasStack = s.aliasStack := by
  cases h : r.inclusive <;>
    simp only [Literal.apply,h,Bool.false_eq_true,↓reduceIte,remember,previous,noteInt,_root_.and_true] <;>
    exact ⟨p.cur,p.root,p.subs,p.structs,p.types⟩

theorem install {s} (base : PlainScope s) (b : BoundReady s)
    (valid : a.target.valid)
    (hit : s.names.get? a.name.text = some (.alias a.target.expr 0))
    (miss : s.aliasTys.get? a.name.text = none) (empty : s.aliasStack = []) :
    let t := a.target.install s a.name.text
    (namedType a.name).run s = .ok (a.target.type,t) ∧ a.Active t := by
  refine ⟨?_,?_⟩
  · unfold namedType
    rw [show checkDepth = 99999+1 by rfl,namedTypeAt]
    simp [q, Check.unit, StateT.run_bind, base.cur, base.root]
    exact a.target.first b valid _ a.name 99993 hit miss empty
  · have memo : (s.aliasTys.insert a.name.text a.target.type).get? a.name.text =
        some a.target.type := by simp
    have ready := a.target.ready b
    obtain ⟨p,names,_,_⟩ := frame a.target base
    refine ⟨⟨p.cur,p.root,p.subs,p.structs,p.types⟩,
      ⟨ready.cur,ready.record,ready.mono,ready.synth,ready.types⟩,?_,memo⟩
    change (a.target.apply s).names.get? a.name.text = _
    rw [names,hit]

theorem read {s} (h : a.Active s) (legal : a.legal)
    (x : Ident) (same : x.text = a.name.text) (p t : Span) (d : Nat) :
    (tyAt (d+3) (.mk (.path ⟨[x],p⟩ []) t)).run s = .ok (a.target.type,s) := by
  have scope := h.base
  have decl : a.name.text ∈ s.names := by
    have hit := h.lookup
    rw [Std.HashMap.get?_eq_getElem?] at hit
    exact (Std.HashMap.getElem?_eq_some_iff.mp hit).1
  have name : (namedTypeAt (d+2) x).run s = .ok (a.target.type,s) := by
    rw [namedTypeAt]
    simp [q,Check.unit,StateT.run_bind,scope.cur,scope.root,same]
    exact a.target.cached _ x d h.lookup h.cached
  rw [tyAt]
  dsimp only
  simp [scopedPath,scopedPath.go,List.head!,StateT.run_bind,scope.cur,scope.root,
    scope.subs,scope.structs,scope.types,same,legal.1,legal.2.2,decl]
  have plain := legal.2.1
  split <;> simp_all [builtinTypes]

end Alias
#print axioms Alias.install
run_cmd Induction.audit ``Alias.install
#print axioms Alias.read
run_cmd Induction.audit ``Alias.read
end F0029.Instance.Ranges
