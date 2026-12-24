import SpecializationGeneralDerive

/-! Check each translation site against the first event at that span.
Only source parameters, their resolved argument and syntax are supplied. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

namespace Infer
open Independence.Body

def localRead (x : String) : Option Res → Bool
  | some (.local_ y) => x == y
  | _ => false

theorem localRead_sound (e : Option Res) (h : localRead x e = true) :
    e = some (.local_ x) := by
  cases e with
  | none => contradiction
  | some r =>
    cases r <;> simp only [localRead,Bool.false_eq_true] at h
    rw [beq_iff_eq.mp h]

def coversAll (xs : List Event) : {e : Expr} → Sites e → Bool
  | .mk (.path p) sp, .path x t w _ =>
    localRead x (xs.findSome? (pathAt p.span)) &&
      xs.findSome? (typeAt sp) == some t && xs.findSome? (Independence.Body.wantAt sp) == w
  | .mk _ sp, .flag => (xs.findSome? (Independence.Body.wantAt sp)).isNone
  | .mk _ sp, .block b => (xs.findSome? (Independence.Body.wantAt sp)).isNone && coversAll xs b
  | .mk _ sp, .branch t _ c l r =>
    xs.findSome? (typeAt sp) == some t && (xs.findSome? (Independence.Body.wantAt sp)).isNone &&
      coversAll xs c && coversAll xs l && coversAll xs r

theorem coversAll_sound {tree : Sites e} (h : coversAll xs tree = true) : covers xs tree := by
  induction tree with
  | path =>
    simp only [coversAll,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨localRead_sound _ h.1.1,h.1.2,h.2⟩
  | flag => simpa only [coversAll,covers,Option.isNone_iff_eq_none] using h
  | block _ ih =>
    simp only [coversAll,Bool.and_eq_true,Option.isNone_iff_eq_none] at h
    exact ⟨h.1,ih h.2⟩
  | branch _ _ _ _ _ ic il ir =>
    simp only [coversAll,Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq] at h
    exact ⟨h.1.1.1.1,h.1.1.1.2,ic h.1.1.2,il h.1.2,ir h.2⟩

def method (a : Selector.Arg) (f : Decl) : Bool :=
  decide (f.params.map Prod.fst).Nodup && !f.method.startsWith "__law_" &&
  match sites (f.env a) checkDepth a f.tail,
        derive checkDepth [[],bindings a f.params] (checkDepth-1) a f.tail with
  | some tree,some body => coversAll body.events tree
  | _,_ => false

theorem method_sound {r : Spec} {f : Decl} (h : method r.arg f = true) :
    Admits r f := by
  simp only [method,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  obtain ⟨⟨nd,name⟩,ok⟩ := h
  split at ok
  next tree body src _ =>
    exact ⟨tree,src,body.ty,body.events,⟨nd,name,body.sound⟩,coversAll_sound ok⟩
  · contradiction

end Infer

end Independence.General
