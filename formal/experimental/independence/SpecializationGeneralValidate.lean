import SpecializationGeneralAdmission
import Std.Data.String.ToInt

/-! Check a finite source catalog and request vocabulary. The bound key
round trip is proved once for every integer, including negative endpoints. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

namespace Infer

/-- All indices here range over declarations, never over schedules. -/
def owners (c : Catalog) : Bool :=
  (List.range c.count).all fun i =>
    decide ((c.owner i).methods.map Decl.method).Nodup &&
    (List.range c.count).all fun j =>
      ((c.owner i).key != (c.owner j).key || i == j) &&
      implBuiltins.all fun x => (c.owner i).pre ++ x != (c.owner j).key

theorem owners_sound (h : owners c = true) : c.Well := by
  simp only [owners,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at h
  exact ⟨fun i hi j hj eq => ((h i hi).2 j hj).1.resolve_left (fun ne => ne eq),
    fun i hi j hj => ((h i hi).2 j hj).2,fun i hi => (h i hi).1⟩

def endpointOK (b : Endpoint) : Bool :=
  !b.exclusive || boundPred? b.literal == some (b.literal - 1)

theorem endpointOK_sound (h : endpointOK b = true) : b.Valid := by
  refine ⟨?_,Int.toInt?_repr b.number⟩
  intro exc
  simpa [endpointOK,exc] using h

def extraOK : Option Extra → Bool
  | some (.interval _ _ hi) => endpointOK hi
  | _ => true

theorem extraOK_sound {x : Extra} (h : extraOK (some x) = true) : x.Valid := by
  cases x with
  | other => trivial
  | interval lo sp hi =>
    exact ⟨endpointOK_sound (b := lower lo sp) rfl,endpointOK_sound h⟩

def call (c : Catalog) (q : Call) : Bool :=
  decide (q.caller < c.count) && decide (q.target < c.count) &&
    q.extra.isSome == (c.owner q.target).binary && extraOK q.extra &&
    (c.owner q.target).methods.all (method q.arg)

theorem call_sound {c : Catalog} {q : Call} (h : call c q = true) :
    q.Valid c ∧ ∀ f ∈ (c.spec q).owner.methods, Admits (c.spec q) f := by
  simp only [call,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨caller,target⟩,arity⟩,good⟩,methods⟩ := h
  exact ⟨⟨caller,target,arity,fun x e => extraOK_sound (e ▸ good)⟩,
    fun f hf => method_sound (methods f hf)⟩

def apart (r s : Spec) : Bool :=
  r.id == s.id || r.owner.methods.all fun f => s.owner.methods.all fun g =>
    r.key f != s.key g

/-- Admission of a finite vocabulary of calls gives a theorem for all
lists over it, without enumerating permutations or duplicate counts. -/
def accepts (c : Catalog) (qs : List Call) : Bool :=
  owners c && qs.all (call c) &&
    qs.all fun p => qs.all fun q => apart (c.spec p) (c.spec q)

theorem sound {c : Catalog} {qs : List Call} (h : accepts c qs = true) :
    Selectors c (fun q => q ∈ qs) := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,apart,Bool.or_eq_true,
    beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨reg,valid⟩,pairs⟩ := h
  refine ⟨⟨owners_sound reg,fun q hq => (call_sound (valid q hq)).1,?_⟩,
    fun q hq => (call_sound (valid q hq)).2⟩
  intro p hp q hq f hf g hg eq
  exact (pairs p hp q hq).resolve_right fun ne => ne f hf g hg eq

end Infer

end Independence.General
