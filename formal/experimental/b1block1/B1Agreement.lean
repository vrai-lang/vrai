import B1Inventory
import SemOutcome

namespace B1
open Surface SourceSem

-- The scalar frame has only direct range fields, each with one site.
-- Read these from semantic fields, never from the inventory or a verdict.
def frameBounds (fr : Frame) : List Scope.CheckId :=
  fr.state.fields.zipIdx.filterMap fun (f,i) =>
    match f.ty with
    | .mk (.range ..) s => some ⟨i,f.name.text,0,s.lo,s.hi⟩
    | _ => none

def frameSites (fr : Frame) : Option (List Site) :=
  fr.requests.mapM fun (o,f) => site (!(frameBounds fr).isEmpty) fr.state.name.text o f

def Matches (fr : Frame) (l : Layout) : Prop :=
  fr.unit = l.file ∧ fr.assumptions = [] ∧
  fr.requests.map (fun r => Scope.OccId.of r.1) = l.binding.invariants ∧
  frameBounds fr = l.binding.generated ∧
  Scope.DeadlockId.of fr.deadlock = l.binding.deadlock ∧
  frameSites fr = some l.sites

instance (fr l) : Decidable (Matches fr l) := by
  unfold Matches
  have : Decidable (fr.assumptions = []) := decidable_of_iff fr.assumptions.isEmpty
    (by simp)
  infer_instance

-- Cross a proposed map against *both* computations. The original slot
-- and effective-policy comparison remains mandatory.
def agrees (g : Graph) (m : String) (l : Layout) : Bool :=
  ordered l && Outcome.agrees g m l.binding &&
    match load g m with
    | .ready ctx _ => decide (Matches ctx.frame l)
    | _ => false

structure Agreement (g : Graph) (m : String) (l : Layout) : Prop where
  semantic : Outcome.Agrees g m l.binding
  frame : ∃ ctx starts, load g m = .ready ctx starts ∧ Matches ctx.frame l
  enabled : l.binding.deadlock.enabled = true
  slots : l.binding.slots = (if l.binding.generated.isEmpty then [] else [.generated]) ++
    (List.range l.sites.length).map Scope.Slot.request
  positions : ∀ {i r}, l.sites[i]? = some r → atSlot l i r

theorem sound {g m l} (h : agrees g m l = true) : Agreement g m l := by
  simp only [agrees,Bool.and_eq_true] at h
  obtain ⟨⟨ord,old⟩,sem⟩ := h
  have parts := ord
  simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at parts
  refine ⟨Outcome.agrees_sound old,?_,parts.1.2,parts.1.1.2,fun hit => ordered_at ord hit⟩
  split at sem
  · exact ⟨_,_,by assumption,of_decide_eq_true sem⟩
  · contradiction

theorem Agreement.generated {g m l} (a : Agreement g m l) :
    (l.binding.generated = [] ∧ l.delta = 0) ∨
    (l.binding.generated ≠ [] ∧ l.delta = 1 ∧
      l.binding.reads (.predicateFalse 0) = some .generated) := by
  by_cases h : l.binding.generated = []
  · exact .inl ⟨h,by simp [Layout.delta,h]⟩
  · refine .inr ⟨h,by simp [Layout.delta,h],?_⟩
    simp [Scope.Binding.reads,a.slots,h]

theorem Agreement.named {g m l} (a : Agreement g m l) {i r}
    (hit : l.sites[i]? = some r) :
    r.written.index = i ∧
    l.binding.reads (.predicateFalse (l.delta + i)) = some (.invariant r.written) := by
  obtain ⟨h,_,p,_,_,read⟩ := a.positions hit
  exact ⟨h,p ▸ read⟩

def cross (g : Graph) (call : Scope.Invocation) (l : Layout) : Bool :=
  match header g call with
  | none => false
  | some h => decide (h.layout call = some l) && agrees g call.model l

theorem cross_sound {g call l} (ok : cross g call l = true) :
    (∃ h, header g call = some h ∧ h.inv.entries.map Scope.EntryOcc.restore =
      h.selected.entries ∧ h.layout call = some l) ∧ Agreement g call.model l := by
  unfold cross at ok
  split at ok
  · contradiction
  next h eq =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨⟨h,eq,h.restore,of_decide_eq_true a⟩,sound b⟩

theorem cross_unique {g call l k} (a : cross g call l = true) (b : cross g call k = true) :
    l = k := by
  obtain ⟨h,e,_,hl⟩ := (cross_sound a).1
  obtain ⟨t,f,_,tk⟩ := (cross_sound b).1
  cases Option.some.inj (e.symm.trans f)
  exact Option.some.inj (hl.symm.trans tk)

end B1
