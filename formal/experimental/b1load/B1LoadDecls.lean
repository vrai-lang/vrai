import B1LoadSignatures

namespace B1.V1.LoadProof
open Surface F0029 SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {u : Frame.Input} {f : FnItem}
open SourceSem (itemsRead)

structure Tables (items : List Item) : Prop where
  read : itemsRead items = .ok ()
  variants : (items.filterMap fun
    | .type ⟨n, [], .variant cs, _⟩ => some (n.text, cs.map (·.name.text)) | _ => none) = []
  ctors : (items.filterMap fun
    | .type ⟨n, [], .variant cs, _⟩ => some (n.text, cs) | _ => none) = []
  aliases : (items.filterMap fun
    | .type ⟨n, [], .alias t, _⟩ => some (n.text, t) | _ => none) = []
  consts : (items.filterMap fun | .const k => some k | _ => none) = []
  types : (items.filterMap fun | .const k => some (k.name.text,k.ty) | _ => none) = []
  payloads : ∀ x, _root_.Scope.payloadTypes items x = []

theorem tables (s : Formed g c h q) : Tables h.items := by
  have allowed := (Pass.original s).2
  generalize h.items = items at allowed ⊢
  induction items with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  | cons it items ih =>
    rw [List.all_cons,Bool.and_eq_true] at allowed
    obtain ⟨head,rest⟩ := allowed
    have t := ih rest
    cases it <;> first | contradiction | exact ⟨t.read,t.variants,t.ctors,t.aliases,t.consts,t.types,t.payloads⟩

def stateOf (items : List Item) (name : String) := items.findSome? fun
  | .struct s => if s.name.text = name ∧ s.typeParams = [] then some s else none
  | _ => none

def methodsOf (items : List Item) (name : String) := items.foldr (fun it acc => match it with
  | .impl i => if i.ty.text = name ∧ i.traitPath.isNone ∧ i.typeParams = [] then i.items ++ acc else acc
  | _ => acc) ([] : List FnItem)

private theorem stateList (items : List Item) (name : String) :
    stateOf items name = (records items).findSome? (fun st =>
      if st.name.text = name ∧ st.typeParams = [] then some st else none) := by
  induction items with
  | nil => rfl
  | cons it items ih =>
    cases it <;> first | exact ih | skip
    simp [stateOf,records,List.findSome?_cons] at ih ⊢
    rw [ih]

private theorem methodsList (items : List Item) (name : String) :
    methodsOf items name = (impls items).foldr (fun i acc =>
      if i.ty.text = name ∧ i.traitPath.isNone ∧ i.typeParams = [] then i.items ++ acc else acc) [] := by
  induction items with
  | nil => rfl
  | cons it items ih =>
    cases it <;> first | exact ih | skip
    simp [methodsOf,impls] at ih ⊢
    rw [ih]

theorem declarations (s : Formed g c h q) :
    stateOf h.items h.state.name.text = some h.state ∧
    methodsOf h.items h.state.name.text = h.methods := by
  obtain ⟨i,o⟩ := originalOf s
  have ok := o.checked
  simp only [Bool.and_eq_true,and_assoc,List.isEmpty_iff,beq_iff_eq] at ok
  obtain ⟨st,_,_,name,tp,_,tr,_⟩ := ok
  rw [stateList,methodsList,o.one,o.impl,o.methods]
  simp [st,name,tp,Option.isNone_iff_eq_none.mp tr]

end B1.V1.LoadProof
