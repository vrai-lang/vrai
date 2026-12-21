import B1SetupFields

namespace B1.V1.SetupProof
open Surface F0029 Receiver

variable {g : Graph} {c : Scope.Invocation} {h : Header} {q : Candidate}

private theorem nonempty {x} (ok : B0.identifier x = true) : x.isEmpty = false := by
  cases e : x.isEmpty with
  | false => rfl
  | true => rw [String.isEmpty_iff.mp e] at ok; contradiction

private theorem machineDistinct {xs} (ok : Lex.distinct xs = true) :
    Machine.distinct xs = true := by
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,decide_eq_true (distinct_keys ok)⟩
  intro x hit
  simp [nonempty (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 x hit)]

private theorem fieldKeys {fs : List FieldDecl} {bs}
    (hit : fs.mapM (fun f => do
      return Lex.Binder.mk f.name.text f.name.span (← Lex.column f.ty)) = some bs) :
    bs.map Lex.Binder.name = fs.map (·.name.text) := by
  induction fs generalizing bs with
  | nil => simp_all
  | cons f fs ih =>
    rw [List.mapM_cons] at hit
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,⟨_,_,rfl⟩,_,tail,rfl⟩ := hit
    exact congrArg (_ :: ·) (ih tail)

private theorem functions (xs : List Item) :
    (xs.filterMap fun | .fn f => some f.name.text | _ => none) =
      (globals xs).map (·.name.text) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all [globals]

structure Names (h : Header) : Prop where
  owner : h.state.name.text.isEmpty = false
  fields : Machine.distinct (h.state.fields.map (·.name.text)) = true
  methods : Machine.distinct (h.methods.map (·.name.text)) = true
  functions : Machine.distinct ((globals h.items).map (·.name.text)) = true

theorem namesOf (s : Formed g c h q) : Names h := by
  have run := s.lexical
  unfold Lex.resolveAll at run
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok] at run
  obtain ⟨bs,fields,_,distinct,_,_,_,_,_⟩ := run
  simp only [Bool.and_eq_true,and_assoc] at distinct
  obtain ⟨cols,methods,names,_,_⟩ := distinct
  have keys := machineDistinct cols
  rw [fieldKeys fields] at keys
  have all := machineDistinct names
  erw [functions (schedule h).items, free_order] at all
  simp only [Machine.distinct,List.all_cons,Bool.and_eq_true,Bool.not_eq_true'] at all
  exact ⟨all.1.1,keys,machineDistinct methods,
    Bool.and_eq_true_iff.mpr ⟨all.1.2.2,decide_eq_true s.helpers.1⟩⟩

def records (items : List Item) := items.filterMap fun | .struct r => some r | _ => none
def impls (items : List Item) := items.filterMap fun | .impl i => some i | _ => none

structure Original (h : Header) (i : ImplItem) : Prop where
  allowed : h.items.all Pass.allowedItem = true
  one : records h.items = [h.state]
  impl : impls h.items = [i]
  methods : h.methods = i.items
  checked : (h.state.typeParams.isEmpty && h.state.derived.isEmpty && !h.state.fields.isEmpty &&
    i.ty.text == h.state.name.text && i.typeParams.isEmpty && i.bounds.isEmpty &&
    i.traitPath.isNone && i.traitArgs.isEmpty && i.tyArgs.isEmpty) = true
  different : (h.init != h.next) = true

-- Align only the model frame, before constructing any layout or terms.
structure Aligned (h : Header) (u : Frame.Input) : Prop where
  domains : u.domains = []
  given : u.given = []
  init : u.init.owner.text = h.state.name.text ∧ u.init.member.text = h.init
  next : u.next.owner.text = h.state.name.text ∧ u.next.member.text = h.next

theorem originalOf (s : Formed g c h q) : ∃ i, Original h i := by
  have hit := s.original
  unfold header at hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  split at rest <;> try contradiction
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,ok,tail⟩ := Option.bind_eq_some_iff.mp tail
  split at tail <;> try contradiction
  next st one =>
    split at tail <;> try contradiction
    next i impl =>
      split at tail <;> try contradiction
      simp only [bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok,Option.some.injEq] at tail
      obtain ⟨_,checks,_,_,_,_,_,_,_,_,_,ne,rfl⟩ := tail
      refine ⟨i,(Pass.original s).2,one,impl,rfl,?_,ne⟩
      dsimp only
      simp only [Bool.and_eq_true,and_assoc] at checks ⊢
      obtain ⟨_,tp,ds,fs,own,ip,bs,tr,ta,ty,_,_⟩ := checks
      exact ⟨tp,ds,fs,own,ip,bs,tr,ta,ty⟩

end B1.V1.SetupProof
