import B0Types

namespace F0029.B0
open Surface Surface.Check Family.Decl Rules
open Pipeline.Surface.Tr.Fragment (Schema RecordScope Header headers headerKey formulaResult fixedWidth)
set_option Elab.async false

variable {g : Graph} {m : String} {s : Source} {rs : List Reference} {p : Program}

def schema (s : Source) : Schema := ⟨s.record.name.text,[],[]⟩
def header (s : Source) (f : FnItem) : Header := (some s.methods.ty,f)
def methodsOf (s : Source) := s.methods.items.map (header s)

theorem Declared.record_scope (d : Declared g m s rs) (plain : Plain g m) (recorder : Bool) :
    RecordScope (schema s) 0 (typeState g s recorder) := by
  have h := (d.type_passes plain recorder).scope
  refine ⟨h.toPlainScope,?_,?_,columnsOf s,rfl⟩
  · simpa [schema] using d.ordinary_owner plain
  · rw [h.names]; simp [schema,namesOf]

theorem Declared.headers (d : Declared g m s rs) :
    s.file.ast.items.flatMap headers = methodsOf s ∧
    s.file.ast.items.all (Methods.simple (schema s)) = true ∧
    ((methodsOf s).map headerKey).Nodup := by
  have t := d.items
  have i := d.impl
  have r := d.record
  simp at i r
  refine ⟨?_,?_,?_⟩
  · generalize s.file.ast.items = xs at t ⊢
    cases t <;> simp [Pipeline.Surface.Tr.Fragment.headers,methodsOf,header]
  · generalize s.file.ast.items = xs at t ⊢
    cases t <;> simp [Methods.simple,schema,i,r]
  · have nd := of_decide_eq_true (Bool.and_eq_true_iff.mp d.methods).2
    have inj : Function.Injective (fun x : String => s.methods.ty.text ++ "::" ++ x) :=
      fun _ _ h => by apply String.ext; simpa using congrArg String.toList h
    simpa [methodsOf,header,headerKey,Function.comp_def,List.Nodup] using
      nd.map (fun x => s.methods.ty.text ++ "::" ++ x) (fun _ _ ne eq => ne (inj eq))

structure Signature (s : Source) (f : FnItem) : Prop where
  mono : f.typeParams = []
  args : f.params = []
  move : f.selfParam.any (·.mode == .borrow) = false
  result : B0.namedType (if f.kind == .action then s.record.name.text else "Bool") f.ret = true

theorem BodyInfo.signature {f recv e}
    (b : BodyInfo f f.kind recv (if f.kind == .action then s.record.name.text else "Bool") e) :
    Signature s f := by
  refine ⟨b.mono,b.args,?_,b.result⟩
  have mode := b.mode
  cases recv <;> cases eq : f.selfParam <;> simp [eq] at mode ⊢
  rename_i sp
  cases e : sp.mode <;> first | rfl | (rw [e] at mode; contradiction)

theorem Declared.signatures (d : Declared g m s rs) (h : (program s rs).Yields p) :
    (∀ f ∈ s.methods.items, Signature s f) ∧ ∃ f ∈ s.methods.items, f.kind = .action := by
  simp only [program] at h
  obtain ⟨ei,hi,h⟩ := bind_iff.mp h
  obtain ⟨_,_,h⟩ := bind_iff.mp h
  obtain ⟨en,hn,h⟩ := bind_iff.mp h
  obtain ⟨_,_,h⟩ := bind_iff.mp h
  obtain ⟨_,preds,_⟩ := bind_iff.mp h
  obtain ⟨a,ha,initial⟩ := action_info hi
  obtain ⟨b,hb,next⟩ := action_info hn
  refine ⟨?_,a,List.mem_of_find?_eq_some ha,initial.kind⟩
  intro f mem
  have nd := of_decide_eq_true (Bool.and_eq_true_iff.mp d.methods).2
  have keyA := List.find?_some ha
  have keyB := List.find?_some hb
  by_cases i : f.name.text = s.initial.member.text
  · rw [unique_member nd mem (List.mem_of_find?_eq_some ha)
        (i.trans (eq_of_beq keyA).symm)]
    apply BodyInfo.signature (recv := false) (e := ei)
    rw [initial.kind]; exact initial
  by_cases n : f.name.text = s.step.member.text
  · rw [unique_member nd mem (List.mem_of_find?_eq_some hb)
        (n.trans (eq_of_beq keyB).symm)]
    apply BodyInfo.signature (recv := true) (e := en)
    rw [next.kind]; exact next
  obtain ⟨_,_,pr⟩ := (mapped preds).all f (List.mem_filter.mpr ⟨mem,by simp [i,n]⟩)
  obtain ⟨_,h⟩ := ensure_bind.mp pr
  obtain ⟨e,body,_⟩ := bind_iff.mp h
  have b := body_info body
  apply BodyInfo.signature (recv := true) (e := e)
  rw [b.kind]; exact b

private theorem width {x : String} (h : fixedWidth x = true) :
    ∃ a b, bvType? x = some (.bv a b) := by
  simp [fixedWidth] at h
  unfold bvType?
  rcases h with ⟨sign,size⟩
  split <;> try split
  all_goals simp_all
  all_goals rcases size with e | e | e | e <;> simp [e]

def compatible (s : Source) (f : FnItem) : Prop :=
  f.kind = .action → fixedWidth s.record.name.text = false

theorem Signature.result_type {st : St} {f : FnItem} (sig : Signature s f)
    (other : s.record.name.text ∉ builtinTypes) (self : s.record.name.text ≠ "Self")
    (a : Family.Decl.Scope (namesOf s) st) :
    formulaResult f.ret = none ∧ ∃ t,
    (withSelfTy (some (.def_ 0)) (Check.ty f.ret)).run st = .ok (t,st) ∧
    ((compatible s f ∧ t = (if f.kind == .action then .def_ 0 else .bool)) ∨
      (¬compatible s f ∧ f.kind = .action ∧ ∃ sign n, t = .bv sign n)) := by
  let inner := {st with selfTy? := some (.def_ 0)}
  have b : Family.Decl.Scope (namesOf s) inner :=
    ⟨⟨a.cur,a.root,a.subs,a.structs,a.types⟩,a.names⟩
  have ret (t) (run : (Check.ty f.ret).run inner = .ok (t,inner)) :
      (withSelfTy (some (.def_ 0)) (Check.ty f.ret)).run st = .ok (t, st) := by
    have caught (k : Check.Diag → Check.M Check.Ty) :
        (tryCatch (Check.ty f.ret) k).run inner = pure (t, inner) := by
      change tryCatch ((Check.ty f.ret).run inner) (fun d => (k d).run inner) = _
      rw [run]; rfl
    simp only [withSelfTy, StateT.run_bind, StateT.run_get, StateT.run_modify,
      StateT.run_pure, pure_bind]
    rw [caught]; rfl
  have h := sig.result
  unfold B0.namedType at h
  split at h <;> try contradiction
  rename_i x p sp te
  have name := eq_of_beq h
  simp [builtinTypes] at other
  cases k : f.kind
  · rw [k] at name
    change x.text = "Bool" at name
    refine ⟨?_,.bool,ret _ (scalar_run b 99997 ?_),Or.inl ⟨by simp [compatible,k],rfl⟩⟩
    · rw [te]; simp [formulaResult,name]
    · rw [te]; simp [scalar,name]
  · rw [k] at name
    change x.text = s.record.name.text at name
    refine ⟨by rw [te]; simp [formulaResult,name,other],?_⟩
    cases w : fixedWidth s.record.name.text
    · refine ⟨.def_ 0,ret _ (scalar_run b 99997 ?_),Or.inl ⟨fun _ => w,rfl⟩⟩
      rw [te]; simp [scalar,name,other,builtinTypes,namesOf,w,self]
    · obtain ⟨sign,n,bv⟩ := width w
      refine ⟨.bv sign n,ret _ ?_,Or.inr ⟨by simp [compatible,k,w],rfl,sign,n,rfl⟩⟩
      rw [te,Check.ty,show checkDepth = 99999 + 1 from rfl,tyAt]
      simp [scopedPath,scopedPath.go,List.head!,StateT.run_bind,b.cur,b.root,b.subs,
        b.structs,b.types,name,self,bv]
      rfl

end F0029.B0
