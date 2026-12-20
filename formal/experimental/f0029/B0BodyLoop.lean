import B0BodyBlock

namespace F0029.B0
open Surface Surface.Check
set_option Elab.async false

open Family.Decl
open Pipeline.Surface.Tr.Fragment (RecordScope owner_type headerKey checkBody run_root
  bodyLoop bodyLoop_nil checkedHeader headers)
variable {g : Graph} {m : String} {s : Source} {rs : List Reference} {p : Program}
  {a b : Marks} {f : FnItem} {st : St}

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Diag β} :
    (Except.ok x >>= k) = k x := rfl

private theorem catch_run {α : Type} {x : Check.M α} {k : Diag → Check.M α} {t : St} :
    (tryCatch x k).run t = tryCatch (x.run t) (fun d => (k d).run t) := rfl

private theorem wrapped (outer : st.within = none) (normal : st.synthetic = false)
    (h : (checkBody 0 f).run (a.put (inside s f st)) = .ok ((),b.put (inside s f st))) :
    (do
      modify fun t => { t with within := some (methodKey s f), synthetic := lawCopy (some s.methods.ty) f }
      withSelfTy (some (.def_ 0)) (withBody (context (namesOf s) 0 (header s f)) (checkBody 0 f))
      modify fun t => { t with within := none, synthetic := false } : Check.M Unit).run (a.put st) =
      .ok ((), b.put st) := by
  simp only [withSelfTy,withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,catch_run]
  unfold inside enterBody methodKey header Marks.put at *
  simp only [Pipeline.Surface.Tr.Fragment.receiver,Option.isSome_some,↓reduceIte] at h
  simp only [h,tryCatch]
  rw [← outer,← normal]
  rfl

/-- The production body pass only needs the already installed signature.
    In particular it does not impose the short-name test of Schema.resolve. -/
private theorem one (scope : RecordScope (schema s) 0 st)
    (name : s.methods.ty.text = s.record.name.text)
    (outer : st.within = none) (normal : st.synthetic = false)
    (args : f.params = [])
    (hit : st.callables.get? (methodKey s f) = some (Methods.callable (namesOf s) 0 f))
    (done : (checkBody 0 f).run (a.put (inside s f st)) = .ok ((),b.put (inside s f st))) :
    (Check.defineCallable (some s.methods.ty) none f).run (a.put st) = .ok ((),b.put st) := by
  let t := a.put st
  have sc : RecordScope (schema s) 0 t :=
    ⟨⟨scope.plain.cur,scope.plain.root,scope.plain.subs,scope.plain.structs,scope.plain.types⟩,
      scope.other,scope.hit,scope.layout⟩
  have key : (callableKey (some s.methods.ty) f).run t = .ok (methodKey s f,t) := by
    simp [callableKey,q,Check.unit,sc.plain.cur,sc.plain.root,methodKey,header,headerKey]; rfl
  have own : (Check.namedType s.methods.ty).run t = .ok (.def_ 0,t) :=
    owner_type t sc.plain _ 0 (by rw [name]; exact sc.hit)
  have calls : t.callables.get? (methodKey s f) = _ := hit
  change (Check.defineCallable _ _ _).run t = _
  rw [← wrapped outer normal done,Check.defineCallable]
  dsimp only
  rw [StateT.run_bind,key,ok_bind,StateT.run_bind,StateT.run_get,pure_bind]
  dsimp only
  rw [calls]
  cases kind : f.kind <;> cases recv : f.selfParam <;>
    simp only [Methods.callable,Methods.parameterTypes,kind,recv,args,StateT.run_bind,pure_bind,
      Option.mapM,StateT.run_map,own,checkBody,context,header] <;> rfl

private theorem walk_one (cur : st.cur = 0)
    (h : (Check.defineCallable (some s.methods.ty) none f).run (a.put st) = .ok ((),b.put st))
    (fs : List FnItem) :
    (bodyLoop ((f :: fs).map (header s)) []).run (a.put st) =
      (bodyLoop (fs.map (header s)) []).run (b.put st) := by
  have run := run_root _ _ _ _ (show (a.put st).cur = 0 from cur)
    (show (b.put st).cur = 0 from cur) h
  have collect : (Check.collect (inUnit 0 (Check.defineCallable (some s.methods.ty) none f))).run
      (a.put st) = .ok (none,b.put st) := by
    simp only [Check.collect,catch_run,StateT.run_bind,run]; rfl
  unfold bodyLoop
  simp only [List.map_cons,checkedHeader,header]
  rw [List.forIn_cons,StateT.run_bind,StateT.run_bind,StateT.run_bind,collect]
  rfl

def Covered (s : Source) (fs : List FnItem) (b : Marks) :=
  ∀ f ∈ fs, ∀ sp ∈ needed f, b.read (methodKey s f) sp = some (.def_ 0)

def blank : Marks := ⟨#[],{},{}⟩

theorem Declared.table_scope (d : Declared g m s rs) (plain : Plain g m) :
    RecordScope (schema s) 0 (tableState g s true) := by
  rw [table_frame]
  have a := d.record_scope plain true
  exact ⟨⟨a.plain.cur,a.plain.root,a.plain.subs,a.plain.structs,a.plain.types⟩,
    a.other,a.hit,a.layout⟩

theorem Declared.visit (d : Declared g m s rs) (plain : Plain g m)
    (h : (program s rs).Yields p) (bound : Within language ⟨s,p⟩)
    (fs : List FnItem) (sub : fs ⊆ s.methods.items) (fr : Clear a (fs.flatMap bodySites)) :
    ∃ b, Keeps (fs.flatMap bodySites) a b ∧ Covered s fs b ∧
      (bodyLoop (fs.map (header s)) []).run (a.put (tableState g s true)) =
        .ok ([],b.put (tableState g s true)) := by
  induction fs generalizing a with
  | nil =>
    refine ⟨a,(Saved.nil a "").toKeeps,by simp [Covered],bodyLoop_nil _ [] ?_⟩
    rw [table_frame]; rfl
  | cons f fs ih =>
    rw [List.flatMap_cons] at fr ⊢
    have mem := sub (show f ∈ f :: fs from .head _)
    obtain ⟨mid,save,done⟩ := (d.methods_ok h bound f mem).check d plain fr.left
    obtain ⟨b,keep,covered,run⟩ := ih (fun _ hx => sub (.tail _ hx)) (save.after fr)
    refine ⟨b,save.toKeeps.seq keep,List.forall_mem_cons.mpr ⟨?_,covered⟩,?_⟩
    · intro sp hp
      rw [keep.read _ _ (fun hx => (List.nodup_append.mp fr.nd).2.2 sp (save.subset hp) sp hx rfl)]
      exact save.hit sp hp
    · have scope := d.table_scope plain
      have name := d.impl
      simp only [Bool.and_eq_true,beq_iff_eq] at name
      have hit := ((d.tables plain h true).installed (header s f) (List.mem_map_of_mem mem)).1
      have check := one scope name.1.1.1.1.1 (by rw [table_frame]; rfl) (by rw [table_frame]; rfl)
        ((d.signatures h).1 f mem).args hit done
      rw [walk_one scope.plain.cur check fs]
      exact run

theorem all_bodies {q : Reading} (plain : Plain g m) (spec : SpecB0 g m q)
    (bound : Within language q) :
    ∃ b, Covered q.source q.source.methods.items b ∧
      defineCallables.run (tableState g q.source true) =
        .ok ([],b.put (tableState g q.source true)) := by
  obtain ⟨rs,decls,h⟩ := spec.1
  have d := declared decls
  have fr : Clear blank (q.source.methods.items.flatMap bodySites) :=
    ⟨(List.pairwise_map.mp (spec.2 _ (.head _))).imp (fun ne eq => ne (congrArg key eq)),
      by simp [blank,Marks.free]⟩
  obtain ⟨b,_,ok,run⟩ := d.visit plain h bound _ (List.Subset.refl _) fr
  have zero : blank.put (tableState g q.source true) = tableState g q.source true := by
    rw [table_frame]; rfl
  rw [zero] at run
  refine ⟨b,ok,?_⟩
  have items : (tableState g q.source true).units[0]!.file.items = q.source.file.ast.items := by
    rw [table_frame]; rfl
  rw [single_loop (d.table_scope plain) (by rw [table_frame]; rfl) (by
    rw [items]
    exact fun i hi => (Methods.simple_item (List.all_eq_true.mp d.headers.2.1 i hi)).1),
    items,d.headers.1]
  exact run

run_cmd Induction.audit ``all_bodies
#print axioms all_bodies

end F0029.B0
