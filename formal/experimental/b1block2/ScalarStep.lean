import ScalarCommon

namespace B1.V1
open Surface F0029.B0
open SourceSem (Val Res mapM')

variable {s : Source} {ws : Fields} {ctx : SourceSem.Ctx}
  {xs : Fin s.fs.length → Term s.fs.length}

-- The projection is exactly the declaration-ordered Boolean vector.
theorem flags_exact {fs : List Ident} (nd : (fs.map Ident.text).Nodup)
    (owner : String) (σ : State fs.length) :
    flags fs owner σ =
      .record owner (fs.map Ident.text) (.ofList ((List.ofFn σ).map Val.bool)) := by
  have image : (fs.map Ident.text).map (atName fs σ) = (List.ofFn σ).map Val.bool := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp at hi
      simpa using atIndex nd σ ⟨i,hi⟩
  simp only [flags,image]

private theorem measured {xs : List α} {f : α → Option β} {ys} (ok : xs.mapM f = some ys)
    {a} (mem : a ∈ xs) : (f a).isSome = true := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨v,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp rest
    rcases List.mem_cons.mp mem with rfl | later
    · simp [h]
    · exact ih tail later

private theorem column {w : Ident} {p sp} {t n} (raw : Expr)
    (scan : (measure t (n+1) true true (.mk (.struct p [] ws none) sp)).isSome = true)
    (member : (w,some raw) ∈ ws) :
    (measure t n false true raw).isSome = true := by
  rw [measure] at scan
  obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp scan
  obtain ⟨_,all,_⟩ := Option.bind_eq_some_iff.mp eq
  have hit := measured all member
  obtain ⟨_,good⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨_,rhs,_⟩ := Option.bind_eq_some_iff.mp good
  exact Option.isSome_iff_exists.mpr ⟨_,rhs⟩

private theorem assemble (c : Complete s.fs ws)
    (types : ∀ f ∈ s.record.fields, namedType "Bool" f.ty = true)
    (σ : State s.fs.length) (sp) :
    let v := atName s.fs σ
    SourceSem.assemble ctx s.record.fields ((labels ws).map (fun x => (x,v x))) none sp =
      .ok ((s.fs.map Ident.text).map v) := by
  dsimp only
  simp only [Source.fs,List.map_map,SourceSem.assemble]
  apply mapped
  intro d mem
  have key : d.name.text ∈ labels ws :=
    c.full (List.mem_map.mpr ⟨d.name,List.mem_map_of_mem mem,rfl⟩)
  have hit := (read_image (atName s.fs σ) key).2
  have ty := types d mem
  unfold namedType at ty
  split at ty <;> try contradiction
  erw [hit]
  simp only [Function.comp_apply]
  rename_i _ _ _ eq
  rw [eq]
  rw [SourceSem.narrow,SourceSem.ofType,SourceSem.ofTypeAt,eq_of_beq ty]
  simp only [Source.fs,atName]
  cases position (s.record.fields.map FieldDecl.name) d.name.text <;> rfl

private theorem simultaneous_writes {p sp t n}
    (w : Writes s.fs ws (live s.fs) xs)
    (state : ctx.frame.state = s.record) (nd : (s.fs.map Ident.text).Nodup)
    (room : ∀ i, (xs i).depth 2 ≤ 509)
    (scan : (measure t (n+1) true true (.mk (.struct p [] ws none) sp)).isSome = true)
    (σ : State s.fs.length) :
    let env : SourceSem.Env := ⟨[],some (flags s.fs s.record.name.text σ),[]⟩
    let v := atName s.fs (fun i => eval σ (xs i))
    mapM' (fun (x,e) => do
      match e with
      | some e => pure (x.text,← SourceSem.eval 509 ctx env e)
      | none => pure (x.text,← SourceSem.resolveName ctx env x.text)) ws =
        .ok ((labels ws).map fun x => (x,v x)) := by
  dsimp only
  rw [labels,List.map_map]
  apply mapped
  intro a mem
  obtain ⟨d,hd,eq⟩ := List.mem_map.mp (w.known a mem)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hd
  obtain ⟨k,rhs,find,read⟩ := w.field i
  have same := List.find?_some find
  have key : k.text = (s.fs.get i).text := eq_of_beq same
  have pair := List.mem_of_find?_eq_some find
  have uniq := unique_member (xs := ws) (key := fun x => x.1.text) (complete w).distinct mem pair
    (eq.symm.trans key.symm)
  subst a
  have h := common_of_measure (live_read read) (column rhs scan pair)
  have run := h.eval_at (ctx := ctx) (by rw [state]; rfl) σ s.record.name.text (room i)
  simp only [run,done_bind,Function.comp_apply,key,atIndex nd]
  rfl

-- A full return, in arbitrary constructor order. This compares the
-- actual scalar step to the pointwise definition of B0.advance.
set_option maxHeartbeats 1400000 in
theorem transition {e : Expr} {t n}
    (body : BodyInfo ctx.frame.next .action true s.record.name.text e)
    (assigns : (assignments s.fs s.record.name.text (live s.fs) e).Yields xs)
    (state : ctx.frame.state = s.record)
    (types : ∀ f ∈ s.record.fields, namedType "Bool" f.ty = true)
    (nd : (s.fs.map Ident.text).Nodup) (room : ∀ i, (xs i).depth 2 ≤ 509)
    (scan : (measure t (n+1) true true e).isSome = true)
    (σ : State s.fs.length) :
    SourceSem.step ctx (flags s.fs s.record.name.text σ) =
      .done [flags s.fs s.record.name.text (fun i => eval σ (xs i))] false := by
  obtain ⟨id,p,ws,sp,rfl,owner,w⟩ := writes assigns
  have clean := (complete w).clean owner p
  have written := simultaneous_writes w state nd room scan σ
  have result := assemble (ctx := ctx) (complete w) types (fun i => eval σ (xs i)) sp
  obtain ⟨_,tail⟩ := body.tail
  rw [SourceSem.step,SourceSem.runBody,tail,SourceSem.budget,SourceSem.run]
  simp only [SourceSem.blockParts,SourceSem.runBlockWith]
  rw [SourceSem.run,SourceSem.eval]
  simp only [SourceSem.support,state,clean,Option.bind_none]
  dsimp only at written result
  erw [written,done_bind]
  have base : (pure none : Res (Option Val)) = .ok none := rfl
  rw [base,done_bind]
  erw [result,done_bind]
  simp only [flags,Source.fs,List.map_map,Function.comp_def]
  rfl

end B1.V1
