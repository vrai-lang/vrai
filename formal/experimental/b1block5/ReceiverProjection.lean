import ReceiverState

namespace B1.V1.Receiver
open Surface
open F0029 hiding Term
open Machine (Term Shape Context ValueIn)

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {Γ : Context}
  {Φ : Machine.Signatures} {ρ : TypedTLA.ValEnv} {σ : State cs}

def path (i : Fin cs.length) := B0.selectColumn (.name "self") cs.length i.val

theorem Schema.project (h : Schema cs ctx l) (i : Fin cs.length) :
    Machine.project (cs.get i).key (.name "self") l.fields = some (path i) := by
  let ids := cs.map (fun c => c.decl.name)
  have nd : (ids.map Ident.text).Nodup := by rw [List.map_map]; exact h.unique
  have hit := B0.project_get ids nd ⟨i.val,by simp [ids]⟩ (.name "self")
  rw [h.fields]
  simpa +unfoldPartialApp [path,ids,Column.key,Function.comp_def] using hit

theorem named (nd : (cs.map Column.key).Nodup) (i : Fin cs.length) (σ : State cs) :
    let x := (cs.get i).key
    (cs.map Column.decl).find? (fun d => decide (d.name.text = x)) = some (cs.get i).decl ∧
    (cs.map fun c => (c.key,c.slot)).lookup x = some (cs.get i).slot ∧
    SourceSem.field x (cs.map Column.key) (List.ofFn fun j => (σ j).1) = some (σ i).1 := by
  induction cs with
  | nil => exact Fin.elim0 i
  | cons c cs ih =>
    obtain ⟨outside,rest⟩ := List.nodup_cons.mp nd
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [List.ofFn_succ,SourceSem.field,Column.key]
    · have ne : (cs.get j).key ≠ c.key := by
        intro eq
        apply outside
        rw [← eq]
        exact List.mem_map_of_mem (cs.get_mem j)
      have step := ih rest j (fun k => σ k.succ)
      have diff : c.decl.name.text ≠ (cs.get j).key := Ne.symm ne
      simp only [List.get_eq_getElem] at ne diff
      simpa [List.ofFn_succ,SourceSem.field,List.lookup,ne,diff,
        beq_eq_false_iff_ne.mpr ne] using step

private theorem selfTerm (h : Γ "self" = some (packed cs)) :
    Nonempty (ValueIn Φ Γ (.name "self") (packed cs)) := by
  have boolCase (h : Γ "self" = some .bool) :
      Nonempty (ValueIn Φ Γ (.name "self") .bool) :=
    ⟨.piece (.raw (t := .scalar .bool) (by simp [Machine.other,Raw.path,h,guard,Shape.scalar?])
      rfl (.localVar ⟨"self",default⟩ .bool (by simp [Machine.Site.scope,Context.raw,h,Shape.scalar?])
        (.inl rfl)))⟩
  have intCase (h : Γ "self" = some .int) :
      Nonempty (ValueIn Φ Γ (.name "self") .int) :=
    ⟨.piece (.raw (t := .scalar .int) (by simp [Machine.other,Raw.path,h,guard,Shape.scalar?])
      rfl (.localVar ⟨"self",default⟩ .int (by simp [Machine.Site.scope,Context.raw,h,Shape.scalar?])
        (.inl rfl)))⟩
  match cs with
  | [] => exact boolCase h
  | [c] =>
    change Γ "self" = some c.slot at h
    change Nonempty (ValueIn Φ Γ _ c.slot)
    unfold Column.slot Strict.shapeOf at h ⊢
    cases e : c.kind <;> rw [e] at h <;> first | exact boolCase h | exact intCase h
  | c :: d :: ds =>
    refine ⟨.piece (.ref "self" ?_)⟩
    simp [Machine.other,Raw.path,h,packed,tuple,Shape.scalar?,guard]

private theorem typed (i : Fin cs.length) {root}
    (h : ValueIn Φ Γ root (packed cs)) :
    Nonempty (ValueIn Φ Γ (B0.selectColumn root cs.length i.val) (cs.get i).slot) := by
  induction cs generalizing root with
  | nil => exact Fin.elim0 i
  | cons c cs ih =>
    cases cs with
    | nil => simpa [packed,tuple,B0.selectColumn] using Nonempty.intro h
    | cons d ds =>
      change ValueIn Φ Γ root (.pair c.slot (packed (d :: ds))) at h
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨.left h⟩
      · exact ih j (.right h)

theorem evidence {bs} (h : Scope cs bs Γ) (i : Fin cs.length) :
    Nonempty (ValueIn Φ Γ (path i) (cs.get i).slot) := by
  obtain ⟨v⟩ := selfTerm (Φ := Φ) h.self
  exact typed i v

private theorem follow (i : Fin cs.length) {root : Term} {depth δ}
    (h : root.evalIn depth δ ρ = .ok (value σ)) :
    (B0.selectColumn root cs.length i.val).evalIn depth δ ρ = .ok (σ i).2 := by
  induction cs generalizing root with
  | nil => exact Fin.elim0 i
  | cons c cs ih =>
    cases cs with
    | nil =>
      have eq : i = 0 := by apply Fin.ext; have lim : i.val < 1 := i.isLt; change i.val = 0; omega
      subst i
      simpa [B0.selectColumn,value,tuple,List.ofFn_succ] using h
    | cons d ds =>
      have pair : root.evalIn depth δ ρ = .ok (.pair (σ 0).2
          (value (cs := d :: ds) (fun j => σ j.succ))) := by
        simpa [value,tuple,List.ofFn_succ] using h
      refine Fin.cases ?_ (fun j => ?_) i
      · change (Term.left root).evalIn depth δ ρ = _
        rw [Term.evalIn,pair]
      · apply ih (σ := fun k => σ k.succ) j (root := .right root)
        rw [Term.evalIn,pair]

theorem target {bs s} (h : Rel cs bs ctx l s ρ σ) (i : Fin cs.length) (depth δ) :
    (path i).evalIn depth δ ρ = .ok (σ i).2 :=
  follow i (machine_name h.target depth δ)

end B1.V1.Receiver
