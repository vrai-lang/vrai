import FamilyRanges

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
set_option Elab.async false

private theorem traverse {α β : Type} (xs : List α) (f : α → Tr.E β) (b : β)
    (h : ∀ a ∈ xs, f a = .ok b) : xs.mapM f = .ok (xs.map (fun _ => b)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,h x (.head _),ih (fun a m => h a (.tail _ m))]
    rfl

private theorem absent {α β : Type} (xs : List α) :
    (xs.map (fun _ => (none : Option β))).filterMap id = [] := by
  induction xs <;> simp_all

variable {cx : Cx} {d u i : Nat} {name : String}

/-- All fields of a struct have layouts and produce no checks. -/
theorem plain_record {fs ts}
    (vis : cx.st.opaqueTys.contains i = false)
    (decl : cx.st.types[i]? = some ⟨name,.struct fs⟩)
    (unit : cx.st.typeUnits[i]? = some u)
    (layout : (fs.map (·.ty)).mapM cx.lay = .ok ts)
    (plain : ∀ c ∈ fs.map (·.ty), NoRange cx u d c) :
    NoRange cx u (d+1) (.def_ i) := by
  intro v
  have all := traverse (fs.map (·.ty)).zipIdx
    (fun x => tyOk cx u d x.1 (fieldS ts x.2 v)) none (by
      intro x mem
      exact plain _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)) _)
  rw [tyOk.eq_def]
  simp only [natNested,vis,decl,unit,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    layout,Bind.bind,Except.bind,all,absent]
  rfl

/-- As above for arbitrary variant payloads, including empty constructors. -/
theorem plain_variant {cs pts}
    (vis : cx.st.opaqueTys.contains i = false)
    (decl : cx.st.types[i]? = some ⟨name,.variant cs⟩)
    (layout : cx.payloadTys (.def_ i) = .ok pts)
    (plain : ∀ k ∈ cs, (∃ ts, k.fields.mapM (fun f => cx.lay f.ty) = .ok ts) ∧
      ∀ f ∈ k.fields, NoRange cx u d f.ty) :
    NoRange cx u (d+1) (.def_ i) := by
  intro v
  let pv := s!"type_ok.p{d}"
  have all := traverse cs (fun k => do
      let ts ← k.fields.mapM (fun f => cx.lay f.ty)
      let checks ← k.fields.zipIdx.mapM fun x =>
        tyOk (Φ := .empty) cx u d x.1.ty (fieldS ts x.2 (fun _ => Tm.var pv))
      pure (checks.filterMap id)) [] (by
    intro k mem
    obtain ⟨⟨ts,lay⟩,h⟩ := plain k mem
    have eq := traverse k.fields.zipIdx (fun x =>
      tyOk (Φ := .empty) cx u d x.1.ty (fieldS ts x.2 (fun _ => Tm.var pv))) none (by
        intro x hx
        exact h _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx)) _)
    simp only [lay,Bind.bind,Except.bind,eq,absent]
    rfl)
  have empty : (cs.map (fun _ => ([] : List (Open .empty .bool)))).all (·.isEmpty) = true := by
    simp
  rw [tyOk.eq_def]
  simp only [Bind.bind,Except.bind,pv] at all
  simp only [show natNested (.def_ i) = false by rfl,vis,decl,Bool.false_eq_true,↓reduceIte,
    layout,Bind.bind,Except.bind,all,empty]
  rfl

run_cmd Induction.audit ``plain_record
run_cmd Induction.audit ``plain_variant
end F0029.Family.Decl
