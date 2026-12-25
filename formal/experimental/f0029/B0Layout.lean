import B0Frame

namespace F0029.B0
open Surface Machine

def Source.fs (s : Source) := s.record.fields.map FieldDecl.name

def layout (s : Source) (ms : List Machine.Function := []) : Layout :=
  {atom := "",variants := [],owner := s.record.name.text,outer := none,tags := [],
   fields := s.fs.map Ident.text,columns := columns s.fs,methods := ms}

variable {g : Graph} {m : String} {s : Source} {rs : List Reference}

theorem Declared.layoutFor (d : Declared g m s rs) (ms) : LayoutFor s.fs (layout s ms) :=
  ⟨rfl,rfl,rfl,by simpa [Source.fs,Function.comp_def] using of_decide_eq_true (Bool.and_eq_true_iff.mp d.fields).2⟩

theorem Declared.positive (d : Declared g m s rs) : s.fs ≠ [] := by
  have h := d.record
  simp [Source.fs] at h ⊢
  exact h.2

theorem Declared.names (d : Declared g m s rs) :
    distinct (["Int","Bool","Nat","Set","Seq","Map","Option","Self"] ++ [s.record.name.text]) = true := by
  have r := d.reserved
  have empty := (legal d.owner).1
  rw [distinct,List.all_append, Bool.and_eq_true_iff, Bool.and_eq_true_iff,decide_eq_true_eq,
    List.nodup_append]
  refine ⟨⟨by decide,by simpa using empty⟩,by decide,by simp,?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst b
  intro e
  subst a
  apply r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha ⊢
  exact ha.elim (fun e => .inr (.inr (.inl e))) fun h =>
    h.elim (fun e => .inr (.inl e)) fun h =>
    h.elim (fun e => .inr (.inr (.inr (.inl e)))) fun h => by
      rcases h with h | h | h | h | h <;> simp [h]

theorem type_bare {x t} (h : namedType x t = true) : bare t = some x := by
  unfold namedType at h
  split at h <;> try contradiction
  simp [bare,eq_of_beq h]

theorem bool_column {l : Layout} (empty : l.ranges = []) {t} (h : namedType "Bool" t = true) :
    column l t = some .bool ∧ storedColumn l t = some .bool := by
  unfold namedType at h
  split at h <;> try contradiction
  simp [storedColumn,column,scalar,bare,eq_of_beq h,empty]

private theorem env_columns {fs : List FieldDecl} {l : Layout} (empty : l.ranges = [])
    (types : ∀ f ∈ fs, namedType "Bool" f.ty = true) :
    (fs.mapM fun f => do
      let t ← need (.column f.name.text) (storedColumn l f.ty)
      return (f.name.text,t)) = .ok (columns (fs.map FieldDecl.name)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨t,ts⟩ := List.forall_mem_cons.mp types
    rw [List.mapM_cons,ih ts,(bool_column empty t).2]
    rfl

set_option maxHeartbeats 1600000 in
theorem Declared.env (d : Declared g m s rs) {a} (h : HeaderFor s rs a) :
    environment a s.file.ast.items s.record = .ok (layout s) := by
  let base : Layout :=
    {atom := "",variants := [],owner := s.record.name.text,
     outer := none,tags := [],fields := s.fs.map Ident.text}
  have cols := env_columns (l := base) rfl d.types
  have t := d.items
  have nonempty := (Bool.and_eq_true_iff.mp d.record).2
  have names := d.names
  have fields := d.fields
  simp [base,Source.fs,Function.comp_def] at cols
  simp only [List.cons_append,List.nil_append] at names
  have nil : distinct [] = true := rfl
  generalize s.file.ast.items = items at t ⊢
  cases t <;> simp [environment,h.domains,h.given,List.forIn_cons,List.forIn_nil,
    nonempty,fields,names,nil,cols,layout,Source.fs,Function.comp_def] <;> rfl

theorem mapM_as {xs : List α} {f : α → Option β} {g : α → β}
    (h : ∀ x ∈ xs, f x = some (g x)) :
    xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨ha,t⟩ := List.forall_mem_cons.mp h
    rw [List.mapM_cons,ha,ih t]
    rfl

theorem Declared.noBounds (d : Declared g m s rs) :
    stateBounds (layout s) s.record.fields = some none := by
  unfold stateBounds
  rw [mapM_as (g := fun _ => none)]
  · have nil (xs : List FieldDecl) :
        ((xs.map fun _ => (none : Option Machine.Term)).filterMap id) = [] := by
      induction xs <;> simp_all
    simp [nil,pack]
  · intro f mem
    have t := d.types f mem
    have : f.name ∈ s.fs := List.mem_map_of_mem mem
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp this
    have proj := project_get s.fs (d.layoutFor []).distinct i (.name "self")
    rw [hi] at proj
    rw [(d.layoutFor []).fields,proj]
    unfold namedType at t
    split at t <;> try contradiction
    rename_i eq
    rw [eq]
    rfl

theorem packed_shape {fs : List Ident} (h : fs ≠ []) :
    pack Shape.pair ((columns fs).map Prod.snd) = some (shape fs.length) := by
  induction fs with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      have step := ih (by simp)
      simp only [columns,List.map_cons] at step ⊢
      rw [pack,step]
      rfl

end F0029.B0
