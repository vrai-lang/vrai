import B0Facts

namespace F0029.B0
open Surface Rules

/-- Exhaustive top-level order, with no restriction on the method list. -/
inductive Items (st : StructItem) (i : ImplItem) (m : ModelItem) : List Item → Prop where
  | sim : Items st i m [.struct st,.impl i,.model m]
  | smi : Items st i m [.struct st,.model m,.impl i]
  | ism : Items st i m [.impl i,.struct st,.model m]
  | ims : Items st i m [.impl i,.model m,.struct st]
  | mis : Items st i m [.model m,.impl i,.struct st]
  | msi : Items st i m [.model m,.struct st,.impl i]

theorem items_of {xs : List Item} (len : xs.length = 3) (hs : .struct s ∈ xs)
    (hi : .impl i ∈ xs) (hm : .model m ∈ xs) : Items s i m xs := by
  match xs with
  | [a,b,c] =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs hi hm
    rcases hs with rfl | rfl | rfl <;> rcases hi with e | e | e <;> cases e <;>
      rcases hm with e | e | e <;> cases e <;> constructor
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at len

structure Declared (g : Graph) (m : String) (s : Source) (rs : List Reference) : Prop where
  files : g.files = [s.file]
  path : s.file.path = g.entry
  items : Items s.record s.methods s.model s.file.ast.items
  selected : s.model.name.text = m
  unbased : s.model.base.isNone = true
  owner : identifier s.record.name.text = true
  reserved : s.record.name.text ∉ ["Self","Bool","Int","Nat","Map","Set","Seq","Option"]
  record : (s.record.typeParams.isEmpty && s.record.derived.isEmpty && !s.record.fields.isEmpty) = true
  fields : Machine.distinct (s.record.fields.map (·.name.text)) = true
  types : ∀ f ∈ s.record.fields, namedType "Bool" f.ty = true
  impl : (s.methods.ty.text == s.record.name.text && s.methods.typeParams.isEmpty &&
    s.methods.bounds.isEmpty && s.methods.traitPath.isNone && s.methods.traitArgs.isEmpty &&
    s.methods.tyArgs.isEmpty) = true
  methods : Machine.distinct (s.methods.items.map (·.name.text)) = true
  legalMethods : ∀ f ∈ s.methods.items, identifier f.name.text = true
  config : (settings s.record.name.text s.model).Yields ⟨s.initial,s.step,rs⟩

private theorem picked {xs : List Item} {f : Item → Option α} (h : xs.filterMap f = [x]) :
    ∃ a ∈ xs, f a = some x :=
  List.mem_filterMap.mp (by rw [h]; exact List.mem_cons_self ..)

theorem declared {g m s rs} (h : (declarations g m).Yields (s,rs)) : Declared g m s rs := by
  unfold declarations at h
  split at h <;> try exact (stop_iff.mp h).elim
  rename_i file files
  simp only [ensure_bind] at h
  obtain ⟨path,len,h⟩ := h
  split at h <;> try exact (stop_iff.mp h).elim
  rename_i st hs
  split at h <;> try exact (stop_iff.mp h).elim
  rename_i impl hi
  split at h <;> try exact (stop_iff.mp h).elim
  rename_i model hm
  rw [ensure_bind] at h
  obtain ⟨sel,h⟩ := h
  obtain ⟨ub,h⟩ := ensure_bind.mp h
  obtain ⟨⟨⟩,names,h⟩ := bind_iff.mp h
  obtain ⟨reserved,h⟩ := ensure_bind.mp h
  obtain ⟨record,h⟩ := ensure_bind.mp h
  obtain ⟨⟨⟩,fields,h⟩ := bind_iff.mp h
  obtain ⟨_,types,h⟩ := bind_iff.mp h
  obtain ⟨im,h⟩ := ensure_bind.mp h
  obtain ⟨⟨⟩,methods,h⟩ := bind_iff.mp h
  obtain ⟨⟨init,step,refs⟩,config,h⟩ := bind_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pure_iff.mp h)
  have items : Items st impl model file.ast.items := by
    apply items_of (eq_of_beq len)
    · obtain ⟨it,mem,eq⟩ := picked hs
      cases it <;> cases eq; exact mem
    · obtain ⟨it,mem,eq⟩ := picked hi
      cases it <;> cases eq; exact mem
    · obtain ⟨it,mem,eq⟩ := picked hm
      cases it <;> cases eq; exact mem
  refine ⟨files,eq_of_beq (Bool.and_eq_true_iff.mp path).2,items,
    eq_of_beq (Bool.and_eq_true_iff.mp sel).2,ub,(names_ok names).2 _ (List.mem_cons_self ..) |>.1,
    ?_,record,?_,?_,im,?_,?_,config⟩
  · simpa using reserved
  · simpa only [List.map_map,Function.comp_def] using (names_ok fields).1
  · intro f mem
    obtain ⟨_,_,ok⟩ := (mapped types).all f mem
    exact ensured ok
  · simpa only [List.map_map,Function.comp_def] using (names_ok methods).1
  · intro f mem
    exact ((names_ok methods).2 _ (List.mem_map_of_mem mem)).1

end F0029.B0
