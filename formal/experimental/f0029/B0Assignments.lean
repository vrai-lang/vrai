import B0Layout
import B0Resolve

namespace F0029.B0
open Surface Rules Machine

/-- The resolved record contains exactly the pointwise images of the source
    vector, in declaration order even for a reversed constructor. -/
def Packed {n} (xs : Fin n → Term n) (a : Machine.Term) : Prop :=
  ∃ ts : Fin n → Machine.Term, pack Machine.Term.join (List.ofFn ts) = some a ∧
    ∀ i, Represents (xs i) (ts i)

theorem pack_values {n} {ts : Fin n → Machine.Term} {Γ : Context} {a}
    (packed : pack Machine.Term.join (List.ofFn ts) = some a)
    (typed : ∀ i, Nonempty (Machine.Value Γ (ts i) .bool)) :
    Nonempty (Machine.Value Γ a (shape n)) := by
  induction n generalizing a with
  | zero => simp [pack] at packed
  | succ n ih =>
    cases n with
    | zero =>
      simp [List.ofFn_succ,pack] at packed
      subst a
      exact typed 0
    | succ k =>
      rw [List.ofFn_succ,List.ofFn_succ,pack] at packed
      obtain ⟨t,ht,eq⟩ := Option.bind_eq_some_iff.mp packed
      have step : pack Machine.Term.join (List.ofFn fun i : Fin (k+1) => ts i.succ) = some t := by
        rw [List.ofFn_succ]; exact ht
      cases Option.some.inj eq
      obtain ⟨x⟩ := typed 0
      obtain ⟨y⟩ := ih step (fun i => typed i.succ)
      exact ⟨.join x y⟩

theorem pack_exists {ts : Fin n → Machine.Term} (pos : 0 < n) :
    ∃ a, pack Machine.Term.join (List.ofFn ts) = some a := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero => exact ⟨ts 0,rfl⟩
    | succ k =>
      obtain ⟨a,ha⟩ := ih (ts := fun i => ts i.succ) (Nat.succ_pos k)
      rw [List.ofFn_succ] at ha
      rw [List.ofFn_succ,List.ofFn_succ,pack,ha]
      exact ⟨_,rfl⟩

theorem gatherFields {fs : List Ident} (f : String → Option Machine.Term)
    (ts : Fin fs.length → Machine.Term)
    (get : ∀ i, f (fs.get i).text = some (ts i)) :
    (fs.map Ident.text).mapM f = some (List.ofFn ts) := by
  induction fs with
  | nil => rfl
  | cons a as ih =>
    have h : f a.text = some (ts 0) := get 0
    rw [List.map_cons,List.mapM_cons,h,ih (fun i => ts i.succ) (fun i => get i.succ)]
    rw [List.ofFn_succ]
    rfl

abbrev Fields := List (Ident × Option Expr)

structure Writes (fs : List Ident) (rhsList : Fields) (read : Expr → Rules α)
    (xs : Fin fs.length → α) : Prop where
  distinct : Machine.distinct (rhsList.map (·.1.text)) = true
  known : ∀ k ∈ rhsList, k.1.text ∈ fs.map Ident.text
  field : ∀ i, ∃ k e, rhsList.find? (fun x => x.1.text == (fs.get i).text) = some (k,some e) ∧
    (read e).Yields (xs i)

theorem writes {fs o read e xs} (h : (B0.assignments (α := α) fs o read e).Yields xs) :
    ∃ id p rhsList sp, e = .mk (.struct ⟨[id],p⟩ [] rhsList none) sp ∧
      (id.text == o || id.text == "Self") = true ∧ Writes fs rhsList read xs := by
  unfold B0.assignments at h
  split at h <;> try exact (stop_iff.mp h).elim
  obtain ⟨owner,h⟩ := ensure_bind.mp h
  obtain ⟨⟨⟩,nd,h⟩ := bind_iff.mp h
  obtain ⟨_,known,fields⟩ := bind_iff.mp h
  refine ⟨_,_,_,_,rfl,owner,?_,?_,?_⟩
  · simpa only [List.map_map,Function.comp_def] using (names_ok nd).1
  · intro k hk
    obtain ⟨_,_,check⟩ := (mapped known).all k hk
    exact List.contains_iff_mem.mp (ensured check)
  · intro i
    obtain ⟨⟨k,rhs⟩,key,h⟩ := bind_iff.mp (tabulate_get fields i)
    obtain ⟨val,r,ok⟩ := bind_iff.mp h
    have eq : rhs = some val := demanded r
    subst rhs
    exact ⟨k,val,demanded key,ok⟩

theorem Writes.size {fs rhsList read xs} (w : Writes (α := α) fs rhsList read xs)
    (dist : (fs.map Ident.text).Nodup) : rhsList.length = fs.length := by
  have nd := of_decide_eq_true (Bool.and_eq_true_iff.mp w.distinct).2
  apply Nat.le_antisymm
  · suffices rhsList.map (·.1.text) ⊆ fs.map Ident.text by
      simpa using nd.length_le_of_subset this
    intro k mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    exact w.known _ ha
  · suffices fs.map Ident.text ⊆ rhsList.map (·.1.text) by
      simpa using dist.length_le_of_subset this
    intro k mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨key,e,eq,_⟩ := w.field i
    have found := List.find?_some eq
    exact List.mem_map.mpr ⟨_,List.mem_of_find?_eq_some eq,eq_of_beq found⟩

def resolveField (l : Layout) (recv : Bool) (assign : Fields) (name : String) :
    Option Machine.Term := do
  match assign.find? (·.1.text == name) with
  | some (_,some e) => Machine.expression l recv [] (l.columns.lookup name) e
  | some (id,none) =>
    guard (([] : List String).contains name)
    return .piece (.inline (Raw.path id id.span id.span))
  | none =>
    guard recv
    project name (.name "self") l.fields

/-- Each field gets its own source judgment. Map over the declared names
    once, using the same receiver for every right-hand side. -/
theorem resolve_record {fs : List Ident} {l : Layout} (hl : LayoutFor fs l)
    (pos : fs ≠ []) {recv : Bool} {read : Expr → Rules α} {vals e}
    (h : (B0.assignments fs l.owner read e).Yields vals)
    (xs : Fin fs.length → Term fs.length)
    (resolve : ∀ i raw, (read raw).Yields (vals i) →
      ∃ t, Machine.expression l recv [] (some .bool) raw = some t ∧ Represents (xs i) t) :
    ∃ a, stateValue l recv [] e = some a ∧ Packed xs a ∧
      ∀ hs fuel, walk hs recv (fuel+1) l [] e = some (.give a) := by
  obtain ⟨id,p,assign,sp,rfl,owner,w⟩ := writes h
  have full : completeRecord l id assign.length = true := by
    simp [completeRecord,Layout.ownsRecord,owner,w.size hl.distinct,hl.fields]
  have all : (assign.map (·.1.text)).all l.fields.contains = true := by
    rw [hl.fields,List.all_eq_true]
    intro k hk
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hk
    exact List.contains_iff_mem.mpr (w.known f hf)
  have per (i : Fin fs.length) :
      ∃ t, resolveField l recv assign (fs.get i).text = some t ∧ Represents (xs i) t := by
    obtain ⟨key,raw,eq,hr⟩ := w.field i
    obtain ⟨t,ht,rel⟩ := resolve i raw hr
    have ty := hl.lookup (List.mem_map_of_mem (f := Ident.text) (fs.get_mem i))
    exact ⟨t,by simp only [resolveField,eq,ty,ht],rel⟩
  let ts i := Classical.choose (per i)
  have facts (i) := Classical.choose_spec (per i)
  have values : l.fields.mapM (resolveField l recv assign) = some (List.ofFn ts) := by
    rw [hl.fields]
    exact gatherFields _ ts (fun i => (facts i).1)
  obtain ⟨a,ha⟩ := pack_exists (ts := ts) (List.length_pos_iff.mpr pos)
  have steps : Machine.assignments l recv [] assign = some (.give a) := by
    simp only [Machine.assignments]
    rw [w.distinct,all]
    change (do
      let vals ← l.fields.mapM (resolveField l recv assign)
      return Step.give (← pack Machine.Term.join vals)) = _
    rw [values]
    simp [ha]
  have ok : stateValue l recv [] (.mk (.struct ⟨[id],p⟩ [] assign none) sp) = some a := by
    simp [stateValue,full,guard,steps]
  refine ⟨a,ok,⟨ts,ha,fun i => (facts i).2⟩,?_⟩
  intro hs fuel
  change (stateValue l recv [] (.mk (.struct ⟨[id],p⟩ [] assign none) sp)).bind (fun t => some (Step.give t)) = _
  rw [ok]; rfl

end F0029.B0
