import B0BodyExpr

namespace F0029.B0
open Surface Surface.Check
set_option Elab.async false

open Rules
variable {g : Graph} {m : String} {s : Source} {rs : List Reference} {f : FnItem}
  {fs : List Ident} {e : Expr} {assign : Fields} {recv : Bool}

def rhsSites (fields : Fields) := fields.flatMap fun (_,rhs) => rhs.toList.flatMap liveSites
def rhsNeeds (fields : Fields) := fields.flatMap fun (_,rhs) => rhs.toList.flatMap receivers

def needed (f : FnItem) : List Span :=
  match f.body with
  | .mk _ (.mk (.struct _ _ fs _) s) _ => s :: rhsNeeds fs
  | .mk _ e _ => receivers e

theorem BodyInfo.self {k ret} (h : BodyInfo f k recv ret e) : f.selfParam.isSome = recv := by
  have mode := h.mode
  cases recv <;> cases he : f.selfParam <;> first | rfl | rw [he] at mode; contradiction

theorem Reads.sites {w x} (r : Reads fs w e x) {sp} (he : f.body = .mk [] e sp) :
    bodySites f = liveSites e ∧ needed f = receivers e := by
  rw [bodySites,needed,he]; cases r <;> exact ⟨rfl,rfl⟩

theorem predicate_read {p} (h : (predicate fs f).Yields p) :
    f.name = p.decl.name ∧ ∃ e, BodyInfo f .fn true "Bool" e ∧ Reads fs .boolean e p.body := by
  obtain ⟨_,h⟩ := ensure_bind.mp h
  obtain ⟨e,he,h⟩ := bind_iff.mp h
  obtain ⟨⟨_,r⟩,_,h⟩ := bind_iff.mp h
  cases pure_iff.mp h
  exact ⟨rfl,e,body_info he,r⟩

theorem Writes.all {read xs} (h : Writes (α := α) fs assign read xs) :
    ∀ x ∈ assign, ∃ i e, x.2 = some e ∧ (read e).Yields (xs i) := by
  intro x mem
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp (h.known x mem)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
  obtain ⟨k,raw,found,r⟩ := h.field i
  have nd := of_decide_eq_true (Bool.and_eq_true_iff.mp h.distinct).2
  have hit := List.find?_some found
  have same := unique_member nd mem (List.mem_of_find?_eq_some found)
    (eq.symm.trans (eq_of_beq hit).symm)
  exact ⟨i,raw,congrArg Prod.snd same,r⟩

structure Supplied (fs : List Ident) (recv : Bool) (assign : Fields) : Prop where
  distinct : (assign.map (·.1.text)).Nodup
  known : ∀ x ∈ assign, x.1.text ∈ fs.map Ident.text
  total : ∀ x ∈ fs, x.text ∈ assign.map (·.1.text)
  checked : ∀ a ∈ assign, ∃ e x, a.2 = some e ∧ Reads fs .boolean e x ∧
    x.depth 1 ≤ 256 ∧ (receivers e ≠ [] → recv = true)

theorem Writes.supplied {read xs} (h : Writes (α := α) fs assign read xs)
    (value : ∀ i e, (read e).Yields (xs i) → ∃ x, Reads fs .boolean e x ∧
      x.depth 1 ≤ 256 ∧ (receivers e ≠ [] → recv = true)) : Supplied fs recv assign := by
  refine ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h.distinct).2,h.known,?_,?_⟩
  · intro x mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    obtain ⟨k,e,found,_⟩ := h.field i
    have hit := List.find?_some found
    exact List.mem_map.mpr ⟨_,List.mem_of_find?_eq_some found,eq_of_beq hit⟩
  · intro a mem
    obtain ⟨i,e,eq,r⟩ := h.all a mem
    obtain ⟨x,hx⟩ := value i e r
    exact ⟨e,x,eq,hx⟩

inductive Method (s : Source) (f : FnItem) : Prop where
  | pred {e x} : BodyInfo f .fn true "Bool" e → Reads s.fs .boolean e x → x.depth 1 ≤ 256 →
      Method s f
  | act {r id p fields sp} : BodyInfo f .action r s.record.name.text
      (.mk (.struct ⟨[id],p⟩ [] fields none) sp) →
      (id.text == s.record.name.text || id.text == "Self") = true →
      Supplied s.fs r fields → Method s f

theorem initial_read {v} (h : (initialValue e).Yields v) : ∃ p, e = .mk (.bool v) p := by
  unfold initialValue at h
  split at h <;> try exact (stop_iff.mp h).elim
  cases pure_iff.mp h
  exact ⟨_,rfl⟩

theorem Declared.methods_ok (d : Declared g m s rs) {p} (h : (program s rs).Yields p)
    (bound : Within language ⟨s,p⟩) : ∀ f ∈ s.methods.items, Method s f := by
  simp only [program] at h
  obtain ⟨_,hi,h⟩ := bind_iff.mp h
  obtain ⟨_,init,h⟩ := bind_iff.mp h
  obtain ⟨_,hn,h⟩ := bind_iff.mp h
  obtain ⟨_,step,h⟩ := bind_iff.mp h
  obtain ⟨_,preds,h⟩ := bind_iff.mp h
  obtain ⟨_,_,h⟩ := bind_iff.mp h
  cases pure_iff.mp h
  obtain ⟨stepRoom,predRoom⟩ := resolver_room bound
  intro f mem
  have nd := of_decide_eq_true (Bool.and_eq_true_iff.mp d.methods).2
  by_cases i : f.name.text = s.initial.member.text
  · obtain ⟨a,ha,b⟩ := action_info hi
    have hit := List.find?_some ha
    rw [unique_member nd mem (List.mem_of_find?_eq_some ha)
      (i.trans (eq_of_beq hit).symm)]
    obtain ⟨_,_,_,_,rfl,o,ws⟩ := writes init
    refine .act b o (ws.supplied ?_)
    intro j e he
    obtain ⟨_,rfl⟩ := initial_read he
    exact ⟨_,.lit,by simp [Term.depth],fun h => (h rfl).elim⟩
  by_cases n : f.name.text = s.step.member.text
  · obtain ⟨a,ha,b⟩ := action_info hn
    have hit := List.find?_some ha
    rw [unique_member nd mem (List.mem_of_find?_eq_some ha)
      (n.trans (eq_of_beq hit).symm)]
    obtain ⟨_,_,_,_,rfl,o,ws⟩ := writes step
    exact .act b o (ws.supplied fun j _ he => ⟨_,live_read he,stepRoom j,fun _ => rfl⟩)
  obtain ⟨t,ht,pr⟩ := (mapped preds).all f (List.mem_filter.mpr ⟨mem,by simp [i,n]⟩)
  obtain ⟨_,_,b,r⟩ := predicate_read pr
  exact .pred b r (predRoom t ht)

end F0029.B0
