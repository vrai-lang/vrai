import B0Core

/-! The independent frame reader inspects every method, including bodies
    which no request names. Its fuel counts both the block and the record. -/
namespace F0029.B0
open Surface Rules
open SourceSem (recordGap recordIssue children)
set_option Elab.async false

variable {s : Source} {fs : List Ident} {e : Expr} {st : StructItem} {assign : Fields}

theorem inspection_room {q} (fuel : Within language q) :
    (∀ i, (q.program.next i).depth 2 ≤ 254) ∧
    ∀ p ∈ q.program.predicates, p.body.depth 2 ≤ 255 := by
  constructor
  · intro i
    have room : (q.program.next i).depth 2 + 2 ≤ 256 := by
      apply fuel ⟨.inspection,_,(q.program.fields.get i).span⟩ _ 256 rfl
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,.tail _ (.head _)⟩))
    omega
  · intro p hp
    have room : p.body.depth 2 + 1 ≤ 256 := by
      apply fuel ⟨.inspection,_,p.decl.site⟩ _ 256 rfl
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,hp,.tail _ (.head _)⟩)
    omega

theorem Reads.inspect {w x n} (h : Reads fs w e x) (fuel : x.depth 2 ≤ n) :
    recordGap st n e = none := by
  induction h generalizing n with
  | lit =>
    cases n with
    | zero => simp [Term.depth] at fuel
    | succ => rfl
  | field =>
    simp only [Term.depth] at fuel
    obtain ⟨_,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
    rfl
  | neg _ ih =>
    cases n with
    | zero => simp [Term.depth] at fuel
    | succ n =>
      simp only [Term.depth] at fuel
      simp [recordGap,children,ih (Nat.le_of_succ_le_succ fuel)]
  | conj _ _ l r =>
    cases n with
    | zero => simp [Term.depth] at fuel
    | succ n =>
      simp only [Term.depth] at fuel
      obtain ⟨a,b⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ fuel)
      simp [recordGap,children,l a,r b]

private theorem unchanged {xs : List String} (h : xs.Nodup) : xs.eraseDups = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp h
    rw [List.eraseDups_cons,List.filter_eq_self.mpr _,ih nd]
    intro y mem
    have ne : y ≠ x := fun eq => absent (eq ▸ mem)
    simp [ne]

theorem Writes.valid_record {read xs id p}
    (w : Writes (α := α) s.fs assign read xs)
    (owner : (Ident.text id == s.record.name.text || id.text == "Self") = true) :
    recordIssue s.record ⟨[id],p⟩ assign none = none := by
  have distinct := of_decide_eq_true (Bool.and_eq_true_iff.mp w.distinct).2
  have known : (assign.map (·.1.text)).any (· ∉ s.fs.map Ident.text) = false := by
    apply List.any_eq_false.mpr
    rintro _ mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    simp [w.known a ha]
  have total : (s.fs.map Ident.text).any (· ∉ assign.map (·.1.text)) = false := by
    apply List.any_eq_false.mpr
    rintro _ mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨k,raw,hit,_⟩ := w.field i
    have key := List.find?_some hit
    have mem : (s.fs.get i).text ∈ assign.map (·.1.text) :=
      List.mem_map.mpr ⟨_,List.mem_of_find?_eq_some hit,eq_of_beq key⟩
    simpa using mem
  simp only [Source.fs,List.map_map,Function.comp_def] at known total
  rw [Bool.or_comm] at owner
  simp [recordIssue,owner,unchanged distinct]
  rw [known,total]; rfl

theorem no_hit {f : α → Option β} {xs : List α} (h : ∀ a ∈ xs, f a = none) :
    xs.findSome? f = none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    simp [a,ih b]

theorem Writes.inspect {read xs id p sp}
    (w : Writes (α := α) s.fs assign read xs)
    (owner : (Ident.text id == s.record.name.text || id.text == "Self") = true)
    (ok : ∀ i e, (read e).Yields (xs i) → recordGap s.record 254 e = none) :
    recordGap s.record 255 (.mk (.struct ⟨[id],p⟩ [] assign none) sp) = none := by
  rw [recordGap]
  simp only [w.valid_record owner,Option.map_none,Option.orElse_none,children,
    Option.toList_none,List.append_nil]
  apply no_hit
  intro raw mem
  obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp mem
  obtain ⟨i,t,eq,r⟩ := w.all a ha
  cases Option.some.inj (eq.symm.trans he)
  exact ok i _ r

def natSignature (f : FnItem) : Bool :=
  SourceSem.isNat f.ret ∨ f.params.any fun | .mk _ t _ => SourceSem.isNat t

structure Inspected (s : Source) (f : FnItem) : Prop where
  valid : recordGap s.record 256 (.mk (.block f.body) f.span) = none
  signature : natSignature f = false

theorem BodyInfo.inspected {f k r ret} (h : BodyInfo f k r ret e) (safe : ret ≠ "Nat")
    (tail : recordGap s.record 255 e = none) : Inspected s f := by
  obtain ⟨sp,eq⟩ := h.tail
  refine ⟨?_,?_⟩
  · rw [eq]
    simp [recordGap,children,SourceSem.blockExprs,tail]
  · have t := h.result
    unfold namedType at t
    split at t <;> try contradiction
    rename_i shape
    simp [natSignature,h.args,shape,SourceSem.isNat,eq_of_beq t,safe]

variable {g : Graph} {m : String} {rs : List Reference}

theorem Declared.inspected (d : Declared g m s rs) {p} (h : (program s rs).Yields p)
    (bound : Within language ⟨s,p⟩) : ∀ f ∈ s.methods.items, Inspected s f := by
  simp only [program] at h
  obtain ⟨_,hi,h⟩ := bind_iff.mp h
  obtain ⟨_,init,h⟩ := bind_iff.mp h
  obtain ⟨_,hn,h⟩ := bind_iff.mp h
  obtain ⟨_,step,h⟩ := bind_iff.mp h
  obtain ⟨_,preds,h⟩ := bind_iff.mp h
  obtain ⟨_,_,h⟩ := bind_iff.mp h
  cases pure_iff.mp h
  obtain ⟨stepRoom,predRoom⟩ := inspection_room bound
  have safe : s.record.name.text ≠ "Nat" := fun eq => d.reserved (by simp [eq])
  intro f mem
  have nd := of_decide_eq_true (Bool.and_eq_true_iff.mp d.methods).2
  by_cases i : f.name.text = s.initial.member.text
  · obtain ⟨a,ha,b⟩ := action_info hi
    have hit := List.find?_some ha
    rw [unique_member nd mem (List.mem_of_find?_eq_some ha)
      (i.trans (eq_of_beq hit).symm)]
    obtain ⟨_,_,_,_,rfl,o,ws⟩ := writes init
    refine b.inspected safe (ws.inspect o ?_)
    intro j e he
    obtain ⟨_,rfl⟩ := initial_read he
    rfl
  by_cases n : f.name.text = s.step.member.text
  · obtain ⟨a,ha,b⟩ := action_info hn
    have hit := List.find?_some ha
    rw [unique_member nd mem (List.mem_of_find?_eq_some ha)
      (n.trans (eq_of_beq hit).symm)]
    obtain ⟨_,_,_,_,rfl,o,ws⟩ := writes step
    exact b.inspected safe (ws.inspect o fun j _ he => (live_read he).inspect (stepRoom j))
  obtain ⟨t,ht,pr⟩ := (mapped preds).all f (List.mem_filter.mpr ⟨mem,by simp [i,n]⟩)
  obtain ⟨_,_,b,r⟩ := predicate_read pr
  exact b.inspected (by decide) (r.inspect (predRoom t ht))

run_cmd Induction.audit ``Declared.inspected
#print axioms Declared.inspected

end F0029.B0
