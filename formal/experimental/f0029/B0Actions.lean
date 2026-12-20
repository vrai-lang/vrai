import B0Assignments

namespace F0029.B0
open Surface Rules Machine

structure BodyInfo (f : FnItem) (k : FnKind) (recv : Bool) (ret : String) (e : Expr) : Prop where
  kind : f.kind = k
  mode : (if recv then f.selfParam.map (·.mode) == some .move else f.selfParam.isNone) = true
  ordinary : f.isSpec = false
  args : f.params = []
  mono : f.typeParams = []
  result : namedType ret f.ret = true
  tail : ∃ sp, f.body = .mk [] e sp

theorem kind_eq {a b : FnKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem body_info {f k recv ret e} (h : (body f k recv ret).Yields e) :
    BodyInfo f k recv ret e := by
  simp only [body] at h
  obtain ⟨sig,h⟩ := ensure_bind.mp h
  split at h <;> try exact (stop_iff.mp h).elim
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff] at sig
  obtain ⟨⟨⟨⟨⟨k,m⟩,o⟩,a⟩,t⟩,r⟩ := sig
  cases pure_iff.mp h
  have keq := kind_eq k
  exact ⟨keq,m,o,a,t,r,_,by assumption⟩

theorem unique_member {xs : List α} {key : α → String}
    (nd : (xs.map key).Nodup) {a b} (ha : a ∈ xs) (hb : b ∈ xs) (eq : key a = key b) :
    a = b := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hb
  have ij : i = j := Fin.ext (nd.eq_of_getElem_eq (i := i.val) (j := j.val)
    (by simp) (by simp) (by simpa using eq))
  rw [ij]

variable {g : Graph} {m : String} {s : Source} {rs : List Reference}
  {r : Reference} {recv : Bool} {e : Expr}

theorem action_info (h : (action s r recv).Yields e) :
    ∃ f, s.methods.items.find? (·.name.text == r.member.text) = some f ∧
      BodyInfo f .action recv s.record.name.text e := by
  obtain ⟨f,hf,h⟩ := bind_iff.mp h
  exact ⟨f,demanded hf,body_info h⟩

theorem action_kind (d : Declared g m s rs) (h : (action s r recv).Yields e)
    {f : FnItem} (mem : f ∈ s.methods.items) (eq : f.name.text = r.member.text) :
    f.kind = .action := by
  obtain ⟨fn,found,b⟩ := action_info h
  have nd := of_decide_eq_true (Bool.and_eq_true_iff.mp d.methods).2
  have key := List.find?_some found
  rw [unique_member nd mem (List.mem_of_find?_eq_some found)
    (eq.trans (eq_of_beq key).symm)]
  exact b.kind

def readAction (s : Source) (ms : List Machine.Function) (x : String) (recv : Bool) :
    Option Step := do
  let f ← s.methods.items.find? (·.name.text == x)
  guard f.params.isEmpty
  return (← runBlock (layout s ms) [] recv s.record.name.text f).body

theorem run_action (h : (action s r recv).Yields e) {ms a}
    (resolved : ∀ hs fuel, walk hs recv (fuel+1) (layout s ms) [] e = some (.give a)) :
    readAction s ms r.member.text recv = some (.give a) := by
  obtain ⟨f,found,b⟩ := action_info h
  obtain ⟨sp,block⟩ := b.tail
  have args : parameters (layout s ms) [] = some [] := rfl
  have valid : (FnKind.action == FnKind.action) = true := rfl
  have mode := b.mode
  simp at mode
  have step : walk [] recv 128 ((layout s ms).scope [] []) [] e = some (.give a) :=
    resolved [] 127
  simp [readAction,found,runBlock,b.kind,type_bare b.result,b.mono,b.ordinary,mode,step,
    b.args,block,guard,args,valid,statements]

def live (fs : List Ident) (e : Expr) : Rules (Term fs.length) := do
  return (← B0.expression fs .boolean e).val

theorem live_read {fs e x} (h : (live fs e).Yields x) : Reads fs .boolean e x := by
  obtain ⟨⟨v,hv⟩,_,h⟩ := bind_iff.mp h
  cases pure_iff.mp h
  exact hv

theorem initial_action (d : Declared g m s rs) (ms) (h : (action s s.initial false).Yields e)
    {bs} (init : (B0.assignments s.fs s.record.name.text initialValue e).Yields bs) :
    ∃ a, readAction s ms s.initial.member.text false = some (.give a) ∧
      Packed (fun i => .lit (bs i)) a := by
  have lit (i) (raw) (read : (initialValue raw).Yields (bs i)) :
      ∃ t, Machine.expression (layout s ms) false [] (some .bool) raw = some t ∧
        Represents (n := s.fs.length) (.lit (bs i)) t := by
    unfold initialValue at read
    split at read <;> try exact (stop_iff.mp read).elim
    rename_i b sp
    have eq : b = bs i := pure_iff.mp read
    rw [← eq]
    exact ⟨_,rfl,.lit sp⟩
  obtain ⟨a,_,rel,ok⟩ := resolve_record (d.layoutFor ms) d.positive init
    (fun i => .lit (bs i)) lit
  exact ⟨a,run_action h ok,rel⟩

theorem step_action (d : Declared g m s rs) (ms) (h : (action s s.step true).Yields e)
    {xs} (step : (B0.assignments s.fs s.record.name.text (live s.fs) e).Yields xs)
    (room : ∀ i, (xs i).depth 1 ≤ 256) :
    ∃ a, readAction s ms s.step.member.text true = some (.give a) ∧ Packed xs a := by
  obtain ⟨a,_,rel,ok⟩ := resolve_record (recv := true) (d.layoutFor ms) d.positive step xs
    (fun i _ read => (live_read read).resolve (d.layoutFor ms) (room i))
  exact ⟨a,run_action h ok,rel⟩

theorem Packed.closed {bs : State n} (p : Packed (fun i => .lit (bs i)) a) :
    Nonempty (Machine.Value (fun _ => none) a (shape n)) := by
  obtain ⟨ts,ht,rel⟩ := p
  apply pack_values ht
  intro i
  have image := rel i
  generalize ts i = a at image ⊢
  cases image with | lit => exact ⟨literalValue _ _ _⟩

theorem Packed.opened {xs : Fin n → Term n} (p : Packed xs a) :
    Nonempty (Machine.Value (Context.receiver (shape n)) a (shape n)) := by
  obtain ⟨ts,ht,rel⟩ := p
  exact pack_values ht fun i => (rel i).value

theorem resolver_room {q} (fuel : Within language q) :
    (∀ i, (q.program.next i).depth 1 ≤ 256) ∧
    ∀ p ∈ q.program.predicates, p.body.depth 1 ≤ 256 := by
  constructor
  · intro i
    apply fuel ⟨.resolver,_,(q.program.fields.get i).span⟩ _ 256 rfl
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_cons_self ..⟩))
  · intro p hp
    apply fuel ⟨.resolver,_,p.decl.site⟩ _ 256 rfl
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_self ..⟩)

end F0029.B0
