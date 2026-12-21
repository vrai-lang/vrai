import B1LoadItems

namespace B1.V1.LoadProof
open Surface F0029 SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {u : Frame.Input} {f : FnItem}

abbrev Policy := Option (Frame.Slot × Span)

def extra : Policy → List ModelEntry
  | none => []
  | some (key,sp) => [key.entry "deadlock" (.mk (.bool true) sp)]

def policyId : Policy → _root_.Scope.DeadlockPolicy
  | none => .absent
  | some (_,sp) => .explicit 3 true sp

structure Written where
  first : Frame.Slot
  init : Frame.Ref
  step : Frame.Slot
  next : Frame.Ref
  prop : Frame.Slot
  xs : List Expr
  listSpan : Span
  policy : Policy

def Written.entries (w : Written) :=
  w.first.entry "init" w.init.expr :: w.step.entry "next" w.next.expr ::
    w.prop.entry "invariants" (.mk (.seq w.xs) w.listSpan) :: extra w.policy

structure InOrder (h : Header) (w : Written) : Prop where
  original : h.selected.entries = w.entries
  init : w.init.owner.text = h.state.name.text ∧ w.init.member.text = h.init
  next : w.next.owner.text = h.state.name.text ∧ w.next.member.text = h.next

private theorem peel {es : List ModelEntry} {name ns}
    (hit : es.mapM tag = some (name :: ns)) :
    ∃ slot : Frame.Slot, ∃ e rest, es = slot.entry name e :: rest ∧
      tag (slot.entry name e) = some name ∧ rest.mapM tag = some ns := by
  cases es with
  | nil => simp at hit
  | cons a as =>
    rw [List.mapM_cons] at hit
    obtain ⟨n,t,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨xs,tail,last⟩ := Option.bind_eq_some_iff.mp hit
    cases Option.some.inj last
    have key : ∃ slot : Frame.Slot, ∃ e, a = slot.entry name e := by
      unfold tag at t
      split at t <;> try contradiction
      split at t <;> try contradiction
      all_goals cases t; exact ⟨⟨_,_⟩,_,rfl⟩
    obtain ⟨k,e,rfl⟩ := key
    exact ⟨k,e,as,rfl,t,tail⟩

private theorem empty {es : List ModelEntry} (hit : es.mapM tag = some []) : es = [] := by
  cases es with
  | nil => rfl
  | cons a as =>
    rw [List.mapM_cons] at hit
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp hit
    cases Option.some.inj last

private theorem flags {es : List ModelEntry} {ns}
    (hit : es.mapM tag = some ns) (form : ns = [] ∨ ns = ["deadlock"]) :
    ∃ p, es = extra p := by
  rcases form with rfl | rfl
  · exact ⟨none,empty hit⟩
  obtain ⟨k,e,rest,rfl,t,last⟩ := peel hit
  rw [empty last]
  unfold Frame.Slot.entry tag at t
  dsimp only at t
  split at t <;> try contradiction
  exact ⟨some (k,_),rfl⟩

private theorem action {key owner member : String} {es : List ModelEntry} {e : Expr}
    (pick : (es.filterMap (fun
        | .set k a _ => if k.text == key then some a else none
        | _ => none)) = [e])
    (hit : actionKey es key owner = some member) :
    ∃ r : Frame.Ref, e = r.expr ∧ r.owner.text = owner ∧ r.member.text = member := by
  unfold actionKey at hit
  erw [pick] at hit
  dsimp only at hit
  obtain ⟨⟨a,b,p⟩,path,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,check,last⟩ := Option.bind_eq_some_iff.mp rest
  unfold keyPath at path
  split at path <;> try contradiction
  cases path
  exact ⟨⟨_,_,_,_⟩,rfl,eq_of_beq (guard_ok.mp check),Option.some.inj last⟩

theorem inOrder (s : Formed g c h q) : ∃ w, InOrder h w := by
  have r := raw s
  obtain ⟨ns,hit,form⟩ := r.keys
  obtain ⟨rest,eq,last⟩ : ∃ rest, ns = "init" :: "next" :: "invariants" :: rest ∧
      (rest = [] ∨ rest = ["deadlock"]) := by
    rcases form with rfl | rfl
    · exact ⟨[],rfl,.inl rfl⟩
    · exact ⟨["deadlock"],rfl,.inr rfl⟩
  rw [eq] at hit
  obtain ⟨i,x,es,start,_,hit⟩ := peel hit
  obtain ⟨n,y,fs,rfl,_,hit⟩ := peel hit
  obtain ⟨k,z,gs,rfl,tagged,hit⟩ := peel hit
  obtain ⟨p,rfl⟩ := flags hit last
  obtain ⟨a,ea,init⟩ := action (e := x) (by rw [start]; cases p <;> rfl) r.init
  obtain ⟨b,eb,step⟩ := action (e := y) (by rw [start]; cases p <;> rfl) r.next
  subst x y
  unfold Frame.Slot.entry tag at tagged
  dsimp only at tagged
  split at tagged <;> try contradiction
  exact ⟨⟨i,a,n,b,k,_,_,p⟩,start,init,step⟩

variable {w : Written}

theorem InOrder.read (o : InOrder h w) :
    SourceSem.entriesRead h.selected.entries = .ok () := by
  rw [o.original,Written.entries]
  cases w.policy <;> rfl

theorem InOrder.invariants (o : InOrder h w) :
    h.inv.invariants = _root_.Scope.elemsOf .invariants 2 w.xs := by
  change (_root_.Scope.Inventory.mk h.selected
    ((_root_.Scope.indexed 0 h.selected.entries).map _root_.Scope.inventoryEntry)
    _).invariants = _
  rw [o.original,Written.entries]
  cases w.policy <;> exact List.append_nil _

theorem InOrder.deadlock (o : InOrder h w) :
    h.inv.deadlock = policyId w.policy := by
  change (_root_.Scope.Inventory.mk h.selected
    ((_root_.Scope.indexed 0 h.selected.entries).map _root_.Scope.inventoryEntry)
    _).deadlock = _
  rw [o.original,Written.entries]
  cases w.policy <;> rfl

end B1.V1.LoadProof
