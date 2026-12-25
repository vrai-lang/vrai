import FamilyTables

/- Direct model references, following FragmentLower's method proof for
arbitrary owners, source spans and ordered invariant lists. -/
namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

def key (p : Frame.Ref) := p.owner.text ++ "::" ++ p.member.text
def site (p : Frame.Ref) := (0,p.pathSpan.lo,p.pathSpan.hi)


/-- The state needed to resolve a method in this single unprefixed unit. -/
structure Root (st : St) : Prop where
  cur : st.cur = 0
  root : st.units[0]!.pre = ""
  uses : st.units[0]!.uses = []
  record : st.record = true
  mono : st.inMono = false
  synthetic : st.synthetic = false
  /-- No trait selection can redirect a two-segment method reference. -/
  dispatch : st.plain = []

def recordRef (st : St) (p : Frame.Ref) : St :=
  {st with resAt := st.resAt.insert (site p) (.fn (key p)),
           resClash := st.afterRes none 0 p.pathSpan.lo p.pathSpan.hi (.fn (key p))}

variable {st : St} {id : Nat}

theorem Root.recordRef (r : Root st) (p : Frame.Ref) : Root (Decl.recordRef st p) :=
  ⟨r.cur, r.root, r.uses, r.record, r.mono, r.synthetic, r.dispatch⟩

theorem method_ref (r : Root st) (p : Frame.Ref) (what : String) {c}
    (hit : st.callables.get? (key p) = some c) :
    (Check.callable p.expr what).run st =
      .ok ((key p, c), recordRef st p) := by
  have qualified : (Check.qualify ⟨[p.owner,p.member],p.pathSpan⟩).run st =
      .ok (key p, st) := by
    simp [qualify, scopedPath, scopedPath.go, StateT.run_bind, r.cur, r.uses, r.dispatch, r.root, key]
    rfl
  have note : (noteRes p.pathSpan (.fn (key p))).run st =
      .ok ((), recordRef st p) := by
    simp [noteRes, StateT.run_bind, r.cur, r.record, r.mono, r.synthetic, recordRef,site]
    rfl
  simp only [Check.callable, Frame.Ref.expr, Expr.k, StateT.run_bind, qualified, ok_bind, note,
    StateT.run_get, pure_bind]
  change (match st.callables.get? (key p) with
    | some c => pure (key p, c)
    | none => err _ _ : Check.M _).run _ = _
  rw [hit]
  rfl

def actions (st : St) (i n : Frame.Ref) := recordRef (recordRef st i) n

theorem behavior (r : Root st) (i n : Frame.Ref) (tail : List (String × Expr)) (name : Ident)
    (init : st.callables.get? (key i) = some (.action [] (.def_ id)))
    (next : st.callables.get? (key n) = some (.action [.def_ id] (.def_ id))) :
    (Check.behavior (("init",i.expr)::("next",n.expr)::tail) "model" name).run st =
      .ok ((key i, key n, .def_ id), actions st i n) := by
  have a := method_ref r i "init" init
  have b := method_ref (r.recordRef i) n "next" next
  simp only [Check.behavior, List.lookup, beq_self_eq_true,
    show ("next" == "init") = false by decide, StateT.run_bind, a, ok_bind]
  simp [b, ok_bind]
  rfl

def after (id : Nat) (st : St) (i n : Frame.Ref) :=
  {actions st i n with stateTy := some (.def_ id)}

def lowered (id : Nat) (st : St) (i n : Frame.Ref) (rs : List Frame.Ref) :=
  rs.foldl recordRef (after id st i n)

theorem predicates (rs : List Frame.Ref)
    (step : Expr → List String → Check.M (ForInStep (List String)))
    (act : ∀ p ∈ rs, ∀ s : St, Root s →
      s.callables.get? (key p) = some (.fn [.def_ id] .bool) → ∀ acc,
      (step p.expr acc).run s = .ok (.yield (acc ++ [key p]),recordRef s p))
    (r : Root st)
    (hit : ∀ p ∈ rs, st.callables.get? (key p) = some (.fn [.def_ id] .bool))
    (acc : List String) :
    (forIn (rs.map Frame.Ref.expr) acc step).run st =
      .ok (acc ++ rs.map key, rs.foldl recordRef st) := by
  induction rs generalizing st acc with
  | nil => simp; rfl
  | cons p ps ih =>
    rw [List.map_cons,List.forIn_cons, StateT.run_bind, act p (.head _) st r (hit p (.head _))]
    have more := ih (List.forall_mem_cons.mp act).2 (r.recordRef p)
      (List.forall_mem_cons.mp hit).2 (acc ++ [key p])
    rw [List.append_assoc,List.singleton_append] at more
    exact more

def properties : Frame.Tail → List (String × Expr)
  | .named _ ps sp => [("invariants",.mk (.seq (ps.map Frame.Ref.expr)) sp)]
  | .explicit _ ps sp _ flag d => [("invariants",.mk (.seq (ps.map Frame.Ref.expr)) sp),("deadlock",.mk (.bool flag) d)]
  | .plain => []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem lower (r : Root st) (h : Frame.Header)
    (entries : st.model.entries = h.entries)
    (single : h.more = []) (requested : h.tail ≠ .plain)
    (init : st.callables.get? (key h.init) = some (.action [] (.def_ id)))
    (next : st.callables.get? (key h.next) = some (.action [.def_ id] (.def_ id)))
    (invs : ∀ p ∈ h.invs, st.callables.get? (key p) = some (.fn [.def_ id] .bool)) :
    (Check.lowerModel false).run st =
      .ok ({invariants := h.invs.map key, deadlock := h.deadlock}, lowered id st h.init h.next h.invs) := by
  rcases h with ⟨carrier,labels,sp,more,a,i,b,n,t⟩
  dsimp only [Frame.Header.entries] at *
  subst more
  have acts := behavior r i n (properties t) st.model.name init next
  unfold Check.lowerModel
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  rw [StateT.run_bind, show (st, st).1.model.entries = _ from entries]
  generalize stepEq : (fun (e : ModelEntry) (_ : ModelInfo × _ × _ × _) => _) = step
  have scan : (forIn (.atoms carrier labels sp ::
      (List.map Frame.Domain.entry [] ++ a.entry "init" i.expr :: b.entry "next" n.expr :: t.entries))
      ({}, [], none, []) step).run st =
      .ok (({}, ("init",i.expr)::("next",n.expr)::properties t, none, []), st) := by
    rw [← stepEq]
    cases t <;> rfl
  rw [scan,ok_bind]
  clear stepEq scan step
  cases t with
  | plain => contradiction
  | named slot ps span | explicit slot ps span _ _ _ =>
    dsimp only [Frame.Header.invs, Frame.Header.deadlock] at invs ⊢
    rw [StateT.run_bind]
    erw [StateT.run_pure,pure_bind,StateT.run_bind,acts,ok_bind,
      StateT.run_bind, StateT.run_modify,pure_bind]
    erw [StateT.run_bind,StateT.run_bind]
    generalize invEq : (fun (e : Expr) (_ : List String) => _) = inv
    have root : Root (after id st i n) :=
      ⟨r.cur,r.root,r.uses,r.record,r.mono,r.synthetic,r.dispatch⟩
    have loop := predicates (id := id) ps inv (by
      intro p _ s rs hit acc
      rw [← invEq, StateT.run_bind,method_ref rs p "invariants" hit,ok_bind]
      simp
      rfl) root invs []
    erw [loop,ok_bind, StateT.run_bind, StateT.run_pure,pure_bind]
    rfl

run_cmd F0029.Induction.audit ``lower

end F0029.Family.Decl
