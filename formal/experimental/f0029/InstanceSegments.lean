import InstanceInput

namespace F0029.Instance.Run
open _root_.Surface Family.Decl
open Pipeline.Surface.Tr.Fragment (Header headerKey IntRecord FieldLt)
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def entry (h : Header) := enterBody plan.names idx h declared
def carrier := (plan.names.lookup header.carrier.text).get (by kernel_rfl)

theorem leafEntry (h : Header) (f : Ident)
    (ordinary : Check.lawCopy h.1 h.2 = false)
    (layout : declared.types[idx]? = some ⟨state.state,.struct [⟨f.text,.int⟩]⟩) :
    Entry (entry h) (headerKey h) idx f := by
  have r := start.root
  refine ⟨⟨r.cur,r.root,r.uses,r.record,r.mono,ordinary,r.dispatch⟩,rfl,?_,
    (scope_entry tables.scope idx h).toPlainScope,state.state,layout⟩
  unfold entry declared
  rw [Methods.frame,types.frame]
  rfl

def literal? : Block → Option (IntRecord × Span)
  | .mk [] (.mk (.struct ⟨[a],p⟩ [] [(f,some (.mk (.int z) i))] none) e) s =>
    some (⟨a,p,f,z,i,e⟩,s)
  | _ => none

def test? : Block → Option (FieldLt × Span)
  | .mk [] (.mk (.binary .lt (.mk (.field (.mk .selfValue u) f) v)
      (.mk (.int z) w)) x) s => some (⟨u,f,v,z,w,x⟩,s)
  | _ => none

abbrev Part := Segment plan.names idx declared

def assign (h : Header) (r : IntRecord × Span)
    (kind : h.2.kind = .action) (shape : h.2.body = .mk [] r.1.term r.2)
    (b : Entry (entry h) (headerKey h) idx r.1.field)
    (owner : (if r.1.owner.text = "Self" then (entry h).body.owner = some (.def_ idx)
      else plan.names.lookup r.1.owner.text = some idx))
    (sep : r.1.outer.lo < r.1.inner.lo) : Part [h] :=
  Segment.action h kind rfl (by
    have found : r.1.Resolves idx (entry h) := by
      unfold IntRecord.Resolves
      split <;> rename_i cond
      · simpa [cond] using owner
      · change declared.names.get? _ = _
        rw [tables.scope.names,show plan.names.lookup r.1.owner.text = some idx by simpa [cond] using owner]
        rfl
    rw [shape]
    exact record _ b found sep _)

def test (h : Header) (r : FieldLt × Span)
    (kind : h.2.kind = .fn) (shape : h.2.body = .mk [] (r.1.term .selfValue) r.2)
    (b : Entry (entry h) (headerKey h) idx r.1.field)
    (self : h.2.selfParam.isSome = true)
    (ordered : r.1.base.hi < r.1.proj.hi ∧ r.1.proj.hi < r.1.rhs.hi ∧
      r.1.proj.hi < r.1.root.hi ∧ r.1.root.lo < r.1.rhs.lo) : Part [h] :=
  Segment.single (h := h) (by
    have ty : (entry h).body.selfTy = .def_ idx := by
      change (if h.2.selfParam.isSome then Check.Ty.def_ idx else .bool) = _
      rw [self]; rfl
    unfold Pipeline.Surface.Tr.Fragment.checkBody
    rw [kind,shape]
    exact comparison _ b self ty ordered _)

def next := (source methods header.next).get (by kernel_rfl)
theorem active : Active (entry next) state.state (key header.next) idx := by
  apply active_entry start next _ (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  unfold declared
  rw [Methods.frame,types.frame]
  rfl

theorem call {m : Ident} {c : Check.Callable}
    (sig : signature plan.names idx methods {header.next with member := m} = some c) :
    (entry next).callables.get? (methodName state.state m) = some c :=
  (tables.hit sig).1

attribute [local irreducible] arms Check.stepAt Check.stepBlockAt Check.stepBranchAt

def dispatch : Part [next] := by
  refine Segment.action (caller := key header.next) next (by kernel_rfl) (by kernel_rfl) ?_
  have atoms : (entry next).types[carrier]? =
      some ⟨header.carrier.text,.atoms (header.labels.map Ident.text)⟩ := by
    unfold entry declared
    rw [Methods.frame]
    kernel_rfl
  have sc := scope_entry tables.scope idx next
  change Derivation (entry next) _ (entry next).body.scopes (Check.stepBlockAt checkDepth _ _)
  repeat' first
    | refine bodyStep ?_
    | refine chooseOne sc active.toRoot atoms (by kernel_rfl) ?_
    | refine choices ?_
    | refine addArm ?_ ?_
    | exact emptyArms
    | refine Family.Decl.branch (by kernel_rfl) ?_
    | exact call0 active (call (by kernel_rfl))
    | exact call1 active (t := .def_ carrier) (by kernel_rfl) (call (by kernel_rfl))

run_cmd Induction.audit ``assign
run_cmd Induction.audit ``test
run_cmd Induction.audit ``dispatch

-- Select a proof rule per source declaration, including unreferenced methods.
-- Segment.join keeps the original order and checks its index in the kernel.
def methodAt (i : Nat) (lt : i < methods.length) := methods[i]

open Lean in
elab "visitMethods" : tactic => do
  let mut out ← `(Segment.empty (ns := plan.names) (id := idx) (t := declared))
  for (h,i) in methods.zipIdx.reverse do
    let j := Lean.quote i
    let hd ← `(methodAt $j (of_decide_eq_true (by kernel_rfl)))
    let part ← if headerKey h == key header.next then `(dispatch)
      else if h.2.kind == .fn then do
        let r ← `((test? ($hd).2.body).get (by kernel_rfl))
        `(test $hd $r (by kernel_rfl) (by kernel_rfl)
          (leafEntry $hd ($r).1.field (by kernel_rfl)
            (by unfold declared; rw [Methods.frame]; kernel_rfl))
          (by kernel_rfl) (of_decide_eq_true (by kernel_rfl)))
      else do
        let r ← `((literal? ($hd).2.body).get (by kernel_rfl))
        `(assign $hd $r (by kernel_rfl) (by kernel_rfl)
          (leafEntry $hd ($r).1.field (by kernel_rfl)
            (by unfold declared; rw [Methods.frame]; kernel_rfl))
          (by rfl) (of_decide_eq_true (by kernel_rfl)))
    out ← `(Segment.join $part $out)
  Elab.Tactic.evalTactic (← `(tactic| exact (let built := $out; built)))

def allParts : Part methods := by visitMethods
run_cmd Induction.audit ``allParts

set_option maxHeartbeats 4000000 in
theorem completed : Completed := by
  have empty : declared.tyAt = {} ∧ declared.refs = {} := by
    unfold declared
    rw [Methods.frame,types.frame]
    exact ⟨rfl,rfl⟩
  have unique : allParts.sites.Nodup := of_decide_eq_true (by kernel_rfl)
  obtain ⟨last,visits,edges⟩ := allParts.replay empty unique
  have named : header.tail ≠ .plain := by
    let flag : Frame.Tail → Bool := fun | .plain => false | _ => true
    have yes : flag header.tail = true := by kernel_rfl
    intro eq
    rw [eq] at yes
    contradiction
  have proof := accept tables start targets (by kernel_rfl) (by kernel_rfl) named
    visits _ edges methods.length (of_decide_eq_true (by kernel_rfl)) (by kernel_rfl)
  exact ⟨_,_,_,proof⟩

run_cmd Induction.audit ``completed
end F0029.Instance.Run
