import InstanceFinite

namespace F0029.Instance.Run
open _root_.Surface Family.Decl Pipeline.Surface
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

/-- The production checker state used by both translator readers also
supplies every ordinary annotation lookup, including conversion absence. -/
theorem packet : Agrees ∧ Finite.Certified checked Finite.Run.claim ∧ ∃ st,
    Check.checkModelInfo subject.1 subject.2 true false =
      .ok ({invariants := frame.invs.map key,deadlock := frame.deadlock},st) ∧
    Tr.behaviorOf st = .ok (selectedBehavior header.init header.next initDecl next) ∧
    Tr.stateOf st = .ok (.def_ idx,checked.source.plan.state.core) ∧
    ∀ (cx : Tr.Cx), cx.st = st → ∀ p,
      cx.tyAtRec 0 p = annotations.ty (slot p) ∧ cx.resAtRec 0 p = annotations.res (slot p) ∧
      cx.patTyRec 0 p = annotations.pat (slot p) ∧ cx.wantAtRec 0 p = none := by
  obtain ⟨st,ok,b,l,ann,plain⟩ := annotated
  refine ⟨finite.1,finite.2,st,ok,b,l,?_⟩
  intro cx eq p
  subst st
  exact ordinary_reads (cx := cx) plain ann p

-- Change the type at a real field initializer, preserving the input and all other sites.
def directLiterals : _root_.Surface.Block → List Span
  | .mk _ (.mk (.struct _ _ fields _) _) _ => fields.filterMap fun
      | (_,some (.mk (.int _) p)) => some p
      | _ => none
  | _ => []

def occurrence := (directLiterals initDecl.2.body).head (of_decide_eq_true (by kernel_rfl))

def forge (s : Check.St) (p : Span) : Check.St :=
  {s with tyAt := s.tyAt.insert (slot p) .nat}

private theorem forged (s : Check.St) (p : Span) :
    (entriesAt (forge s p)).ty (slot p) = some .nat := by
  simp [forge,entriesAt]

theorem rejectRetype : ∃ st,
    Check.checkModelInfo subject.1 subject.2 true false =
      .ok ({invariants := frame.invs.map key,deadlock := frame.deadlock},st) ∧
    (entriesAt st).ty (slot occurrence) = some .int ∧
    Check.checkModelInfo subject.1 subject.2 true false ≠
      .ok ({invariants := frame.invs.map key,deadlock := frame.deadlock},forge st occurrence) := by
  obtain ⟨st,ok,_,_,book,_⟩ := annotated
  have hit : (entriesAt st).ty (slot occurrence) = some .int := by rw [book]; kernel_rfl
  refine ⟨st,ok,hit,?_⟩
  intro h
  have same := congrArg (fun v => (entriesAt v.2).ty (slot occurrence))
    (Except.ok.inj (ok.symm.trans h))
  cases Option.some.inj (hit.symm.trans (same.trans (forged st occurrence)))

-- Retain both ends of the replay and its failure label.
def shorten : Finite.Candidate → Finite.Candidate
  | .closure t => .closure (Pipeline.Tree.ofList t.toList.tail)
  | .failure why (x :: _ :: xs) => .failure why (x :: xs)
  | .failure why tr => .failure why tr

theorem rejectShort : Finite.accepts checked (shorten Finite.Run.claim) = false := by
  decide +kernel

#print axioms packet
#print axioms rejectRetype
#print axioms rejectShort
run_cmd Induction.audit ``packet
run_cmd Induction.audit ``rejectRetype
run_cmd Induction.audit ``rejectShort
end F0029.Instance.Run
