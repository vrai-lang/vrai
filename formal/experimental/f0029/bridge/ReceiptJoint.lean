import ReceiptSelection

namespace F0029.Bridge
open RustSearch Machine Pipeline.Surface
set_option Elab.async false
set_option maxRecDepth 32768

theorem sameCore {p : Packet} {g name opts} {c : Checked g name}
    (m : Matches p g name opts c.source.frame.header) (a : Links p) :
    HEq a.core c := by
  obtain ⟨rfl,_,rfl,_,_⟩ := m
  exact heq_of_eq (Option.some.inj (a.produced.symm.trans (produce_complete c)))

/-- Keep the exact proof input and result indices. In particular the
    finite verdict is only about the original graph, never a resized one. -/
structure FiniteAt {g name} (c : Checked g name) (opts : Options)
    (p : Packet) (r : RustSearch.Result) (s : _root_.Scope.Receipt SourceSem.Val) : Prop where
  selected : Selected c opts s.binding
  packet : Matches p g name opts c.source.frame.header
  receipt : ReceiptFor p r s
  same : ∀ a : Links p, HEq a.core c
  production : match r with
    | .closure _ => ElabSafe (Tr.Frontend.tr g) name
    | .invariant .. => ElabUnsafe (Tr.Frontend.tr g) name

theorem attachReceipt {p r s g name opts b} {c : Checked g name}
    (a : Selected c opts b) (m : Matches p g name opts c.source.frame.header)
    (h : ReceiptFor p r s) : FiniteAt c opts p r s := by
  have eq := binding a m h
  subst b
  refine ⟨a,m,h,sameCore m,?_⟩
  have prod := h.production
  rw [m.graph,m.model] at prod
  cases r <;> exact prod

open Induction.Run

def AtAnchor (p : Packet) :=
  Matches p raw.1 raw.2 call.options target.source.frame.header

/-- The second conjunct comes from the driver, independently of Rust's
    finite search. The first requires the full #585 theorem. -/
theorem joint {p r} (matched : AtAnchor p) (verified : Established p r) :
    (∃ s, FiniteAt target call.options p r s) ∧
    (∀ (n : Nat) (pos : 0 < n), let c := instanceAtSize n pos
      Exact c ∧ StructuralSafety c n ∧
      Family.Agreement (graphAt n) request.2 requestedFamily n c.source.frame.header) := by
  obtain ⟨s,h⟩ := verified.receipt
  exact ⟨⟨s,attachReceipt selectedAnchor matched h⟩,agreedEverySize⟩

#print axioms sameCore
#print axioms attachReceipt
#print axioms joint
run_cmd Induction.audit ``sameCore
run_cmd Induction.audit ``attachReceipt
run_cmd Induction.audit ``joint
end F0029.Bridge
