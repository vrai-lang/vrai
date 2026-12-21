import B1V1Admission
import B1Named

namespace B1.V1.Scheduled
open F0029 RustSearch Pipeline Pipeline.Lowering B1Feas

variable {g : _root_.Surface.Graph} {c : _root_.Scope.Invocation}
  {a : Admission g c} {ir : SpockIR.Ctx} {xs : List SpockIR.Val} {i : Nat}

-- Fixed comparison and independent continuation refusal. No provider
-- input, textual-scope retry or second set of rows.
def check (a : Admission g c) (ir : SpockIR.Ctx) (xs : List SpockIR.Val) (i : Nat) :=
  CertifiedRun.continuationFree ir.prog &&
  ir.prog.model.name == c.model && ir.prog.model.deadlock &&
  Fuel.profile.test ir a.core.model &&
  (a.layout.sites[i]?).any fun r => match r.written.key with
    | [x,y] => Named.four a.core ir xs i r.physical x y
    | _ => false

structure Replayed (a : Admission g c) (ir : SpockIR.Ctx) (xs : List SpockIR.Val)
    (i : Nat) (r : Site) (x y : String) (ss : List SourceSem.Val) : Prop where
  site : a.layout.sites[i]? = some r
  atSite : atSlot a.layout i r
  key : r.written.key = [x,y]
  four : Named.four a.core ir xs i r.physical x y = true
  raw : replayB ir i xs = true
  translated : Witness.replayNamedInvC a.core.model (Named.trace ir xs) r.physical = true
  last : (Named.trace ir xs).head?.any
    (fun v => !(a.core.model.evA (Model.env v) a.core.model.next).2) = true
  finite : Finite.accepts a.core (.failure (.invariant i r.physical x y) (Named.trace ir xs)) = true
  mapped : sourceRows ir.prog xs = some ss
  source : SourceSem.checkReported g c.model ss (.predicateFalse r.physical) = true

structure Required (a : Admission g c) (ir : SpockIR.Ctx) (xs : List SpockIR.Val) (i : Nat) : Prop where
  bound : Bound g c a.layout
  crossed : cross g c a.layout = true
  agreement : Agreement g c.model a.layout
  semantic : SourceSem.Outcome.Agrees g c.model a.layout.binding
  written : a.layout.binding.deadlock = _root_.Scope.DeadlockId.of a.header.inv.deadlock
  produced : Machine.produce g c.model = some a.core
  ready : Finite.ready a.core = true
  model : ir.prog.model.name = c.model
  enabled : ir.prog.model.deadlock = true ∧ a.core.model.deadlock = true
  order : CertifiedRun.continuationFree ir.prog = true
  compared : Rows.Compared Fuel.profile ir a.core.model
  eqv : ∃ cx m, mkCx ir = some cx ∧ liftModel cx liftFuel = some m ∧ ModelEquiv m a.core.model
  rows : ∃ r x y ss, Replayed a ir xs i r x y ss

theorem required (ok : check a ir xs i = true) : Required a ir xs i := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨order,name⟩,enabled⟩,test⟩,r,hit,pass⟩ := ok
  obtain ⟨comp,eqv⟩ := Fuel.compared test
  refine ⟨a.bound,a.crossed,a.agreement,a.agreement.semantic,?_,a.produced,a.ready,
    name,⟨enabled,a.enabled⟩,order,comp,eqv,?_⟩
  · unfold Admission.layout
    rw [(exactLayout a.spec).2]; rfl
  · split at pass
    · next x y key =>
        have all := pass
        simp only [Named.four,Named.translated,Bool.and_eq_true,Option.any_eq_true] at pass
        obtain ⟨⟨⟨raw,translated,last⟩,finite⟩,ss,mapped,src⟩ := pass
        exact ⟨r,x,y,ss,hit,a.agreement.positions hit,key,all,raw,translated,
          by simpa only [Option.any_eq_true] using last,finite,mapped,src⟩
    · contradiction

#print axioms required
end B1.V1.Scheduled
