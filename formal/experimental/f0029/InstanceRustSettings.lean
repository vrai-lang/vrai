import InstanceRustBodies

namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check Family.Decl
open Instance.Run (header)
open Pipeline.Surface.Tr.Fragment (run_root)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000
set_option cbv.maxSteps 260000
attribute [local cbv_opaque] String.hash Std.HashMap.toList

def chosenInfo : ModelInfo := { invariants := header.invs.map key, deadlock := header.deadlock }

private theorem bind_ok {α β : Type} {x : α} {k : α → Except Diag β} :
    (Except.ok x >>= k) = k x := rfl

theorem settings_ok {s last : St} {info : ModelInfo}
    (run : (inUnit 0 (lowerModel false)).run s = .ok (info,last)) (empty : last.pending = []) :
    (settings []).run s = .ok (info,last) := by
  unfold settings
  rw [StateT.run_bind,first_error_nil,bind_ok]
  dsimp only
  rw [StateT.run_bind,run,bind_ok,StateT.run_bind,drain_empty last empty,bind_ok,
    StateT.run_bind,first_error_nil,bind_ok]
  rfl

def plainLast := {dispatched with stateTy := some (.def_ chosenPlan.1)}

theorem plainLower : (inUnit 0 (lowerModel false)).run dispatched = .ok (chosenInfo,plainLast) := by
  cbv

theorem plainSettings : (settings []).run dispatched = .ok (chosenInfo,plainLast) :=
  settings_ok plainLower pendingEmpty

#print axioms plainSettings
run_cmd Induction.audit ``plainSettings

def withSettings (r : Bool) (t : St) : St :=
  if r then lowered Instance.Run.idx t header.init header.next header.invs else plainLast

theorem resolves (v : Log) : Resolved Instance.Run.methods header (putLog Instance.Run.declared v)
    (withSettings true (putLog Instance.Run.declared v)) := by
  have rt := Instance.Run.start.root
  have root : Root (putLog Instance.Run.declared v) :=
    ⟨rt.cur,rt.root,rt.uses,rt.record,rt.mono,rt.synthetic,rt.dispatch⟩
  have entries : Instance.Run.declared.model.entries = header.entries := by
    rw [Instance.Run.tables.model]
    kernel_rfl
  have named : header.tail ≠ .plain := by
    let flag : Frame.Tail → Bool := fun | .plain => false | _ => true
    have yes : flag header.tail = true := by kernel_rfl
    intro eq
    rw [eq] at yes
    contradiction
  exact resolve_all Instance.Run.tables Instance.Run.targets root rfl rfl entries
    (by kernel_rfl) named

theorem lowerFrame (s : St) :
    let t := withSettings true s
    t.cur = s.cur ∧ t.pending = s.pending ∧ t.callables = s.callables ∧
      t.refs = s.refs ∧ t.fnDefs = s.fnDefs :=
  unchanged (after Instance.Run.idx s header.init header.next) header.invs

theorem configured {r : Bool} {s : St} (post : bodyPost r s) :
    (settings []).run s = .ok (chosenInfo,withSettings r s) := by
  cases r with
  | false =>
    change s = dispatched at post
    subst s
    exact plainSettings
  | true =>
    change recordedPost s at post
    obtain ⟨v,rfl,_⟩ := post
    obtain ⟨cur,empty,_⟩ := lowerFrame (putLog Instance.Run.declared v)
    have zero : (putLog Instance.Run.declared v).cur = 0 := Instance.Run.start.root.cur
    exact settings_ok (run_root _ _ _ _ zero (cur.trans zero) (resolves v).run)
      (empty.trans Instance.Run.start.empty)

#print axioms resolves
#print axioms configured
run_cmd Induction.audit ``resolves
run_cmd Induction.audit ``configured

end F0029.RustSearch.Kernel
