import InstanceTargets
import FamilyBodies

/- The production settings scan ignores domains and supplied constants
after they have been checked. Keep the original entry list, including
every unit, span, binding and request. -/
namespace F0029.Instance.Direct
open _root_.Surface _root_.Surface.Check Family.Decl
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem pass {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

private theorem skip {α β : Type} (xs : List α) (entry : α → ModelEntry)
    (step : ModelEntry → β → Check.M (ForInStep β)) (st : St) (acc : β)
    (idle : ∀ x, (step (entry x) acc).run st = .ok (.yield acc,st)) (rest : List ModelEntry) :
    (forIn (xs.map entry ++ rest) acc step).run st = (forIn rest acc step).run st := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.cons_append,List.forIn_cons,StateT.run_bind,idle,pass]
    exact ih

variable {s : St} {i : Nat} {h : Frame.Input}

structure Requests (i : Nat) (h : Frame.Input) (s : St) : Prop where
  root : Root s
  entries : s.model.entries = h.entries
  direct : h.assumptions = .absent
  named : h.tail ≠ .plain
  init : s.callables.get? (key h.init) = some (.action [] (.def_ i))
  next : s.callables.get? (key h.next) = some (.action [.def_ i] (.def_ i))
  invs : ∀ p ∈ h.invs, s.callables.get? (key p) = some (.fn [.def_ i] .bool)

def info (h : Frame.Input) : ModelInfo :=
  {invariants := h.invs.map key, deadlock := h.deadlock}

def result (i : Nat) (h : Frame.Input) (s : St) := lowered i s h.init h.next h.invs

theorem lower (q : Requests i h s) :
    (Check.lowerModel false).run s = .ok (info h,result i h s) := by
  obtain ⟨root,entries,direct,named,init,next,invs⟩ := q
  rcases h with ⟨ds,bs,a,x,b,y,asm,t⟩
  dsimp only [Frame.Input.entries,info,result] at *
  subst asm
  have acts := behavior root x y (properties t) s.model.name init next
  unfold Check.lowerModel
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  rw [StateT.run_bind, show (s,s).1.model.entries = _ from entries]
  generalize stepEq : (fun (e : ModelEntry) (_ : ModelInfo × _ × _ × _) => _) = step
  have scan : (forIn (ds.map Frame.Domain.entry ++ (bs.map Frame.Binding.entry ++
      a.entry "init" x.expr :: b.entry "next" y.expr :: (Frame.Assumptions.absent.entries ++ t.entries)))
      ({}, [], none, []) step).run s =
      .ok (({}, ("init",x.expr)::("next",y.expr)::properties t, none, []), s) := by
    rw [skip ds _ _ _ _ (by intro d; rw [← stepEq]; rfl),
        skip bs _ _ _ _ (by intro c; rw [← stepEq]; rfl),← stepEq]
    cases t <;> rfl
  rw [scan,pass]
  clear stepEq scan step
  cases t with
  | plain => contradiction
  | named slot ps span | explicit slot ps span _ _ _ =>
    dsimp only [Frame.Input.invs, Frame.Input.deadlock] at invs ⊢
    rw [StateT.run_bind]
    erw [StateT.run_pure,pure_bind,StateT.run_bind,acts,pass,
      StateT.run_bind,StateT.run_modify,pure_bind]
    erw [StateT.run_bind,StateT.run_bind]
    generalize invEq : (fun (e : Expr) (_ : List String) => _) = inv
    have ready : Root (after i s x y) :=
      ⟨root.cur,root.root,root.uses,root.record,root.mono,root.synthetic,root.dispatch⟩
    have loop := predicates (id := i) ps inv (by
      intro p _ st rs hit acc
      rw [← invEq,StateT.run_bind,method_ref rs p "invariants" hit,pass]
      simp
      rfl) ready invs []
    erw [loop,pass,StateT.run_bind,StateT.run_pure,pure_bind]
    rfl

#print axioms lower
run_cmd Induction.audit ``lower
end F0029.Instance.Direct
