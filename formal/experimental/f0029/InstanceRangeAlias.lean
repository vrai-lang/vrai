import InstanceRangeBounds

/- Read one root alias without dropping the definition-site span or
discarding the checker's memoized type. No alias chains or shadowing. -/
namespace F0029.Instance.Ranges
open _root_.Surface _root_.Surface.Check Family.Decl
open Pipeline.Surface.Tr.Fragment (run_root)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

namespace Literal
variable (r : Literal)

def install (s : St) (key : String) : St :=
  {r.apply s with aliasTys := s.aliasTys.insert key r.type}

theorem first {s} (a : BoundReady s) (ok : r.valid) (key : String) (x : Ident) (d : Nat)
    (hit : s.names.get? key = some (.alias r.expr 0))
    (miss : s.aliasTys.get? key = none) (empty : s.aliasStack = []) :
    (typeNamedAt (d+6) key x).run s = .ok (r.type,r.install s key) := by
  let pushed := {s with aliasStack := [key]}
  have b : BoundReady pushed := ⟨a.cur,a.record,a.mono,a.synth,a.types⟩
  have stop := run_root none (bareAliasStepAt (d+5) r.expr) pushed pushed b.cur b.cur
    (by rw [bareAliasStepAt.eq_def]; rfl)
  have tyOK := run_root _ _ pushed _ b.cur (r.ready b).cur (r.checked b ok d)
  dsimp only [pushed] at stop tyOK
  have pass {α β : Type} (v : α) (k : α → Except Diag β) : (Except.ok v >>= k) = k v := rfl
  rw [typeNamedAt]
  dsimp only
  erw [Std.Legacy.Range.forIn_eq_forIn_range']
  have steps : ([:checkDepth] : Std.Legacy.Range).size = 99999 + 1 := by decide
  rw [steps,List.range'_succ,List.forIn_cons]
  simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,StateT.run_pure,pure_bind,
    hit,miss,empty,List.contains_nil,Bool.false_eq_true,↓reduceIte,stop,tyOK,pass]
  have restore : [key].filter (fun x => ![key].contains x) = [] := by simp
  unfold install apply
  split <;> simp only [remember,previous,noteInt,empty,restore] <;> rfl

theorem cached {s : St} (key : String) (x : Ident) (d : Nat)
    (hit : s.names.get? key = some (.alias r.expr 0))
    (memo : s.aliasTys.get? key = some r.type) :
    (typeNamedAt (d+1) key x).run s = .ok (r.type,s) := by
  rw [typeNamedAt]
  dsimp only
  erw [Std.Legacy.Range.forIn_eq_forIn_range']
  have steps : ([:checkDepth] : Std.Legacy.Range).size = 99999 + 1 := by decide
  rw [steps,List.range'_succ,List.forIn_cons]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure,
    pure_bind, hit, memo, List.foldl_nil, List.contains_nil, Bool.not_false, ↓reduceIte]
  rw [List.filter_eq_self.mpr (by simp)]
  rfl

end Literal
#print axioms Literal.cached
run_cmd Induction.audit ``Literal.cached
#print axioms Literal.first
run_cmd Induction.audit ``Literal.first
end F0029.Instance.Ranges
