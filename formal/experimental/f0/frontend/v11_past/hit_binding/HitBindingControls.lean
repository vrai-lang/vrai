import HitBinding
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.HitBinding.Controls
open Surface

set_option Elab.async false
set_option maxRecDepth 65536

def ty (name : String) : TypeExpr := .mk (.path ⟨[⟨name, default⟩], default⟩ []) default

def ready : FnItem :=
  { isSpec := true, kind := .fn, name := ⟨"ready", default⟩
    selfParam := some ⟨.borrow, default⟩, params := [], ret := ty "Bool"
    body := .mk [] (.mk (.bool true) default) default, span := default }

def full : FnItem :=
  { ready with name := ⟨"full", default⟩, body := .mk [] (.mk (.bool false) default) default }

def table (fs : List Callable) : Env :=
  { decls := [("Meter", .struct []), ("Other", .struct [])], aliases := [], funcs := fs, acts := [] }

def ladder := table [⟨"Other", ready⟩, ⟨"Meter", ready⟩, ⟨"Meter", full⟩]
def single (f : FnItem) := table [⟨"Meter", f⟩]
def moved := { ready with selfParam := some ⟨.move, default⟩ }
def stateArg : Param := .mk ⟨"state", default⟩ (ty "Meter") default
def named := { ready with selfParam := none, params := [stateArg] }
def ordinary := { ready with isSpec := false }
def integer := { ready with ret := ty "Int", body := .mk [] (.mk (.int 1) default) default }
def duplicate (second : FnItem) := table [⟨"Meter", ready⟩, ⟨"Meter", second⟩]

theorem own_slots :
    check ladder "Meter" 0 "ready" 1 = true ∧
    check ladder "Meter" 0 "full" 2 = true ∧
    check ladder "Other" 1 "ready" 0 = true := by decide +kernel

-- These all pass the general lookup. None suffices for a cover.
theorem general_lookup :
    functionNamed (single moved) "Meter" "ready" = .ok 0 ∧
    functionNamed (single named) "Meter" "ready" = .ok 0 ∧
    functionNamed (single ordinary) "Meter" "ready" = .ok 0 ∧
    functionNamed (duplicate ready) "Meter" "ready" = .ok 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem reject_ready : check ladder "Meter" 0 "ready" 2 = false := by decide +kernel
theorem reject_full : check ladder "Meter" 0 "full" 1 = false := by decide +kernel
theorem reject_owner_slot : check ladder "Meter" 0 "ready" 0 = false := by decide +kernel
theorem reject_owner : check (single ready) "Other" 1 "ready" 0 = false := by decide +kernel
theorem reject_method : check (single ready) "Meter" 0 "full" 0 = false := by decide +kernel
theorem reject_handler : check ladder "Meter" 1 "ready" 1 = false := by decide +kernel
theorem reject_duplicate : check (duplicate ready) "Meter" 0 "ready" 0 = false := by decide +kernel
theorem reject_shadow : check (duplicate ordinary) "Meter" 0 "ready" 0 = false := by decide +kernel
theorem reject_moved : check (single moved) "Meter" 0 "ready" 0 = false := by decide +kernel
theorem reject_named : check (single named) "Meter" 0 "ready" 0 = false := by decide +kernel
theorem reject_ordinary : check (single ordinary) "Meter" 0 "ready" 0 = false := by decide +kernel
theorem reject_result : check (single integer) "Meter" 0 "ready" 0 = false := by decide +kernel

def genericFn := { ready with typeParams := [⟨"T", default⟩] }
def withArg := { ready with params := [stateArg] }
def actionFn := { ready with kind := .action }
def unowned : Env :=
  { decls := [("", .struct [])], aliases := [], funcs := [⟨"", ready⟩], acts := [] }

theorem reject_generic : check (single genericFn) "Meter" 0 "ready" 0 = false := by decide +kernel
theorem reject_extra : check (single withArg) "Meter" 0 "ready" 0 = false := by decide +kernel
theorem reject_action : check (single actionFn) "Meter" 0 "ready" 0 = false := by decide +kernel
theorem reject_unowned : check unowned "" 0 "ready" 0 = false := by decide +kernel

def flagResult : Env :=
  let env := single { ready with ret := ty "Flag" }
  { env with aliases := [("Flag", ty "Bool")] }

theorem bool_alias : check flagResult "Meter" 0 "ready" 0 = true := by decide +kernel

def noSelf := single { ready with selfParam := none }
def aliasOwner : Env :=
  let env := table [⟨"H", ready⟩]
  { env with aliases := [("H", ty "Meter")] }

-- Keep the same table and request in each pair. Drop only the indicated gate.
inductive Omit where
  | receiver
  | declaration

def weakened (gate : Omit) (env : Env) (owner : String) (handler : Nat)
    (method : String) (index : Nat) : Bool :=
  match env.funcs.zipIdx.filter (hasName owner method) with
  | (c, i) :: rest =>
    rest.isEmpty && i == index && owner != "" &&
      match gate with
      | .declaration => eligible env owner c.item
      | .receiver =>
        declAt env owner == some handler &&
          match c.item.kind, result env owner c.item with
          | .fn, .ok .bool => c.item.isSpec && c.item.typeParams.isEmpty && c.item.params.isEmpty
          | _, _ => false
  | [] => false

theorem static_requires_self :
    check noSelf "Meter" 0 "ready" 0 = false ∧
    weakened .receiver noSelf "Meter" 0 "ready" 0 = true := by decide +kernel

theorem owner_requires_declaration :
    check aliasOwner "H" 0 "ready" 0 = false ∧
    weakened .declaration aliasOwner "H" 0 "ready" 0 = true := by decide +kernel

open Lean in
run_cmd do
  for root in [``eligible_sound, ``check_sound, ``own_slots, ``general_lookup,
      ``reject_ready, ``reject_full, ``reject_owner_slot, ``reject_owner, ``reject_method,
      ``reject_handler, ``reject_duplicate, ``reject_shadow, ``reject_moved, ``reject_named,
      ``reject_ordinary, ``reject_result, ``reject_generic, ``reject_extra, ``reject_action,
      ``reject_unowned, ``bool_alias, ``static_requires_self, ``owner_requires_declaration] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.HitBinding.Controls
