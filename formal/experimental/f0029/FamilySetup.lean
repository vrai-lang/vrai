import FamilyDispatcher
import FamilyCtor

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Family.Decl.Replay
open Pipeline.Surface.Tr.Fragment (Header headerKey)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def entry (xs : List Ident) (h : Header) :=
  enterBody schema.names stateId h (declared xs)

theorem bodyRoot {xs : List Ident} {h : Header}
    (ordinary : Check.lawCopy h.1 h.2 = false) : Root (entry xs h) :=
  rootAt (startAt xs).root ordinary

theorem bodyScope {xs : List Ident} {h : Header} :
    Family.Decl.Scope schema.names (entry xs h) :=
  scope_entry (tablesAt xs).scope _ _

theorem bodyFacts (xs : List Ident) (h : Header) :
    (entry xs h).types = (populatedTypes xs).types ∧
    (entry xs h).consts = {} ∧ (entry xs h).plainFields = {} :=
  staticAt (id := stateId) (h := h) (hs := methods) (typedAt xs) rfl rfl

theorem typesAt (xs : List Ident) (h : Header) :
    (entry xs h).types = (populatedTypes xs).types := (bodyFacts xs h).1

theorem bodyAtoms {xs : List Ident} {h : Header} :
    (entry xs h).types[carrierId]? = some ⟨header.carrier.text,.atoms (xs.map Ident.text)⟩ := by
  rw [typesAt]; kernel_rfl

theorem bodyConsts {xs : List Ident} {h : Header} :
    (entry xs h).consts = {} := (bodyFacts xs h).2.1

def stateFields := match (populatedTypes []).types[stateId]? with
  | some ⟨_,.struct fs⟩ => fs
  | _ => []

theorem bodyState {xs : List Ident} {h : Header} :
    (entry xs h).types[stateId]? = some ⟨ownerSchema.state,.struct stateFields⟩ := by
  rw [typesAt]; kernel_rfl

def tagsOf (id : Nat) := match (populatedTypes []).types[id]? with
  | some ⟨n,.variant cs⟩ => (n,cs)
  | _ => ("",[])

def bare {xs h k id d p sp} {x : Ident} {env : Env}
    (r : Root (entry xs h))
    (ctx : Check.ctxIsModelConst (context schema.names stateId h).ctx = false)
    (variant : (populatedTypes xs).types[id]? =
      some ⟨(tagsOf id).1,.variant (tagsOf id).2⟩)
    (idx : ((tagsOf id).2.findIdx? (·.name == x.text)).isSome = true)
    (empty : (tagsOf id).2[((tagsOf id).2.findIdx? (·.name == x.text)).get idx]!.fields = [])
    (free : List.findSome? (fun scope => List.lookup x.text scope) (env : Env) = none) :
    Raw (entry xs h) k env (d+2) (localExpr x p sp) (some (.def_ id)) (.def_ id) :=
  fromTable (name := (tagsOf id).1) (cs := (tagsOf id).2) (s := declared xs) (ns := schema.names) (id := stateId) (h := h) r ctx bodyConsts
    (by change (entry xs h).types[_]? = _; rw [typesAt]; exact variant) idx empty free

run_cmd audit ``bare
end F0029.Induction.Run
