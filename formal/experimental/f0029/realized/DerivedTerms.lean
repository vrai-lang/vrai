import ReceiptGenerated
import DerivedLayout
import FamilyFieldSteps
namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 800000
set_option Elab.async false


variable {cx : Cx} {n : Nat} {Γ : TyEnv} {d : Nat}

theorem readColumn {x : Ident} {p q i τ} {u : Tm .empty Γ τ}
    (r : Ready cx (labels n)) (v : Γ "self" = some (Front.tupTy columns))
    (ty : (annotations (labels n)).ty (slot p) = some (.def_ stateId))
    (idx : stateFields.findIdx? (·.name == x.text) = some i)
    (self : cx.self = some "self")
    (field : Tm.field columns i (variableAt v) = .ok ⟨τ,u⟩) :
    Family.Decl.Term cx (d+3) (.mk (.field (.mk .selfValue p) x) q) u := by
  refine field_term r ty (declFields _) (visibleState _) (layoutFields r) idx ?_ field
  exact (self_term (Φ := .empty) (p := p) (d := d) r self v).expect (by kernel_rfl)

theorem tagAt {x : Ident} {i id p q τ} {v : Tm .empty Γ (Front.sumTy (payloads id))}
    (r : Ready cx (labels n))
    (res : (annotations (labels n)).res (slot q) = some (.ctor (.def_ id) i))
    (hit : (populatedTypes (labels n)).types[id]? = some ⟨(tagsOf id).1,.variant (tagsOf id).2⟩)
    (empty : (tagsOf id).2.all (fun k => k.fields.isEmpty) = true)
    (inj : nullary (payloads id) i = .ok v) (eq : Front.sumTy (payloads id) = τ) :
    Family.Decl.Term cx (d+2) (localExpr x q p) (v.cast eq) := by
  subst τ
  exact tag_value r res (payloadLayout r hit empty) inj

-- Infer the element type from the recorded layout, including for an empty literal.
theorem emptyAt {p c τ} (r : Ready cx (labels n))
    (ty : (annotations (labels n)).ty (slot p) = some c)
    (lay : Front.lay (populatedTypes (labels n)) Front.layDepth c = some (.set τ)) :
    Family.Decl.Term cx (d+2) (.mk (.set []) p) (setLit (Φ := .empty) (Γ := Γ) τ []) :=
  empty_term r ty (fieldLayout _ lay)

theorem singletonAt {p c τ x} {v : Tm .empty Γ τ} (r : Ready cx (labels n))
    (ty : (annotations (labels n)).ty (slot p) = some c)
    (lay : Front.lay (populatedTypes (labels n)) Front.layDepth c = some (.set τ))
    (ok : notBits τ = true) (arg : Family.Decl.Term cx d x v) :
    Family.Decl.Term cx (d+3) (.mk (.set [x]) p) (setLit τ [v]) :=
  singleton_term r ty (fieldLayout _ lay) ok arg

theorem quantAt {q p te z e w b} {x : Ident}
    {v : Tm .empty (Γ.extend ((cx.quantVar x.text).name x.text) .atom) .bool}
    (r : Ready cx (labels n))
    (bound : (annotations (labels n)).pat (slot p) = some (.def_ carrierId))
    (body : Family.Decl.Term ((cx.quantVar x.text).bind x.text) d e v) :
    Family.Decl.Term cx (d+5) (.mk (.quant .all [varBinder x q p te z] (.mk [] e w)) b)
      (Tm.forallIn ((cx.quantVar x.text).name x.text) (actorSet n) v) :=
  all_term r (declared_atoms _) (by simp [labels]) bound body

theorem requireUpdate {p q test fields outer z} {path : _root_.Surface.Path}
    {c : Tm .empty Γ .bool} {v : Tm .empty Γ (Front.tupTy columns)}
    (guard : Family.Decl.Term cx (d+4) test c)
    (value : Family.Decl.Term cx (d+3) (.mk (.struct path [] fields (some (.mk .selfValue p))) q) v) :
    BlockAct cx (d+6) (.mk [.require test z] (.mk (.struct path [] fields
      (some (.mk .selfValue p))) q) outer) (Ta.req c (Ta.ret (v.cast recordState))) :=
  guarded_return (d := d+3) recordState (guard.expect rfl) value

deriving instance Lean.ToExpr for Check.Ty
deriving instance Lean.ToExpr for Check.Field
deriving instance Lean.ToExpr for TypedTLA.Ty
elab "destinations%" : term => return Lean.toExpr (stateFields.zip columns).zipIdx

def columnOrder : List ((Check.Field × TypedTLA.Ty) × Nat) := destinations%
theorem destinations : (stateFields.zip columns).zipIdx = columnOrder := by kernel_rfl

theorem updateAt {p q writes path} {vs : List (STm .empty Γ)}
    {v : Tm .empty Γ (Front.tupTy columns)}
    (r : Ready cx (labels n)) (bound : Γ "self" = some (Front.tupTy columns))
    (self : cx.self = some "self")
    (ty : (annotations (labels n)).ty (slot p) = some (.def_ stateId))
    (args : Values (d+1) cx columns writes (some (variableAt bound)) columnOrder vs)
    (tuple : tupOf columns vs = .ok v) :
    Family.Decl.Term cx (d+3) (.mk (.struct path [] writes (some (.mk .selfValue q))) p) v :=
  record_update r ty ((layoutAt _).trans (congrArg some recordState.symm))
    (declFields _) (layoutFields r) (by kernel_rfl) bound self (destinations.symm ▸ args) tuple

theorem writtenAt {ts writes base f u j rest vs} {v : Tm .empty Γ u}
    (r : Ready cx (labels n))
    (hit : (written writes f).isSome = true)
    (ordinary : natNested f.ty = false) (notNat : (f.ty == .nat) = false)
    (ok : notBits u = true)
    (value : Family.Decl.Term cx d ((written writes f).get hit) v)
    (tail : Values (d+2) cx ts writes base rest vs) :
    Values (d+2) cx ts writes base (((f,u),j) :: rest) (⟨u,v⟩ :: vs) :=
  Values.found hit (destination r ordinary notNat ok value) tail

attribute [local irreducible] Family.Decl.Term BlockAct

-- Instantiate data holes in a leaf equation from its constructor fields.
-- Only the left side is evaluated. The final equality must still check
-- by reflexivity. Term and BlockAct goals require introduction rules.
open Lean Meta Elab Tactic in
private partial def readResult (l r : Lean.Expr) : MetaM Unit := do
  let r ← instantiateMVars r
  unless r.hasExprMVar do return
  let .ok v := Lean.Kernel.whnf (← getEnv) (← getLCtx) l | failure
  if r.isMVar then
    r.mvarId!.assign v
  else
    unless r.getAppFn == v.getAppFn && r.getAppNumArgs == v.getAppNumArgs do
      throwError "different result constructors"
    for x in v.getAppArgs, y in r.getAppArgs do
      if y.hasExprMVar then readResult x y

open Lean Meta Elab Tactic in
elab "readLeaf" : tactic => withMainContext do
  let some (_,l,r) := (← instantiateMVars (← getMainTarget)).eq? | failure
  if l.hasExprMVar then failure
  readResult l r
  let .ok true := Lean.Kernel.isDefEq (← getEnv) (← getLCtx) l (← instantiateMVars r) | failure
  evalTactic (← `(tactic| kernel_rfl))

macro "synthTerm " r:ident : tactic => `(tactic| (
  repeat' first
    | readLeaf
    | apply requireUpdate
    | apply updateAt (reenter $r rfl rfl) (by kernel_rfl) rfl (by kernel_rfl)
    | exact Values.nil
    | (apply Values.keep; readLeaf)
    | apply writtenAt (reenter $r rfl rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    | apply and_term (reenter $r rfl rfl)
    | apply or_term (reenter $r rfl rfl)
    | apply not_term (reenter $r rfl rfl)
    | apply equal_term (reenter $r rfl rfl)
    | apply different_term (reenter $r rfl rfl)
    | apply index_term (reenter $r rfl rfl)
    | apply write_term (reenter $r rfl rfl)
    | apply quantAt (reenter $r rfl rfl) (by kernel_rfl)
    | exact Binary.mk (noBits (reenter $r rfl rfl) (by kernel_rfl)) (noBits (reenter $r rfl rfl) (by kernel_rfl))
    | apply readColumn (reenter $r rfl rfl) (by kernel_rfl) (by kernel_rfl)
    | (apply local_term (reenter $r rfl rfl); readLeaf)
    | apply tagAt (reenter $r rfl rfl)
    | apply member_term (reenter $r rfl rfl)
    | apply union_term (reenter $r rfl rfl)
    | apply singletonAt (reenter $r rfl rfl)
    | apply emptyAt (reenter $r rfl rfl)
  ))


#print axioms requireUpdate
#print axioms updateAt
run_cmd audit ``requireUpdate
run_cmd audit ``updateAt
run_cmd audit ``singletonAt
run_cmd audit ``emptyAt
end F0029.Induction.Run
