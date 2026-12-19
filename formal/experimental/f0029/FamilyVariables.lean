import FamilyChoiceTr

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

def variableAt {Φ : FnTyEnv} {Γ : TyEnv} {v t} (h : Γ v = some t) : Tm Φ Γ t :=
  ⟨.var v,.var h⟩

theorem var_ok {Γ : TyEnv} {x t} (Φ : FnTyEnv) (h : Γ x = some t) :
    Tm.var x = .ok (⟨t,variableAt h⟩ : STm Φ Γ) := by
  unfold Tm.var
  split
  · rename_i eq
    rw [h] at eq
    cases eq
    rfl
  · rename_i eq
    rw [h] at eq
    contradiction

theorem self_ok {cx : Cx} {Γ : TyEnv} {x t p} (Φ : FnTyEnv) (d : Nat)
    (coerce : cx.wantAtRec cx.unit p = none) (recv : cx.self = some x) (var : Γ x = some t) :
    tr (d+1) Φ Γ cx (.mk .selfValue p) = .ok ⟨t,variableAt var⟩ := by
  rw [tr.eq_def]
  simp only [coerce,recv]
  exact var_ok Φ var

theorem local_ok {cx : Cx} {Γ : TyEnv} {name : Ident} {x t p q} (Φ : FnTyEnv) (d : Nat)
    (coerce : cx.wantAtRec cx.unit p = none)
    (res : cx.resAtRec cx.unit q = some (.local_ name.text))
    (loc : cx.locals.lookup name.text = some x) (var : Γ x = some t) :
    tr (d+2) Φ Γ cx (localExpr name q p) = .ok ⟨t,variableAt var⟩ := by
  rw [tr.eq_def]
  simp only [localExpr,coerce]
  rw [trPath.eq_def]
  simp only [Cx.res,res,Bind.bind,Except.bind,pure,Except.pure,loc]
  exact var_ok Φ var

theorem atom_arg {cx : Cx} {Γ : TyEnv} {name : Ident} {x p q i} (Φ : FnTyEnv) (d : Nat)
    (coerce : cx.wantAtRec cx.unit p = none)
    (res : cx.resAtRec cx.unit q = some (.local_ name.text))
    (loc : cx.locals.lookup name.text = some x) (var : Γ x = some .atom) :
    trDest (d+4) Φ Γ cx (.def_ i) .atom (localExpr name q p) = .ok (variableAt var) := by
  rw [trDest.eq_def]
  have no : cx.wantAtRec cx.unit (localExpr name q p).sp = none := coerce
  simp only [no,natNested,mentionsNat,natDest,Option.isSome,Bind.bind,Except.bind,pure,Except.pure]
  rw [trAt.eq_def]
  dsimp only
  rw [local_ok Φ d coerce res loc var]
  rfl

run_cmd Induction.audit ``atom_arg
end F0029.Family.Decl
