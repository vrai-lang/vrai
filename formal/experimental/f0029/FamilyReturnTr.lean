import FamilyPairTr

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

theorem guarded_return {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {d : Nat}
    {ts test args fields base outer} {path : _root_.Surface.Path}
    {τ S : TypedTLA.Ty} {v : Tm Φ Γ τ} {c : Tm Φ Γ .bool}
    (eq : τ = S)
    (guard : trAt (d+2) Φ Γ cx .bool test = .ok c)
    (value : Term cx d (.mk (.struct path args fields base) outer) v) :
    trBlockA (d+3) Φ Γ cx (fun γ => Ta Φ γ S) (Alg.act Φ S) (Out.top S)
      [.require test ts] (.mk (.struct path args fields base) outer) =
      .ok (Ta.req c (Ta.ret (v.cast eq))) := by
  subst S
  unfold Term at value
  rw [trBlockA.eq_def]
  simp only [guard,Bind.bind,Except.bind]
  rw [trBlockA.eq_def]
  dsimp only
  rw [trA.eq_def]
  simp only [value,Bind.bind,Except.bind,Out.top,as_type]
  rfl

run_cmd Induction.audit ``guarded_return
end F0029.Family.Decl
