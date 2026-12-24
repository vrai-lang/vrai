import FamilyLookups

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

def actorSet {Φ : FnTyEnv} {Γ : TyEnv} (n : Nat) : Tm Φ Γ (.set .atom) :=
  setLit .atom ((List.range n).map Tm.atomLit)

theorem actor_domain {Φ Γ} {cx : Cx} {i name xs p te} (d : Nat)
    (decl : cx.st.types[i]? = some ⟨name,.atoms xs⟩)
    (base : cx.st.atomBases = [])
    (bound : cx.patTyRec cx.unit p = some (.def_ i)) :
    binderDom (d+3) Φ Γ cx p (.type te) =
      .ok (⟨.set .atom,actorSet xs.length⟩,.def_ i,true) := by
  rw [binderDom, bound]
  dsimp only
  rw [typeDom,decl]
  dsimp only
  rw [tyDom,decl,base]
  simp [actorSet]
  rfl

run_cmd Induction.audit ``actor_domain
theorem actor_choice {Φ Γ} {cx : Cx} {i name xs p te} (d : Nat)
    (decl : cx.st.types[i]? = some ⟨name,.atoms xs⟩)
    (base : cx.st.atomBases = [])
    (bound : cx.patTyRec cx.unit p = some (.def_ i))
    {F : TyEnv → Type} (alg : Alg Φ F) (out : Out Φ F)
    (x : Ident) (q z : Span) (body : _root_.Surface.AnyBody) :
    trAny (d+4) Φ Γ cx F alg out [varBinder x q p te z] body =
      (do
        let a ← trAny (d+3) Φ (Γ.extend (cx.name x.text) .atom) (cx.bind x.text)
          F alg out [] body
        return alg.oneOf (cx.name x.text) (actorSet xs.length) a) := by
  rw [trAny.eq_def]
  simp only [varBinder,mapsBinder,_root_.Surface.Pattern.sp]
  rw [actor_domain (te := te) d decl base bound]
  rfl

run_cmd Induction.audit ``actor_choice

end F0029.Family.Decl
