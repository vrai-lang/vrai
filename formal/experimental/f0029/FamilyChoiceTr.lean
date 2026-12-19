import FamilyDomain

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

structure Arm where
  x : Ident
  q : Span
  p : Span
  te : _root_.Surface.TypeExpr
  z : Span
  tail : _root_.Surface.Expr
  inner : Span
  step : Span
  outer : Span

def Arm.body (a : Arm) : _root_.Surface.Block :=
  .mk [] (.mk (.any [varBinder a.x a.q a.p a.te a.z]
    (.block (.mk [] a.tail a.inner))) a.step) a.outer

def arm? : _root_.Surface.Block → Option Arm
  | .mk [] (.mk (.any [.mk (.mk (.path ⟨[x],q⟩) p) (.type te) z]
      (.block (.mk [] tail inner))) step) outer => some ⟨x,q,p,te,z,tail,inner,step,outer⟩
  | _ => none

def nextCx (s : Check.St) (key fn : String) : Cx :=
  {st := s, unit := 0, key, fn, self := some "self", stack := [fn]}

def armTail (S : TypedTLA.Ty) (Γ : TyEnv) (cx : Cx) (a : Arm) :=
  trA 995 .empty (Γ.extend (cx.name a.x.text) .atom) (cx.bind a.x.text)
    (fun Δ => Ta .empty Δ S) (Alg.act .empty S) (Out.top S) a.tail

theorem arm_step {s : Check.St} {i name xs} (S : TypedTLA.Ty) (Γ : TyEnv) (a : Arm)
    (f : _root_.Surface.FnItem) (k : String)
    (self : f.selfParam.isSome = true) (body : f.body = a.body)
    (decl : s.types[i]? = some ⟨name,.atoms xs⟩)
    (base : s.atomBases = [])
    (bound : (nextCx s k f.name.text).patTyRec 0 a.p = some (.def_ i))
    (n : Nat) (size : xs.length = n) :
    let cx := nextCx s k f.name.text
    stepActOf s S (f,0,k) Γ true = (do
      return Ta.oneOf (cx.name a.x.text) (actorSet n) (← armTail S Γ cx a)) := by
  subst n
  let cx := nextCx s k f.name.text
  have enter : Cx.checkedState {st := s,unit := 0,key := k,fn := f.name.text,stack := [f.name.text]} f =
      .ok cx := by
    simp only [Cx.checkedState,Cx.bindState]
    cases eq : f.selfParam with
    | none => rw [eq] at self; contradiction
    | some _ => simp [cx,nextCx]; rfl
  simp only [stepActOf,stepIn,↓reduceIte,enter,Bind.bind,Except.bind,body,Arm.body]
  rw [trBlockA.eq_def]
  dsimp only
  rw [trA.eq_def]
  dsimp only
  rw [actor_choice (cx := cx) (te := a.te) 994 decl base bound]
  simp only [trAny.eq_def 997, trBlockA.eq_def 996]
  rfl

run_cmd Induction.audit ``arm_step

structure TranslationState (s t : Check.St) : Prop where
  types : s.types = t.types
  opaqueEq : s.opaqueTys = t.opaqueTys
  definitions : s.fnDefs = t.fnDefs
  calls : s.callables = t.callables
  ops : s.fxOps = t.fxOps
  derived : s.derived = t.derived
  effects : s.effects = []

def completed (t : Check.St) (last : Log) (id : Nat) (h : Frame.Header) :=
  clearEffects (lowered id (putLog t last) h.init h.next h.invs)

theorem complete_tables (t : Check.St) (last : Log) (id : Nat) (h : Frame.Header) :
    TranslationState (completed t last id h) t := by
  have fold (rs : List Frame.Ref) (s : Check.St) (a : TranslationState (clearEffects s) t) :
      TranslationState (clearEffects (rs.foldl recordRef s)) t := by
    induction rs generalizing s with
    | nil => exact a
    | cons r rs ih =>
      exact ih (recordRef s r) ⟨a.types,a.opaqueEq,a.definitions,a.calls,a.ops,a.derived,rfl⟩
  apply fold h.invs (after id (putLog t last) h.init h.next)
  have one {s : Check.St} (a : TranslationState (clearEffects s) t) (r : Frame.Ref) :
      TranslationState (clearEffects (recordRef s r)) t :=
    ⟨a.types,a.opaqueEq,a.definitions,a.calls,a.ops,a.derived,rfl⟩
  have ty {s : Check.St} (a : TranslationState (clearEffects s) t) :
      TranslationState (clearEffects {s with stateTy := some (.def_ id)}) t :=
    ⟨a.types,a.opaqueEq,a.definitions,a.calls,a.ops,a.derived,rfl⟩
  have b : TranslationState (clearEffects (putLog t last)) t :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ty (one (one b h.init) h.next)

end F0029.Family.Decl
