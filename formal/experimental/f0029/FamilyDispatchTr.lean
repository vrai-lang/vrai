import FamilyAlternatives

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 550000
set_option Elab.async false

variable {Γ : TyEnv} {S : TypedTLA.Ty} {cx : Cx} {d : Nat}

def Arms (cx : Cx) (d : Nat) (es : List SExpr) (as : List (Ta .empty Γ S)) :=
  es.mapM (trA d .empty Γ cx (fun Δ => Ta .empty Δ S) (Alg.act .empty S) (Out.top S)) = Except.ok as

theorem Arms.nil : Arms (Γ := Γ) (S := S) cx d [] [] := rfl

theorem Arms.cons {e es} {a : Ta .empty Γ S} {as}
    (head : Act cx d e a) (tail : Arms cx d es as) : Arms cx d (e :: es) (a :: as) := by
  unfold Arms at *
  unfold Act at head
  rw [List.mapM_cons,head,tail]
  rfl

theorem many_arms {es p} {as : List (Ta .empty Γ S)}
    (arms : Arms cx d es as) :
    Act cx (d+2) (.mk (.any [] (.arms es)) p) (Ta.any as) := by
  unfold Act
  unfold Arms at arms
  rw [trA.eq_def]
  dsimp only
  rw [trAny.eq_def]
  simp only [arms]
  rfl

theorem nested_choice {i name xs n} (a : Family.Decl.Arm)
    (decl : cx.st.types[i]? = some ⟨name,.atoms xs⟩)
    (base : cx.st.atomBases = [])
    (bound : cx.patTyRec cx.unit a.p = some (.def_ i)) (size : xs.length = n)
    {u : Ta .empty (Γ.extend (cx.name a.x.text) .atom) S}
    (body : Act (cx.bind a.x.text) (d+1) a.tail u) :
    Act cx (d+5) (.mk (.any [varBinder a.x a.q a.p a.te a.z]
        (.block (.mk [] a.tail a.inner))) a.step)
      (Ta.oneOf (cx.name a.x.text) (actorSet n) u) := by
  subst n
  unfold Act at *
  rw [trA.eq_def]
  dsimp only
  rw [actor_choice (cx := cx) (te := a.te) d decl base bound]
  simp only [trAny.eq_def (d+3),trBlockA.eq_def (d+2),body]
  rfl

theorem step_body {s k} (f : _root_.Surface.FnItem)
    (self : f.selfParam.isSome = true) {u : Ta .empty Γ S}
    (body : BlockAct (nextCx s k f.name.text) 1000 f.body u) :
    stepActOf s S (f,0,k) Γ true = .ok u := by
  have enter : Cx.checkedState {st := s,unit := 0,key := k,fn := f.name.text,stack := [f.name.text]} f =
      .ok (nextCx s k f.name.text) := by
    simp only [Cx.checkedState,Cx.bindState]
    cases eq : f.selfParam with
    | none => rw [eq] at self; contradiction
    | some _ => simp [nextCx]; rfl
  simp only [stepActOf,stepIn,↓reduceIte,enter,Bind.bind,Except.bind]
  unfold BlockAct at body
  cases h : f.body <;> rw [h] at body <;> exact body

theorem global_call {k f id p q} {m : Ident}
    (method : cx.resAtRec cx.unit m.span = some (.fn k))
    (defn : cx.st.fnDefs.get? k = some ((f : _root_.Surface.FnItem),0))
    (kind : f.kind = .action)
    (signature : cx.st.callables.get? k = some (.action [.def_ id] (.def_ id)))
    (self : f.selfParam.isSome = true) (params : f.params = [])
    (op : cx.st.fxOps.lookup k = none) (stack : cx.stack.contains k = false)
    (layout : cx.lay (.def_ id) = .ok S)
    (no : cx.wantAtRec cx.unit p = none) (recv : cx.self = some "self")
    (state : Γ "self" = some S) {u : Ta .empty Γ S}
    (body : BlockAct (inside cx k f.name.text "self") d f.body u) :
    Act cx (d+3) (send p m [] q) u := by
  have hit : calledAction cx (send p m [] q) = some (k,some (.mk .selfValue p),[]) := by
    simp only [calledAction,send,method,defn,kind]
    rfl
  have act : actionOf cx k = .ok (f,0,[.def_ id],.def_ id) := by
    simp only [actionOf,defn,signature]
    rfl
  unfold Act
  rw [trA.eq_def]
  unfold send at hit ⊢
  simp only [hit]
  rw [inlineA.eq_def]
  obtain ⟨_,has⟩ := Option.isSome_iff_exists.mp self
  unfold BlockAct at body
  cases h : f.body with
  | mk stmts e sp =>
    rw [h] at body
    simp only [act,Bind.bind,Except.bind,op,Option.isSome,stack,
      Bool.false_eq_true,↓reduceIte,List.mapM_cons,List.mapM_nil,layout,
      pure,Except.pure,natDest,h,has,params]
    rw [self_ok .empty d no recv state]
    simp only [bindParamsA.eq_def (d+1)]
    exact body

run_cmd Induction.audit ``Arms.cons
run_cmd Induction.audit ``many_arms
run_cmd Induction.audit ``nested_choice
run_cmd Induction.audit ``step_body
run_cmd Induction.audit ``global_call
end F0029.Family.Decl
