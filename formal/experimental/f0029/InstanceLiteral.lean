import InstanceConstants
import Pipeline.Surface.Tr.FragmentBlocks
import Pipeline.Surface.Tr.Expr

/- The two local calls of Check.defineConsts for a fresh root Int
literal. No assumption that the earlier definition passes succeed. -/
namespace F0029.Instance.Literal
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (run_root compatible_self)
open Pipeline.Surface.Tr (Cx Tm tr trAt trDest bvAt)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option Elab.async false

structure Fresh (s : St) (k : String) (p : Span) : Prop where
  cur : s.cur = 0
  root : s.units[0]!.pre = ""
  subs : s.tySubst = []
  structs : s.genericStructs = {}
  types : s.genericTypes = {}
  untyped : s.constTys.get? k = none
  stack : s.constStack = []
  recording : s.record = true
  ordinary : s.synthetic = false
  mono : s.inMono = false
  occurrence : s.tyAt.get? (0,p.lo,p.hi) = none
  conversion : s.wantAt.get? (0,p.lo,p.hi) = none
  specialization : s.monoTy.get? ("",0,p.lo,p.hi) = none
  narrowing : s.monoWant.get? ("",0,p.lo,p.hi) = none

def typed (s : St) (k : String) : St :=
  {s with constTys := s.constTys.insert k .int}

def recorded (s : St) (p : Span) : St :=
  {s with
    tyAt := s.tyAt.insert (s.cur,p.lo,p.hi) .int
    typed := s.typed.push (s.units[s.cur]!.path,p,.int)}

private theorem pass {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

theorem declared {s k p d} (a : Fresh s k p)
    (hit : s.consts.get? k = some d) (here : d.unit = 0)
    {i r t} (ty : d.item.ty = .mk (.path ⟨[⟨"Int",i⟩],r⟩ []) t) :
    (constTy k d.item.name.span).run s = .ok (.int,typed s k) := by
  let busy := {s with constStack := k :: s.constStack}
  have read : (tyAt 99999 d.item.ty).run busy = .ok (.int,busy) := by
    rw [ty,show 99999 = 99998 + 1 from rfl,tyAt]
    dsimp only
    simp [scopedPath,scopedPath.go,List.head!,StateT.run_bind,bvType?,busy,
      a.cur,a.root,a.subs,a.structs,a.types]
    rfl
  have z : busy.cur = 0 := a.cur
  have inner := run_root _ _ _ _ z z read
  unfold constTy
  rw [show checkDepth = 99999 + 1 from rfl,constTyAt]
  dsimp only
  simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,a.untyped,
    a.stack,List.contains_nil,Bool.false_eq_true,↓reduceIte,hit,here]
  simp only [busy,a.stack] at inner
  rw [inner]
  simp only [typed,a.stack]
  rfl

theorem intAt {input : St} (d : Nat) (n : Int) (p : Span)
    (recording : input.record = true) (mono : input.inMono = false)
    (ordinary : input.synthetic = false) (cur : input.cur = 0)
    (occurrence : input.tyAt.get? (0,p.lo,p.hi) = none) :
    (exprAt (d+3) (.mk (.int n) p) (some .int)).run input =
      .ok ({ty := .int,lit := some n},recorded input p) := by
  have body : (exprBodyAt (d+1) (.mk (.int n) p) (some .int)).run input =
      .ok ({ty := .int, lit := some n},input) := by
    rw [exprBodyAt] <;> try simp
    rfl
  have inner : (exprInnerAt (d+2) (.mk (.int n) p) (some .int)).run input =
      .ok ({ty := .int,lit := some n},recorded input p) := by
    rw [exprInnerAt]
    dsimp only
    rw [StateT.run_bind,body,pass]
    simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,pure_bind,
      recorded,Check.unit,Expr.sp,recording,mono,ordinary,cur,occurrence,
      Bool.false_or,Bool.true_and,Bool.not_false,Bool.false_eq_true,↓reduceIte]
    rfl
  rw [exprAt,StateT.run_bind,inner,pass]
  have no : needsCoerce .int .int = false := by
    rw [needsCoerce.eq_def,ite_eq_left (beq_self_eq_true _)]
  have ne : (Check.Ty.int == .nat) = false := by decide
  simp only [expectedV,Expr.k,expectTy,compatible_self,no,coerce,narrowsToNat,ne,
    Bool.not_false,Bool.false_eq_true,↓reduceIte,StateT.run_bind,StateT.run_get,
    pure_bind,Bool.and_false,Bool.false_and]
  split <;> first | rfl | split <;> first | rfl | split <;> rfl

theorem literal {s k p} (a : Fresh s k p) (n : Int) (b : Bool) :
    let input := {typed s k with body := freshBody (.const b)}
    (expr (.mk (.int n) p) (some .int)).run input =
      .ok ({ty := .int,lit := some n},recorded input p) :=
  intAt 99997 n p a.recording a.mono a.ordinary a.cur a.occurrence

theorem value {s k p} (a : Fresh s k p) (n : Int) (b : Bool) :
    (inUnit 0 (withBody (freshBody (.const b)) (expr (.mk (.int n) p) (some .int)))).run
      (typed s k) = .ok ({ty := .int,lit := some n},recorded (typed s k) p) := by
  refine run_root _ _ _ _ a.cur a.cur ?_
  let input := {typed s k with body := freshBody (.const b)}
  have success (handler : Check.Diag → Check.M V) :
      (tryCatch (expr (.mk (.int n) p) (some .int)) handler).run input =
      pure ({ty := .int,lit := some n},recorded input p) := by
    change tryCatch ((expr (.mk (.int n) p) (some .int)).run input)
      (fun d => (handler d).run input) = _
    rw [literal a n b]
    rfl
  simp only [withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind]
  rw [success]
  rfl

def context (s : St) (k : String) (p : Span) : Cx :=
  {st := recorded (typed s k) p, unit := 0, fn := "", consts := [k]}

theorem sites {s k p} (a : Fresh s k p) :
    (context s k p).tyAtRec 0 p = some .int ∧ (context s k p).wantAtRec 0 p = none := by
  simp only [context,recorded,typed,Cx.tyAtRec,Cx.wantAtRec,a.cur,a.specialization,
    a.narrowing,a.conversion,Std.HashMap.get?_insert,beq_self_eq_true,↓reduceIte]
  exact ⟨rfl,rfl⟩

theorem translate {cx : Cx} {p : Span}
    (t : cx.tyAtRec cx.unit p = some .int) (w : cx.wantAtRec cx.unit p = none)
    (n : Int) (fuel : Nat) (Φ : TypedTLA.FnTyEnv) (Γ : TypedTLA.TyEnv) :
    trDest (fuel+3) Φ Γ cx .int .int (.mk (.int n) p) = .ok (Tm.intLit n) := by
  have plain : bvAt cx p = none := by rw [bvAt,t]; rfl
  have simple : tr (fuel+1) Φ Γ cx (.mk (.int n) p) = .ok ⟨.int,Tm.intLit n⟩ := by
    rw [tr,w]
    simp only [plain]
    rfl
  have checked : trAt (fuel+2) Φ Γ cx .int (.mk (.int n) p) = .ok (Tm.intLit n) := by
    rw [trAt]
    dsimp only
    rw [simple]
    rfl
    all_goals simp
  rw [trDest]
  simp only [Expr.sp,w,checked]
  rfl

theorem evaluate {s k p} (a : Fresh s k p) (n : Int) (fuel : Nat) :
    (trDest (fuel+3) .empty (fun _ => none) (context s k p) .int .int (.mk (.int n) p)).map
      (fun t => TypedTLA.evalM machineCfg .empty (fun _ => none) t.e) =
      .ok (Raw.literal n) := by
  rw [translate (cx := context s k p) (sites a).1 (sites a).2]
  exact congrArg Except.ok (Raw.literal_correct n)

end F0029.Instance.Literal
