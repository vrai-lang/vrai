import SpecializationSchedule
import Pipeline.Constrained

/-! The signature and recording obligations are about one run at a time.
No side condition mentions a translated term, evaluation or verdict. -/
namespace Independence
open Surface Pipeline.Surface.Tr

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- Source-indexed dependency list. Different specializations of the
same expression can have different types and conversion requirements. -/
inductive Sites : Expr → Type
  | path (name : String) (t : Check.Ty) (w : Option Check.Ty) (rule : Conversion t w) :
      Sites (.mk (.path p) sp)
  | flag : Sites (.mk (.bool b) sp)
  | block : Sites e → Sites (.mk (.block (.mk [] e b)) sp)
  | branch (t : Check.Ty) (ground : Ground t) : Sites c → Sites a → Sites b →
      Sites (.mk (.if_ c (.mk [] a bs) (some b)) sp)

def wants (x : Cx) (sp : Span) (w : Option Check.Ty) : Prop :=
  x.st.monoWant.get? (x.key,x.unit,sp.lo,sp.hi) = w ∧
    x.st.wantAt.get? (x.unit,sp.lo,sp.hi) = none

def typed (x : Cx) (sp : Span) (t : Check.Ty) : Prop :=
  x.st.monoTy.get? (x.key,x.unit,sp.lo,sp.hi) = some t

def Sites.recorded (x : Cx) : {e : Expr} → Sites e → Prop
  | .mk (.path p) sp, .path name t w _ =>
    x.st.monoRes.get? (x.key,x.unit,p.span.lo,p.span.hi) = some (.local_ name) ∧
    typed x sp t ∧ wants x sp w
  | .mk _ sp, .flag => wants x sp none
  | .mk _ sp, .block e => wants x sp none ∧ e.recorded x
  | .mk _ sp, .branch t _ c a b =>
    typed x sp t ∧ wants x sp none ∧ c.recorded x ∧ a.recorded x ∧ b.recorded x

theorem wants.read (h : wants x sp w) : x.wantAtRec x.unit sp = w := by
  rw [Cx.wantAtRec,h.1,h.2]
  cases w <;> rfl

theorem typed.read (h : typed x sp t) : x.tyAtRec x.unit sp = some t := by
  rw [Cx.tyAtRec,h]
  rfl

theorem Sites.reads (d : Sites e) (a : d.recorded x) (b : d.recorded y) : Reads x y e := by
  induction d with
  | path name t w rule =>
    rw [recorded] at a b
    refine .path (name := name) rule ⟨?_,a.2.1.read,a.2.2.read⟩ ⟨?_,b.2.1.read,b.2.2.read⟩
    · rw [Cx.resAtRec,a.1]; rfl
    · rw [Cx.resAtRec,b.1]; rfl
  | flag =>
    rw [recorded] at a b
    exact .flag a.read b.read
  | block _ ih =>
    rw [recorded] at a b
    exact .block a.1.read b.1.read (ih a.2 b.2)
  | branch _ g _ _ _ ic ia ib =>
    rw [recorded] at a b
    exact .branch g a.1.read b.1.read a.2.1.read b.2.1.read
      (ic a.2.2.1 b.2.2.1) (ia a.2.2.2.1 b.2.2.2.1) (ib a.2.2.2.2 b.2.2.2.2)

structure Profile where
  key : String
  unit : Nat
  fn : FnItem
  params : List Check.Ty
  result : Check.Ty
  inputs : ∀ t ∈ params, Ground t
  output : Ground result
  tail : Expr
  span : Span
  body : fn.body = .mk [] tail span
  sites : Sites tail

def names (f : FnItem) := f.params.map fun (.mk x _ _) => x.text

def context (s : Check.St) (k : String) (u : Nat) (f : FnItem) : Cx :=
  { st := s, key := k, unit := u, fn := f.name.text, locals := (names f).map fun x => (x,x) }

structure Profile.Present (p : Profile) (s : Check.St) : Prop where
  source : s.fnDefs.get? p.key = some (p.fn,p.unit)
  signature : s.callables.get? p.key = some (.fn p.params p.result)
  writes : p.sites.recorded (context s p.key p.unit p.fn)

/-- The production block translator before inlineFn may check the result
a second time. Return the complete expression or the exact refusal. -/
def translate (s : Check.St) (k : String) (fuel : Nat) : E TypedTLA.Expr := do
  let some (f,u) := s.fnDefs.get? k | throw s!"missing definition {k}"
  let some (.fn ps ret) := s.callables.get? k | throw s!"missing signature {k}"
  let x := context s k u f
  let types := (names f).zip (← ps.mapM x.lay)
  let Γ : TypedTLA.TyEnv := fun v => types.lookup v
  let .mk stmts tail _ := f.body
  return (← trBlockAt fuel .empty Γ x (← x.lay ret) stmts tail).e

private theorem layouts (x y : Cx) (ps : List Check.Ty) (h : ∀ t ∈ ps, Ground t) :
    ps.mapM x.lay = ps.mapM y.lay := by
  induction ps with
  | nil => rfl
  | cons t ts ih =>
    rw [List.mapM_cons,List.mapM_cons,(h t (by simp)).layout x y,
      ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]

theorem Profile.stable {p : Profile} (a : p.Present s) (b : p.Present t) (fuel : Nat) :
    translate s p.key fuel = translate t p.key fuel := by
  let x := context s p.key p.unit p.fn
  let y := context t p.key p.unit p.fn
  have reads : Reads x {x with st := t} p.tail := p.sites.reads a.writes b.writes
  have code (Γ : TypedTLA.TyEnv) (τ : TypedTLA.Ty) :
      trBlockAt fuel .empty Γ x τ [] p.tail = trBlockAt fuel .empty Γ y τ [] p.tail :=
    blockAt (reads.translate .empty Γ) fuel τ
  have inputs := layouts x y p.params p.inputs
  have output := p.output.layout x y
  dsimp only [x,y] at code inputs output
  simp only [translate,a.source,b.source,a.signature,b.signature,p.body,inputs,output,code]

variable {α : Type} {b : Batch α} {profile : α → Profile} {xs ys : List α} {a : α}

def Batch.code (b : Batch α) (xs : List α) (key : String) (fuel : Nat) : E TypedTLA.Expr := do
  let s ← (b.check xs).mapError (·.msg)
  translate s key fuel

/-- A common request suffices. The orders may be unrelated and either
side may contain arbitrary duplicates and additional instantiations. -/
theorem independent (cert : b.Certified (fun i => (profile i).Present))
    (left : a ∈ xs) (right : a ∈ ys) (fuel : Nat) :
    b.code xs (profile a).key fuel = b.code ys (profile a).key fuel := by
  obtain ⟨s,l,ps⟩ := cert.member left
  obtain ⟨t,r,pt⟩ := cert.member right
  rw [Batch.code,Batch.code,l,r]
  exact Profile.stable ps pt fuel

/-- Observe a fixed original request in an arbitrary enclosing core
model. Preserve the successor list (including refusal), its error bit,
and both decision procedures as well as evaluation at any environment. -/
def observeCode (ρ : TypedTLA.ValEnv) (plug : TypedTLA.Expr → Pipeline.Model)
    (code : E TypedTLA.Expr) := code.map fun e =>
  let m := plug e
  (m.ev ρ e, m.evA (fun _ => none) m.init, m.evA ρ m.next,
    Pipeline.verifyCN m, Pipeline.refuteCB m, Pipeline.SafeC m)

theorem observations (cert : b.Certified (fun i => (profile i).Present))
    (left : a ∈ xs) (right : a ∈ ys) (fuel : Nat) (ρ : TypedTLA.ValEnv)
    (plug : TypedTLA.Expr → Pipeline.Model) :
    observeCode ρ plug (b.code xs (profile a).key fuel) =
      observeCode ρ plug (b.code ys (profile a).key fuel) := by
  rw [independent cert left right]

end Independence
