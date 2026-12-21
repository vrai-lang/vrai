import ScalarGlobals
import ModelResolve

namespace B1.V1.Strict
open Surface F0029.Machine
open F0029 hiding Term
open SourceSem (Res)
open TypedTLA (ValEnv EvalRes)

-- There is no result constructor for unsupported evaluation or fuel exhaustion.
inductive Related (k : Lex.Kind) : Res SourceSem.Val → EvalRes → Prop
  | ok {u v} : Same k u v → Related k (.ok u) (.ok v)
  | fault : Related k .fault .err

def equalAt : Lex.Kind → SourceSem.Val → TypedTLA.Val → Bool
  | .int, .int i, .int j => i == j
  | .flag, .bool i, .bool j => i == j
  | _, _, _ => false

theorem equalAt_iff {k u v} : equalAt k u v = true ↔ Same k u v := by
  constructor
  · intro h
    unfold equalAt at h
    split at h
    · cases eq_of_beq h; exact .int _
    · cases eq_of_beq h; exact .flag _
    · contradiction
  · intro h
    cases h <;> simp [equalAt]

-- One positional child with its formal, expected shape and recursive translation.
structure Child where
  id : Ident
  ty : TypeExpr
  sp : Span
  kind : Lex.Kind
  shape : Machine.Shape
  arg : Expr
  term : Term

def Child.param (a : Child) := Param.mk a.id a.ty a.sp
def Child.formal (a : Child) := (a.id.text,a.shape)
def Child.input (a : Child) := Arg.mk none a.arg
def Child.binding (a : Child) := (a.id.text,Term.ascribe a.shape a.term)
def Child.binder (a : Child) : Lex.Binder := ⟨a.id.text,a.id.span,a.kind⟩

def shapeOf : Lex.Kind → Option Machine.Shape
  | .flag => some .bool
  | .int => some .int
  | .record => none

structure ReaderAt where
  fuel : Nat
  layout : Machine.Layout
  receiver : Bool
  locals : List String

def ReaderAt.read (r : ReaderAt) := visit r.fuel r.layout r.receiver r.locals

structure Ready (r : ReaderAt) (a : Child) : Prop where
  legal : Lex.allowed a.id.text = true
  scalar : Lex.scalar a.ty = some a.kind
  expected : shapeOf a.kind = some a.shape
  visit : r.read (some a.shape) a.arg = some a.term

abbrev Bindings := List (String × Term)
def hide (xs : Bindings) (b : Term) :=
  xs.foldr (fun (x,v) rest => Term.bind (temp x) v rest) b
def reveal (xs : Bindings) (b : Term) :=
  xs.foldr (fun (x,_) rest => Term.bind x (.name (temp x)) rest) b
def inlineCall (xs : Bindings) (f : Machine.Function) :=
  hide xs (reveal xs (.ascribe f.result f.body))

variable {r : ReaderAt} {as : List Child}

private theorem readList (ready : ∀ a ∈ as, Ready r a) :
    ((as.map Child.formal).zip (as.map Child.input)).mapM (m := Option) (fun
       | ((x,t),.mk none a) => do return (x,Term.ascribe t (← r.read (some t) a))
       | _ => none) = some (as.map Child.binding) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp ready
    rw [List.map_cons,List.map_cons,List.zip_cons_cons,List.mapM_cons,ih rest]
    simp [Child.formal,Child.input,one.visit,Child.binding]

theorem translate (ready : ∀ a ∈ as, Ready r a) {f : Machine.Function}
    (params : f.params = as.map Child.formal) :
    applyFn (visit r.fuel) r.layout r.receiver r.locals f (as.map Child.input) =
      some (inlineCall (as.map Child.binding) f) := by
  unfold applyFn
  rw [params]
  simp only [List.length_map,beq_self_eq_true,guard,Option.pure_def]
  erw [readList ready]
  rfl

structure At where
  ctx : SourceSem.Ctx
  env : SourceSem.Env
  fuel : Nat
  depth : Nat
  calls : Calls

def At.source (p : At) (a : Child) := SourceSem.eval p.fuel p.ctx p.env a.arg
def At.machine (p : At) (ρ : ValEnv) (a : Child) := a.term.evalIn p.depth p.calls ρ
def At.actuals (p : At) (as : List Child) :=
  SourceSem.mapM' (fun a => SourceSem.eval p.fuel p.ctx p.env (SourceSem.argValue a))
    (as.map Child.input)

-- The executable form of the child hypotheses. Only reached children
-- are compared. A mismatch or gap has no witness, even opposite .err.
inductive Observation
  | values (us : List SourceSem.Val) (vs : Values)
  | fault

def children (p : At) (ρ : ValEnv) : List Child → Option Observation
  | [] => some (.values [] [])
  | a :: as =>
    match p.source a, p.machine ρ a with
    | .ok u, .ok v => do
      guard (equalAt a.kind u v)
      match ← children p (ρ.extend (temp a.id.text) v) as with
      | .values us vs => return .values (u :: us) ((a.binder,v) :: vs)
      | .fault => return .fault
    | .fault, .err => some .fault
    | _, _ => none

variable {p : At} {ρ : ValEnv}

-- Use the usual structural IH on aligned callers. Only hidden names
-- change during the first fold, never the source caller or its bindings.
theorem children_of_ih {bs} (align : Aligned bs p.env ρ)
    (ih : ∀ a ∈ as, ∀ xs, Aligned bs p.env (stage ρ xs) →
      Related a.kind (p.source a) (p.machine (stage ρ xs) a)) :
    ∃ o, children p ρ as = some o := by
  induction as generalizing ρ with
  | nil => exact ⟨_,rfl⟩
  | cons a as tail =>
    obtain ⟨head,more⟩ := List.forall_mem_cons.mp ih
    have h : Related a.kind (p.source a) (p.machine ρ a) := head [] align
    rw [children]
    generalize p.source a = left, p.machine ρ a = right at h ⊢
    cases h with
    | fault => exact ⟨_,rfl⟩
    | @ok u v same =>
      obtain ⟨o,next⟩ := tail (align.staged [(a.id.text,v)])
        (fun b hb xs => more b hb ((a.id.text,v) :: xs))
      cases o <;> simp [stage] at next <;>
        simp [guard,equalAt_iff.mpr same,next]

end B1.V1.Strict
