import LeafDeclaration

namespace B1.V1.Leaf
open Surface F0029 Strict
open Machine (Shape)

-- Each positional occurrence is paired with its original formal, its
-- lexical reading and its cost. No target terms or values occur here.
inductive Inputs (env : Lex.Env) (table : Table) (flat : Bool) (m : Nat) :
    List Param → List Arg → List Size → Prop
  | nil : Inputs env table flat m [] [] []
  | cons {x : Ident} {t sp e n} {v : Lex.Value} {q ps es qs} :
      Lex.allowed x.text = true → Lex.scalar t = some v.kind →
      Flat.Slice e → Lex.resolve n env false e = some v →
      measure table m false flat e = some q → Inputs env table flat m ps es qs →
      Inputs env table flat m (.mk x t sp :: ps) (.mk none e :: es) (q :: qs)

structure Caller where
  atCall : At
  env : Lex.Env
  layout : Machine.Layout
  recv : Bool
  visits : Nat
  values : TypedTLA.ValEnv

def Caller.reader (p : Caller) : ReaderAt := ⟨p.visits,p.layout,p.recv,Flat.names p.env.vars⟩
def Caller.Aligned (p : Caller) := Typed p.env.vars p.atCall.env p.values p.layout

structure Argument (p : Caller) (a : Child) : Prop where
  ready : Ready p.reader a
  evidence : Flat.Evidence p.env.vars a.kind a.term
  staged : ∀ xs, Related a.kind (p.atCall.source a)
    (p.atCall.machine (stage p.values xs) a)

variable {p : Caller} {as : List Child}

private theorem scalarShape {t k} (ty : Lex.scalar t = some k) :
    ∃ shape, shapeOf k = some shape ∧ some shape ≠ some Shape.nat := by
  unfold Lex.scalar at ty
  split at ty
  · cases ty; exact ⟨.int,rfl,by decide⟩
  · split at ty
    · cases ty; exact ⟨.bool,rfl,by decide⟩
    · contradiction

theorem Inputs.build {table flat m ps es qs} (inputs : Inputs p.env table flat m ps es qs)
    (align : p.Aligned)
    (room : ∀ q ∈ qs, q.height ≤ p.visits ∧ 2 * q.expanded + 12 ≤ p.atCall.fuel) :
    ∃ as : List Child, ps = as.map Child.param ∧ es = as.map Child.input ∧ ∀ a ∈ as, Argument p a := by
  induction inputs with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | @cons x t sp e n v q ps es qs legal scalar slice lex cost _ ih =>
    obtain ⟨⟨hd,hn⟩,later⟩ := List.forall_mem_cons.mp room
    obtain ⟨as,rfl,rfl,tail⟩ := ih later
    obtain ⟨shape,kind,nw⟩ := scalarShape scalar
    have read := Flat.derive (ctx := p.atCall.ctx) slice lex cost align
    obtain ⟨term,hit,proof,_⟩ := read.read p.visits hd p.recv _ nw
    let a : Child := ⟨x,t,sp,v.kind,shape,e,term⟩
    refine ⟨a :: as,rfl,rfl,List.forall_mem_cons.mpr ⟨⟨⟨legal,scalar,kind,hit⟩,proof,?_⟩,tail⟩⟩
    intro xs
    have staged := Flat.derive (ctx := p.atCall.ctx) slice lex cost (Typed.staged align xs)
    obtain ⟨term',eq,_,run⟩ := staged.read p.visits hd p.recv _ nw
    cases Option.some.inj (hit.symm.trans eq)
    exact run p.atCall.fuel (by omega) p.atCall.depth p.atCall.calls

-- A static inhabitant of the signature, independent of the runtime
-- actuals. It supplies body evidence even for an always-faulting call.
theorem inhabit (args : ∀ a ∈ as, Argument p a) :
    ∃ us vs, Parameters (as.map Child.param) us vs ∧ vars vs = as.map Child.binder ∧
      formalHints (vars vs) = as.map Child.formal := by
  induction as with
  | nil => exact ⟨[],[],.nil,rfl,rfl⟩
  | cons a as ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp args
    obtain ⟨us,vs,params,names,hints⟩ := ih rest
    have value : ∃ u v, Same a.kind u v := by
      have ty := head.ready.scalar
      unfold Lex.scalar at ty
      split at ty
      · rw [← Option.some.inj ty]; exact ⟨_,_,.int 0⟩
      · split at ty
        · rw [← Option.some.inj ty]; exact ⟨_,_,.flag false⟩
        · contradiction
    obtain ⟨u,v,same⟩ := value
    refine ⟨u :: us,(a.binder,v) :: vs,.cons head.ready.legal head.ready.scalar same params,
      congrArg (a.binder :: ·) names,?_⟩
    change (a.id.text,(shapeOf a.kind).getD .bool) :: formalHints (vars vs) =
      a.formal :: as.map Child.formal
    rw [hints,head.ready.expected]
    rfl

end B1.V1.Leaf
