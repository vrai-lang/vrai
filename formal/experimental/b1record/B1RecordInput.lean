import B1RecordPartition
import FlatSource

namespace B1.V1.Assembly
open Surface F0029 Receiver Strict

-- A method reads its actual pre-state. Initializers need neither a
-- receiver nor a dummy row in scope.
structure Input (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout) (env : Lex.Env)
    (init : Bool) (s : SourceSem.Env) (ρ : TypedTLA.ValEnv) : Prop extends Layout cs ctx l env where
  mode : env.receiver = !init
  locals : Typed env.vars s ρ l
  free : init = true → env.vars = [] ∧ s.self = none
  method : init = false → ∃ σ, Rel cs env.vars ctx l s ρ σ

structure Visible (cs : Columns) (env : Lex.Env) (Γ : Machine.Context) : Prop where
  locals : InScope env.vars Γ
  self : env.receiver = true → Γ "self" = some (packed cs)

-- The common part of the scalar ReadAt conclusions. It quantifies over
-- the lexical and measured readings and every related pre-state.
def Scalar (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout) (env : Lex.Env)
    (t : Table) (n m : Nat) (flat : Bool) (e : Expr) : Prop :=
  ∀ {s ρ σ v z}, env.fields = cs.map Column.binder →
    Lex.resolve n env false e = some v → measure t m false flat e = some z →
    Rel cs env.vars ctx l s ρ σ → z.height ≤ 256 →
    ∀ w, w ≠ some Machine.Shape.nat →
      ∃ code, Machine.expression l true (Flat.names env.vars) w e = some code ∧
        (∀ {Γ}, Receiver.Scope cs env.vars Γ → ∀ Φ, ∃ u, shapeOf v.kind = some u ∧
          Nonempty (Machine.ValueIn Φ Γ code u)) ∧ Flat.Runs ctx s ρ e v.kind z code

def Children (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout) (env : Lex.Env)
    (init : Bool) (t : Table) (n m : Nat) (flat : Bool) (r : Literal) : Prop :=
  init = false → ∀ x e, (x,some e) ∈ r.fs → Scalar cs ctx l env t n m flat e

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {n m : Nat} {t : Table} {init flat : Bool} {q : Size} {r : Literal}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}

theorem Layout.slot (a : Layout cs ctx l env) (i : Fin cs.length) :
    l.columns.lookup (cs.get i).key = some (cs.get i).slot ∧
    shapeOf (cs.get i).kind = some (cs.get i).slot ∧
    some (cs.get i).slot ≠ some Machine.Shape.nat := by
  have col := (Receiver.named a.schema.unique i (fun _ => (.bool false,.bool false))).2.1
  rw [a.schema.columns]
  refine ⟨col,?_⟩
  have ty := (a.schema.typed _ (cs.get_mem i)).2
  unfold Column.slot
  generalize (cs.get i).kind = k at ty ⊢
  generalize SourceSem.ofType _ _ = u at ty
  cases ty <;> exact ⟨rfl,by decide⟩

private theorem literal {e z} (ok : ((e matches .mk (.bool _) _) || (Lex.number e).isSome) = true)
    (size : measure t m false flat e = some z) : Flat.Slice e := by
  cases m with
  | zero => contradiction
  | succ m =>
    rcases Bool.or_eq_true_iff.mp ok with flag | num
    · split at flag <;> first | exact .bool _ _ | contradiction
    · unfold Lex.number at num
      split at num
      · exact .int _ _
      · contradiction
      · contradiction

theorem explicit {x e v z} (a : Input cs ctx l env init s ρ)
    (ih : Children cs ctx l env init t n m flat r)
    (basic : init = true → (e matches .mk (.bool _) _) || (Lex.number e).isSome)
    (mem : (x,some e) ∈ r.fs) (i : Fin cs.length) (hit : Lex.resolve n env false e = some v)
    (kind : v.kind = (cs.get i).kind) (size : measure t m false flat e = some z)
    (room : z.height ≤ 256)
    :
    ∃ code, Machine.expression l env.receiver (Flat.names env.vars)
        (some (cs.get i).slot) e = some code ∧
      (∀ {Γ}, Visible cs env Γ → Nonempty (Machine.Value Γ code (cs.get i).slot)) ∧
      Flat.Runs ctx s ρ e (cs.get i).kind z code := by
  obtain ⟨_,slot,safe⟩ := a.toLayout.slot i
  rw [← kind] at slot
  cases init with
  | true =>
    have child := Flat.derive (ctx := ctx) (literal (e := e) (basic rfl) size) hit size a.locals
    obtain ⟨code,read,proof,run⟩ := child.read 256 room env.receiver _ safe
    refine ⟨code,read,?_,kind ▸ run⟩
    intro Γ scope
    obtain ⟨_,eq,ev⟩ := proof scope.locals Machine.Signatures.empty
    cases Option.some.inj (eq.symm.trans slot)
    exact ev
  | false =>
    obtain ⟨σ,rel⟩ := a.method rfl
    obtain ⟨code,read,proof,run⟩ := ih rfl x e mem a.fields hit size rel room _ safe
    have recv : env.receiver = true := a.mode
    rw [recv]
    refine ⟨code,read,?_,kind ▸ run⟩
    intro Γ scope
    obtain ⟨_,eq,ev⟩ := proof ⟨scope.locals,scope.self recv⟩ Machine.Signatures.empty
    cases Option.some.inj (eq.symm.trans slot)
    exact ev

end B1.V1.Assembly
