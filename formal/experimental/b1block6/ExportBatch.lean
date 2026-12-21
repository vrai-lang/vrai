import ScalarResidual
import FieldGraphs

namespace B1.V1.Receiver.Batch
open Surface F0029 Strict Tests

-- Static facts about a projection of a method, separate from production.
structure Site where
  e : Expr
  kind : Lex.Kind
  lexical : Nat
  scan : Nat
  offset : Nat

def Site.cost (a : Site) (d : Data) :=
  (measure (prices d.h) a.scan false true a.e).getD leaf

def Site.refs (a : Site) (d : Data) (bs : Lex.Names) :=
  ((Lex.resolve a.lexical (globalsEnv d.h d.cs bs) false a.e).map Lex.Value.uses).getD []

def Site.Paid (a : Site) (d : Data) (bs : Lex.Names) (root : Size) : Prop :=
  Lex.resolve a.lexical (globalsEnv d.h d.cs bs) false a.e = some ⟨a.kind,a.refs d bs⟩ ∧
  measure (prices d.h) a.scan false true a.e = some (a.cost d) ∧
  statementFree a.lexical a.e = true ∧ 0 < a.offset ∧
  (a.cost d).height + a.offset ≤ root.height ∧
  (a.cost d).expanded + a.offset ≤ root.expanded

instance (a d bs root) : Decidable (Site.Paid a d bs root) := by
  unfold Site.Paid
  infer_instance

def Room (root : Size) := root.height ≤ 256 ∧ 2 * root.expanded + 12 ≤ SourceSem.budget

variable {d : Data} {q : Candidate} {l : Machine.Layout} {xs : List Pass.Entry}
    {root : Size} {a : Site} {bs : Lex.Names}

def Library (d : Data) (l : Machine.Layout) (xs : List Pass.Entry) :=
  ∀ {p : Machine.Layout}, p.functions = l.functions → ∀ bs,
    Prefix d.ctx p (globalsEnv d.h d.cs bs) (prices d.h) xs

def Site.Code (a : Site) (d : Data) (l : Machine.Layout) (bs : Lex.Names)
    (w : Option Machine.Shape) (t : Machine.Term) :=
  Emitted d.cs d.ctx l bs a.e a.kind (a.cost d) 256 w t

theorem Site.Paid.emit {p : Machine.Layout} {s ρ σ w}
    (paid : a.Paid d bs root) (room : Room root) (lib : Library d l xs)
    (same : p.functions = l.functions) (seed : Rel d.cs bs d.ctx p s ρ σ)
    (safe : w ≠ some Machine.Shape.nat) :
    2 * (a.cost d).expanded ≤ 507 ∧ ∃ t, a.Code d p bs w t := by
  obtain ⟨lex,fee,free,_,depth,run⟩ := paid
  obtain ⟨rd,ev⟩ := room
  unfold SourceSem.budget at ev
  have cover := (residual lex fee).trans free
  exact ⟨by omega,Receiver.compile (lib same bs) cover rfl lex fee seed (by omega) safe⟩

structure Binding where
  name : Ident
  init : Expr
  dest : Ident
  rhs : Expr

def Binding.localVar (b : Binding) : Lex.Binder := ⟨b.name.text,b.name.span,.int⟩
def Binding.first (b : Binding) : Site := ⟨b.init,.int,125,239,4⟩
def Binding.last (b : Binding) : Site := ⟨b.rhs,.int,124,238,5⟩
def Binding.inner (b : Binding) (l : Machine.Layout) := push l b.name.text (Machine.hint l b.init)
def Binding.want (b : Binding) (l : Machine.Layout) := (b.inner l).columns.lookup b.dest.text

def Binding.Checked (b : Binding) (d : Data) (root : Size) :=
  Lex.extend [] b.localVar = some [b.localVar] ∧
  (d.cs.map fun c => (c.key,c.slot)).lookup b.dest.text = some Machine.Shape.int ∧
  b.first.Paid d [] root ∧ b.last.Paid d [b.localVar] root

instance (b d root) : Decidable (Binding.Checked b d root) := by
  unfold Binding.Checked
  infer_instance

-- The projection follows the initializer through a possible strict fault.
def Binding.eval (b : Binding) (d : Data) (σ : State d.cs) :=
  let s := initial d.ctx σ
  SourceSem.eval 509 d.ctx s b.init >>= fun v =>
    SourceSem.eval 507 d.ctx (s.bind b.name.text v (SourceSem.tyOf d.ctx 509 s.tys b.init)) b.rhs

def Binding.Proved (b : Binding) (d : Data) (l : Machine.Layout) :=
  ∃ t u, b.first.Code d l [] none t ∧
    b.last.Code d (b.inner l) [b.localVar] (b.want l) u ∧
    (∀ f args sp, b.init = .mk (.call f args) sp → Machine.actionValue l true [] b.init = some t) ∧
    ∀ σ : State d.cs, Matches σ → ∀ ys depth δ,
      Related .int (b.eval d σ)
        ((Machine.Term.bind b.name.text t u).evalIn depth δ (stage (ambient σ) ys))

theorem Binding.prove {b : Binding} (check : b.Checked d root) (room : Room root)
    (lib : Library d l xs) (schema : Schema d.cs d.ctx l) (clean : Pass.Clean l) :
    b.Proved d l := by
  obtain ⟨step,slot,init,rhs⟩ := check
  obtain ⟨σ,ok⟩ := schema.inhabited
  have h := schema.start clean.tags clean.constants ok
  obtain ⟨budget,t,first⟩ := init.emit room lib rfl h (w := none) (by decide)
  have initRoom : 2 * (b.first.cost d).expanded ≤ 509 := by omega
  have val := first.uniform h
  have seed := (extend h (Scope.initial _) step (.int 0)
    (val.known 509 initRoom) val.hint rfl).1
  have safe : b.want l ≠ some .nat := by
    change l.columns.lookup b.dest.text ≠ _
    rw [schema.columns,slot]
    decide
  obtain ⟨limit,u,last⟩ := rhs.emit (p := b.inner l) room lib rfl seed safe
  refine ⟨t,u,first,last,?_,?_⟩
  · intro f args sp eq
    have hit : Machine.expression l true [] none b.init = some t := first.read
    rw [eq] at hit ⊢
    exact hit
  intro τ valid ys depth δ
  have base := schema.start clean.tags clean.constants valid
  have atStart := first.uniform base
  have run := atStart.run ys 509 initRoom depth δ
  change Related .int (SourceSem.eval 509 d.ctx (initial d.ctx τ) b.init) _ at run
  unfold Binding.eval
  dsimp only
  rw [Machine.Term.evalIn]
  generalize SourceSem.eval 509 d.ctx (initial d.ctx τ) b.init = left,
    t.evalIn depth δ (stage (ambient τ) ys) = right at run ⊢
  cases run with
  | fault => exact .fault
  | ok same =>
    cases same with
    | int i =>
      have rel := (extend (base.staged ys) (Scope.initial _) step (.int i)
        (atStart.known 509 initRoom) atStart.hint rfl).1
      exact (last.uniform rel).run [] 507 limit depth δ

end B1.V1.Receiver.Batch
