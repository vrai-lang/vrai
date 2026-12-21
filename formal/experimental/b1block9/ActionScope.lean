import B1SetupProduction
import FreePass

namespace B1.V1.Actions
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {table : Table} {pre : List Pass.Entry} {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}
  {n m d fuel : Nat} {v : Lex.Value} {q : Size} {e : Expr}

-- Lexical and producer tables remain aligned even as local hints change.
structure World (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout)
    (env : Lex.Env) (table : Table) (pre : List Pass.Entry) : Prop where
  schema : Schema cs ctx l
  fields : env.fields = cs.map Column.binder
  owner : env.record = l.owner
  lib : Prefix ctx l env table pre

theorem World.under (a : World cs ctx l env table pre) (b : Lex.Binder) (hint) :
    World cs ctx (push l b.name hint) {env with vars := b :: env.vars} table pre := by
  obtain ⟨⟨ne,nd,o,src,fs,col,out,ty⟩,fields,owner,lib⟩ := a
  exact ⟨⟨ne,nd,o,src,fs,col,out,ty⟩,fields,owner,lib.under b hint⟩

open SetupProof in
theorem production {g c h q starts u}
    (formed : Formed g c h q) (room : Within q.cost)
    (load : SourceSem.load g c.model = .ready ctx starts)
    (aligned : ctx.frame.state = h.state) (input : SetupProof.Aligned h u) :
    Prepared h ctx u ∧ ∃ xs last, Pass.Source g c h q xs ∧
      Pass.Finished (base h.state) xs (globals h.items) last ∧
      Free.All ctx (base h.state) xs ∧
      Machine.resolveInline h.items u =
        Pass.remaining u h.methods last (packed (columns h.state)) (generated h.state) ∧
      ∀ methods recv, let l := actionLayout last methods
        Pass.Clean l ∧ World (columns h.state) ctx l
          {globalsEnv h (columns h.state) with receiver := recv} (prices h) xs := by
  obtain ⟨p,xs,last,src,done,eq⟩ := SetupProof.production formed room load aligned input
    (fun r => (Free.entries r room load _).compile)
  have all := Free.entries src room load (base h.state)
  refine ⟨p,xs,last,src,done,all,eq,?_⟩
  intro methods recv
  have a := p.schema.after done.built
  have lib := Prefix.full src room load done.built (l := actionLayout last methods) rfl
    all (columns h.state) []
  exact ⟨⟨done.built.clean.tags,done.built.clean.constants,done.built.clean.ranges⟩,
    ⟨a.nonempty,a.unique,a.owner,a.source,a.fields,a.columns,a.outer,a.typed⟩,
    rfl,by rw [globalsEnv]; exact (congrArg (fun x : StructItem => x.name.text)
      aligned).symm.trans a.owner.symm,lib⟩

-- List equality keeps order and multiplicity. There is no position for
-- a fault in either representation. Gaps have no constructor.
def Agrees (cs : Columns) (ctx : SourceSem.Ctx) (src : SourceSem.Run)
    (out : Machine.Outcomes) : Prop :=
  ∃ rows : List (State cs), (∀ r ∈ rows, Receiver.Matches r) ∧
    src = .done (rows.map (record ctx.frame.state.name.text)) out.2 ∧
    out.1 = rows.map value

def Runs (mode : Mode) (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout)
    (bs : Lex.Names) (fuel : Nat) (src : Nat → SourceSem.Env → SourceSem.Run)
    (code : Machine.Step) :=
  (∀ {Γ}, ContextOK mode bs Γ → Nonempty (Machine.Body Γ code (packed cs))) ∧
  ∀ {s ρ}, Runtime mode bs ctx l s ρ → ∀ j, fuel ≤ j → ∀ depth,
    Agrees cs ctx (src j s) (code.run depth ρ)

def Emits (mode : Mode) (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout)
    (bs : Lex.Names) (fuel : Nat) (read : Option Machine.Step)
    (src : Nat → SourceSem.Env → SourceSem.Run) :=
  ∃ code, read = some code ∧ Runs mode cs ctx l bs fuel src code

end B1.V1.Actions
