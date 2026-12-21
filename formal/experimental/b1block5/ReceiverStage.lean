import ReceiverSum
import ReceiverBudget

namespace B1.V1.Receiver
open Surface F0029 Strict

-- The first formal of an integer call, paired with its actual. The
-- remaining arguments and continuation are deliberately unconstrained.
structure Input where
  id : Ident
  ty : TypeExpr
  sp : Span

def Input.param (p : Input) := Param.mk p.id p.ty p.sp
def Input.formal (p : Input) := (p.id.text,Machine.Shape.int)
def Input.child (p : Input) (e : Expr) (t : Machine.Term) : Child :=
  ⟨p.id,p.ty,p.sp,.int,.int,e,t⟩

def reading (cs : Columns) (ctx : SourceSem.Ctx) : Lex.Env :=
  ⟨ctx.frame.state.name.text,cs.map Column.binder,[],[],true⟩

def reader (l : Machine.Layout) : ReaderAt := ⟨255,l,true,[]⟩

def atArg (ctx : SourceSem.Ctx) (s : SourceSem.Env) (n : Nat) (δ : Machine.Calls) : At := ⟨ctx,s,508,n,δ⟩

structure Staged (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout)
    (u : Use) (p : Input) (q : Size) (t : Machine.Term) : Prop where
  ready : Ready (reader l) (p.child u.arg t)
  infer : ∀ (hidden : List (String × Machine.Shape)) Φ,
    let Γ := Machine.scope (Machine.Context.receiver (packed cs))
      (hidden.map fun (x,s) => (temp x,s))
    ∃ v : Machine.ValueIn Φ Γ (.ascribe .int t) .int,
      Machine.inferIn Φ Γ (.ascribe .int t) = some ⟨_,v⟩
  uniform : ∀ σ : State cs, Matches σ →
    Result cs [] ctx l (initial ctx σ) (ambient σ) u.arg .int q t
  strict : ∀ σ : State cs, Matches σ → ∀ xs depth δ,
    let a := atArg ctx (initial ctx σ) depth δ
    let ρ := stage (ambient σ) xs
    let child := p.child u.arg t
    Related .int (a.source child) (a.machine ρ child) ∧
    ∃ o, Runs a ρ [child] o

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {u : Use}
    {p : Input} {table : Table} {f : FnItem} {fee size : Size}

-- Static inhabitance fixes a single code term before quantifying over
-- runtime states. Ranges use the Int carrier, without a reachability claim.
theorem Schema.inhabited (a : Schema cs ctx l) : ∃ σ : State cs, Matches σ := by
  refine ⟨fun i => if (cs.get i).kind = .flag then (.bool false,.bool false)
    else (.int 0,.int 0),?_⟩
  intro i
  dsimp only
  have ty := (a.typed _ (cs.get_mem i)).2
  generalize SourceSem.ofType _ _ = w at ty
  generalize (cs.get i).kind = k at ty ⊢
  cases ty <;> first | exact .int 0 | exact .flag false

theorem stageFirst (a : Schema cs ctx l) (clean : Pass.Clean l)
    (legal : Lex.allowed p.id.text = true) (kind : Lex.scalar p.ty = some .int)
    (form : Sum u.arg) {refs}
    (lex : Lex.resolve 124 (reading cs ctx) false u.arg = some ⟨.int,refs⟩)
    (room : Budget table f u fee size) : ∃ t, Staged cs ctx l u p size t := by
  have all (σ : State cs) (m : Matches σ) :=
    derive form rfl lex room.measured (a.start clean.tags clean.constants m)
  obtain ⟨σ,m⟩ := a.inhabited
  obtain ⟨t,one⟩ := all σ m
  have ready : Ready (reader l) (p.child u.arg t) :=
    ⟨legal,kind,rfl,one.read 255 room.reader (some .int) (by decide)⟩
  have uniform (τ : State cs) (ok : Matches τ) :
      Result cs [] ctx l (initial ctx τ) (ambient τ) u.arg .int size t := by
    obtain ⟨term,r⟩ := all τ ok
    have eq := Option.some.inj ((one.read 255 room.reader none (by decide)).symm.trans
      (r.read 255 room.reader none (by decide)))
    cases eq
    exact r
  refine ⟨t,ready,?_,uniform,?_⟩
  · intro hidden Φ
    obtain ⟨_,eq,⟨v⟩⟩ := one.proof ((Scope.initial cs).hidden
      (a.start clean.tags clean.constants m).locals hidden) Φ
    cases Option.some.inj eq
    exact ⟨.ascribe .int v,(Machine.ValueIn.ascribe .int v).complete⟩
  · intro τ ok xs depth δ
    have bound := room.evaluator
    let r := uniform τ ok
    let caller := atArg ctx (initial ctx τ) depth δ
    let child := p.child u.arg t
    let ρ := stage (ambient τ) xs
    have rel : Related child.kind (caller.source child) (caller.machine ρ child) :=
      r.run xs 508 (by omega) depth δ
    refine ⟨rel,?_⟩
    have singleton : ∀ b ∈ [child], Ready (reader l) b := by simpa using ready
    obtain ⟨o,ev⟩ := children_of_ih (as := [child]) (bs := []) (p := caller)
      (ρ := ρ) Aligned.empty (by
        intro b mem later _
        cases List.mem_singleton.mp mem
        have eq : stage ρ later = stage (ambient τ) (xs ++ later) := by
          simp [ρ,stage,List.foldl_append]
        rw [eq]
        exact r.run _ 508 (by omega) depth δ)
    exact ⟨o,runs singleton ev⟩

end B1.V1.Receiver
