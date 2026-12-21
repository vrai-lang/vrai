import FlatLeaf
import B0Projection

namespace B1.V1.Receiver
open Surface F0029 Strict
open Machine (Context Shape Term ValueIn)

structure Column where
  decl : FieldDecl
  kind : Lex.Kind

def Column.key (c : Column) := c.decl.name.text
def Column.slot (c : Column) := (shapeOf c.kind).getD .bool
def Column.binder (c : Column) : Lex.Binder := ⟨c.key,c.decl.name.span,c.kind⟩

abbrev Columns := List Column

-- Only declaration/order equalities. No use-site lookup, projection,
-- reader, inference or execution hypothesis.
structure Schema (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout) : Prop where
  nonempty : cs ≠ []
  unique : (cs.map Column.key).Nodup
  owner : l.owner = ctx.frame.state.name.text
  source : ctx.frame.state.fields = cs.map Column.decl
  fields : l.fields = cs.map Column.key
  columns : l.columns = cs.map fun c => (c.key,c.slot)
  outer : l.outer = none
  typed : ∀ c ∈ cs, Lex.column c.decl.ty = some c.kind ∧
    HasType c.kind (SourceSem.ofType ctx c.decl.ty)

-- Total on the empty list for induction only. The layout is nonempty.
def tuple (pair : α → α → α) (base : α) : List α → α
  | [] => base
  | [x] => x
  | x :: y :: ys => pair x (tuple pair base (y :: ys))

def packed (cs : Columns) := tuple Shape.pair .bool (cs.map Column.slot)

abbrev State (cs : Columns) := Fin cs.length → SourceSem.Val × TypedTLA.Val
def Matches {cs} (σ : State cs) := ∀ i, Same (cs.get i).kind (σ i).1 (σ i).2
def record {cs} (owner : String) (σ : State cs) :=
  SourceSem.Val.record owner (cs.map Column.key) (.ofList (List.ofFn fun i => (σ i).1))
def value {cs} (σ : State cs) :=
  tuple TypedTLA.Val.pair (.bool false) (List.ofFn fun i => (σ i).2)

structure Rel (cs : Columns) (bs : Lex.Names) (ctx : SourceSem.Ctx) (l : Machine.Layout)
    (s : SourceSem.Env) (ρ : TypedTLA.ValEnv) (σ : State cs) : Prop where
  schema : Schema cs ctx l
  locals : Typed bs s ρ l
  same : Matches σ
  source : s.self = some (record ctx.frame.state.name.text σ)
  target : ρ "self" = some (value σ)

structure Scope (cs : Columns) (bs : Lex.Names) (Γ : Context) : Prop where
  locals : InScope bs Γ
  self : Γ "self" = some (packed cs)

variable {cs : Columns} {bs : Lex.Names} {ctx : SourceSem.Ctx} {l : Machine.Layout}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {σ : State cs} {Γ : Context}

def initial {cs} (ctx : SourceSem.Ctx) (σ : State cs) : SourceSem.Env :=
  ⟨[],some (record ctx.frame.state.name.text σ),[]⟩

def ambient {cs} (σ : State cs) : TypedTLA.ValEnv :=
  TypedTLA.ValEnv.extend (fun _ => none) "self" (value σ)

theorem Schema.start (h : Schema cs ctx l) (tags : l.tags = []) (constants : l.constants = [])
    (same : Matches σ) : Rel cs [] ctx l (initial ctx σ) (ambient σ) σ :=
  ⟨h,Typed.empty tags constants,same,rfl,rfl⟩

private theorem pack_tuple (pair : α → α → α) (base : α) {xs} (ne : xs ≠ []) :
    Machine.pack pair xs = some (tuple pair base xs) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs => simp [Machine.pack,tuple,ih (by simp)]

theorem Schema.pack (h : Schema cs ctx l) :
    Machine.pack Shape.pair (l.columns.map Prod.snd) = some (packed cs) := by
  rw [h.columns,List.map_map]
  exact pack_tuple _ _ (by simp [h.nonempty])

theorem Scope.initial (cs : Columns) : Scope cs [] (Context.receiver (packed cs)) :=
  ⟨by simp [InScope,Lex.lookup],rfl⟩

private theorem hidden_name (x : String) : "self" ≠ temp x := by
  intro eq
  have := congrArg String.toList eq
  simp only [temp,String.toList_append] at this
  have bad : 's' = '#' := List.cons.inj this |>.1
  contradiction

theorem Scope.hidden (h : Scope cs bs Γ) (a : Typed bs s ρ l) (xs : List (String × Shape)) :
    Scope cs bs (Machine.scope Γ (xs.map fun (x,t) => (temp x,t))) := by
  refine ⟨h.locals.hidden a xs,?_⟩
  have key := h.self
  clear h
  induction xs generalizing Γ with
  | nil => exact key
  | cons p ps ih =>
    apply ih (Γ := Context.extend Γ (temp p.1) p.2)
    simp [Context.extend,hidden_name,key]

theorem Rel.staged (h : Rel cs bs ctx l s ρ σ) (xs) : Rel cs bs ctx l s (stage ρ xs) σ := by
  refine {h with locals := h.locals.staged xs, target := ?_}
  have key := h.target
  clear h
  induction xs generalizing ρ with
  | nil => exact key
  | cons p ps ih =>
    apply ih (ρ := ρ.extend (temp p.1) p.2)
    simp [TypedTLA.ValEnv.extend,hidden_name,key]

theorem extend {b : Lex.Binder} {u v t hint shape}
    (h : Rel cs bs ctx l s ρ σ) (scope : Scope cs bs Γ)
    (step : Lex.extend bs b = some (b :: bs)) (same : Same b.kind u v)
    (ty : HasType b.kind t) (safe : Hint b.kind hint) (kind : shapeOf b.kind = some shape) :
    Rel cs (b :: bs) ctx (push l b.name hint) (s.bind b.name u t) (ρ.extend b.name v) σ ∧
    Scope cs (b :: bs) (Context.extend Γ b.name shape) := by
  have ok := h.locals.extend step same ty safe
  have legal := (ok.values (Lex.extend_sound step).1).1
  have ne := Ne.symm (B0.legal (Bool.and_eq_true_iff.mp legal).1).2.1
  exact ⟨⟨⟨h.schema.nonempty,h.schema.unique,h.schema.owner,h.schema.source,
      h.schema.fields,h.schema.columns,h.schema.outer,h.schema.typed⟩,
      ok,h.same,h.source,by simp [TypedTLA.ValEnv.extend,ne,h.target]⟩,
    ⟨scope.locals.cons kind,by simp [Context.extend,ne,scope.self]⟩⟩

def field (x : Ident) (p sp : Span) : Expr := .mk (.field (.mk .selfValue p) x) sp

-- A free body is read with receiver disabled. Even a caller value still
-- physically present in the target's ambient environment grants no access.
theorem isolated {ps us vs} (h : Rel cs bs ctx l s ρ σ) (args : Parameters ps us vs)
    (nd : (keys vs).Nodup) (xs) (x : Ident) (p sp d names) {w : Option Shape}
    (nw : w ≠ some .nat) :
    let callee := l.scope ps (formalHints (vars vs))
    ∃ e, SourceSem.bindParams ctx ⟨[],none,[]⟩ ps us = .ok e ∧ e.self = none ∧
      Typed (vars vs) e (enter (stage ρ xs) vs) callee ∧
      Machine.visit (d+1) callee false names w (field x p sp) = none := by
  obtain ⟨e,bound,self,a⟩ := args.typed nd ctx (stage ρ xs) h.locals.tags h.locals.constants
  refine ⟨e,bound,self,a,?_⟩
  rw [field,Machine.visit]
  simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false] <;> rfl

end B1.V1.Receiver
