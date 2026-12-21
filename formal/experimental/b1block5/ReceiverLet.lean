import ReceiverMethod

namespace B1.V1.Receiver
open Surface F0029 Strict

def localInt (x : Ident) : Lex.Binder := ⟨x.text,x.span,.int⟩

def inner (l : Machine.Layout) (u : Use) (x : Ident) :=
  push l x.text (Machine.hint l u.expr)

def after (ctx : SourceSem.Ctx) (s : SourceSem.Env) (u : Use) (x : Ident) (v : SourceSem.Val) :=
  s.bind x.text v (SourceSem.tyOf ctx 509 s.tys u.expr)

-- The projected computation of an explicit RHS. A failing initializer
-- ends the branch before the record, even when the RHS ignores the local.
def compute (ctx : SourceSem.Ctx) (s : SourceSem.Env) (u : Use) (x : Ident) (rhs : Expr) :=
  SourceSem.eval 509 ctx s u.expr >>= fun v =>
    SourceSem.eval 507 ctx (after ctx s u x v) rhs

variable {cs : Columns} {l : Machine.Layout} {ctx : SourceSem.Ctx}
  {h : Header} {f fn : FnItem} {u : Use} {x y : Ident} {rhs : Expr}
  {q size : Size} {init right : Machine.Term} {refs : List Lex.Use}

-- Identify both continuations, without assuming that the continuation
-- itself reads successfully or that the initializer returns a value.
structure Binding (ctx : SourceSem.Ctx) (l : Machine.Layout) (u : Use)
    (x : Ident) (init : Machine.Term) : Prop where
  source : ∀ s, SourceSem.run 510 ctx s u.arm =
    match SourceSem.eval 509 ctx s u.expr with
    | .ok v => SourceSem.run 509 ctx (after ctx s u x v) u.tail
    | .fault => .done [] true
    | .gap g => .gap g
  reader : ∀ tail, Machine.statements true tail [.let_ u.pattern none u.expr u.stmt] l [] =
    (tail (inner l u x) [x.text]).map (Machine.Step.letVal x.text init)

theorem Applied.binding (a : Applied cs ctx l h f fn u .int size init)
    (pat : ∃ p sp, u.pattern = .mk (.path ⟨[x],p⟩) sp)
    (step : Lex.extend [] (localInt x) = some [localInt x]) : Binding ctx l u x init := by
  obtain ⟨p,sp,eq⟩ := pat
  have allowed : Lex.allowed x.text = true := by
    unfold Lex.extend at step
    split at step
    · next ok => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    · contradiction
  obtain ⟨_,ok⟩ := a.schema.inhabited
  have variableOK := ((a.schema.start a.clean.tags a.clean.constants ok).locals.variable allowed).1
  have ordinary : u.id.text ≠ "one_of" := by
    obtain ⟨_,_,_,link,_⟩ := a.proof
    have good := link.recorded.lexical
    unfold Lex.helper at good
    simp only [bind,Option.bind_eq_some_iff,guard_ok] at good
    obtain ⟨_,guarded,_⟩ := good
    have avoid := (Bool.and_eq_true_iff.mp guarded).2
    intro bad
    have name := link.name
    rw [show u.site.id.text = u.id.text from rfl,bad] at name
    simp [Pass.Entry.key] at name
    simp [← name] at avoid
  constructor
  · intro s
    rw [Use.arm,eq,SourceSem.run]
    simp only [SourceSem.blockParts,SourceSem.runBlockWith,SourceSem.patternName,
      Option.any_none,SourceSem.letTy]
    cases SourceSem.eval 509 ctx s u.expr <;> rfl
  · intro tail
    have hit := a.read
    cases done : tail (inner l u x) [x.text] <;>
      cases rest : u.rest <;>
      simp [inner,push,Use.expr,rest] at done hit <;>
      simp [eq,Machine.statements,Use.expr,rest,ordinary,variableOK,guard,Machine.localRecord,
        done,hit]

-- The value supplied for the local is arbitrary. In particular, acquiring
-- code for the tail does not depend on finding a successful call.
structure Continued (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout)
    (u : Use) (x y : Ident) (rhs : Expr) (q : Size) (right : Machine.Term) : Prop where
  read : let next := inner l u x
    Machine.expression next true [x.text] (next.columns.lookup y.text) rhs = some right
  result : ∀ σ : State cs, Matches σ → ∀ xs i,
    let s := after ctx (initial ctx σ) u x (.int i)
    let ρ := (stage (ambient σ) xs).extend x.text (.int i)
    Rel cs [localInt x] ctx (inner l u x) s ρ σ ∧
    Result (.method cs) [localInt x] ctx (inner l u x) s ρ rhs .int q right

theorem Applied.continueAt (a : Applied cs ctx l h f fn u .int size init)
    (step : Lex.extend [] (localInt x) = some [localInt x])
    (dest : ∃ i : Fin cs.length, y.text = (cs.get i).key ∧ (cs.get i).kind = .int)
    (lex : Lex.resolve 124 (globalsEnv h cs [localInt x]) false rhs = some ⟨.int,refs⟩)
    (cost : measure (prices h) 238 false true rhs = some q)
    (hd : q.height ≤ 256) (ih : Derives rhs) :
    ∃ t, Continued cs ctx l u x y rhs q t := by
  obtain ⟨j,key,kind⟩ := dest
  have all (σ : State cs) (ok : Matches σ) (xs) (i : Int) := by
    have h := (a.schema.start a.clean.tags a.clean.constants ok).staged xs
    have val := a.result ok
    have rel := (extend h (Scope.initial _) step (.int i)
      (val.known 509 a.bound) val.hint rfl).1
    obtain ⟨_,col,shape⟩ := rel.lookup j
    rw [kind] at shape
    let next := inner l u x
    have safe : next.columns.lookup y.text ≠ some .nat := by
      rw [key,show next.columns.lookup (cs.get j).key = _ from col,← shape]
      decide
    exact And.intro rel ((ih (by rfl) lex cost rel.runtime).2 256 hd _ safe)
  obtain ⟨σ,ok⟩ := a.schema.inhabited
  obtain ⟨_,t,hit,_⟩ := all σ ok [] 0
  refine ⟨t,hit,?_⟩
  intro τ valid xs i
  obtain ⟨rel,_,hit',r⟩ := all τ valid xs i
  cases Option.some.inj (hit.symm.trans hit')
  exact ⟨rel,r⟩

structure Assignment (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout)
    (u : Use) (x y : Ident) (rhs : Expr) (q : Size) (init right : Machine.Term) : Prop where
  written : WrittenField u.tail y rhs
  binding : Binding ctx l u x init
  tail : Continued cs ctx l u x y rhs q right
  budget : 2 * q.expanded ≤ 507
  infer : ∀ {Γ}, Scope cs [] Γ → ∀ Φ,
    ∃ v : Machine.ValueIn Φ Γ (.bind x.text init right) .int,
      Machine.inferIn Φ Γ (.bind x.text init right) = some ⟨_,v⟩
  run : ∀ σ : State cs, Matches σ → ∀ xs depth δ,
    Related .int (compute ctx (initial ctx σ) u x rhs)
      ((Machine.Term.bind x.text init right).evalIn depth δ (stage (ambient σ) xs))

theorem Applied.assignment (a : Applied cs ctx l h f fn u .int size init)
    (pat : ∃ p sp, u.pattern = .mk (.path ⟨[x],p⟩) sp)
    (step : Lex.extend [] (localInt x) = some [localInt x])
    (field : WrittenField u.tail y rhs)
    (dest : ∃ i : Fin cs.length, y.text = (cs.get i).key ∧ (cs.get i).kind = .int)
    (lex : Lex.resolve 124 (globalsEnv h cs [localInt x]) false rhs = some ⟨.int,refs⟩)
    (ih : Derives rhs) :
    ∃ q right, measure (prices h) 238 false true rhs = some q ∧
      Assignment cs ctx l u x y rhs q init right := by
  obtain ⟨_,body,_,_,_,hd,hn⟩ := a.descent
  obtain ⟨q,cost,d,n⟩ := a.inside.fieldSize body field
  unfold SourceSem.budget at hn
  have limit : 2 * q.expanded ≤ 507 := by omega
  obtain ⟨right,tail⟩ := a.continueAt step dest lex cost (by omega) ih
  refine ⟨q,right,cost,field,a.binding pat step,tail,limit,?_,?_⟩
  · intro Γ scope Φ
    obtain ⟨σ,ok⟩ := a.schema.inhabited
    have val := a.result ok
    obtain ⟨_,eq,⟨ev⟩⟩ := val.proof scope Φ
    cases Option.some.inj eq
    have ext := (extend (a.schema.start a.clean.tags a.clean.constants ok) scope
      step (.int 0) (val.known 509 a.bound) val.hint rfl).2
    obtain ⟨_,eq',⟨ev'⟩⟩ := (tail.result σ ok [] 0).2.proof ext Φ
    cases Option.some.inj eq'
    exact ⟨.bind x.text ev ev',(Machine.ValueIn.bind x.text ev ev').complete⟩
  · intro σ ok xs depth δ
    have v := (a.result ok).run xs 509 a.bound depth δ
    rw [compute,Machine.Term.evalIn]
    generalize SourceSem.eval 509 ctx (initial ctx σ) u.expr = src,
      init.evalIn depth δ (stage (ambient σ) xs) = tgt at v ⊢
    cases v with
    | fault => exact .fault
    | ok same =>
      cases same with
      | int i => exact (tail.result σ ok xs i).2.run [] 507 limit depth δ

def AssignedAt (g : Graph) (c : _root_.Scope.Invocation) (h : Header) (cand : Candidate)
    (cs : Columns) (ctx : SourceSem.Ctx) (base : Machine.Layout)
    (f fn : FnItem) (u : Use) (x y : Ident) (rhs : Expr) : Prop :=
  ctx.frame.next = f ∧
  ∃ xs last, Pass.Source g c h cand xs ∧ Pass.Finished base xs (globals h.items) last ∧
    ∀ methods, let layout := actionLayout last methods
      ∃ size init q right, Applied cs ctx layout h f fn u .int size init ∧
        measure (prices h) 238 false true rhs = some q ∧
        Assignment cs ctx layout u x y rhs q init right

theorem AppliedAt.assign {g c cand base}
    (a : AppliedAt g c h cand cs ctx base f fn u .int)
    (pat : ∃ p sp, u.pattern = .mk (.path ⟨[x],p⟩) sp)
    (step : Lex.extend [] (localInt x) = some [localInt x])
    (field : WrittenField u.tail y rhs)
    (dest : ∃ i : Fin cs.length, y.text = (cs.get i).key ∧ (cs.get i).kind = .int)
    (lex : Lex.resolve 124 (globalsEnv h cs [localInt x]) false rhs = some ⟨.int,refs⟩)
    (ih : Derives rhs) :
    AssignedAt g c h cand cs ctx base f fn u x y rhs := by
  obtain ⟨next,xs,last,src,done,all⟩ := a
  refine ⟨next,xs,last,src,done,?_⟩
  intro methods
  obtain ⟨size,init,call⟩ := all methods
  obtain ⟨q,right,cost,w⟩ := call.assignment pat step field dest lex ih
  exact ⟨size,init,q,right,call,cost,w⟩

end B1.V1.Receiver
