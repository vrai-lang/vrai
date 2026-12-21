import ActionWalk

namespace B1.V1.Actions
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {table : Table} {pre : List Pass.Entry} {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}
  {n m d fuel : Nat} {v : Lex.Value} {q : Size} {e : Expr}

variable {hs : List Machine.Helper} {fields ranges : Nat} {roots : List Size}
  {f : FnItem} {p : Span} {ss : List Stmt}

theorem rootRoom (bounds : Within (total fields ranges roots)) (mem : q ∈ roots) :
    Room 128 SourceSem.budget q := by
  obtain ⟨read,eval⟩ := Strict.root_room bounds mem
  exact ⟨read,Nat.le_trans (underMax mem Size.action) bounds.2.2.2.1,by omega⟩

-- Exactly the statements invocation inside runBlock with no parameters.
-- l already includes scope [] []. The source charges run on the outer
-- block while the walker retains all 128 steps for its tail.
def readBody (hs : List Machine.Helper) (recv : Bool) (l : Machine.Layout)
    (ss : List Stmt) (e : Expr) :=
  Machine.statements recv (fun c ys => Machine.walk hs recv 128 c ys e) ss l []

theorem nextBody (records : Records cs ctx table pre)
    (a : World cs ctx l env table pre) (clean : Pass.Clean l)
    (recv : env.receiver = true) (empty : env.vars = [])
    (body : f.body = .mk ss e p)
    (lex : Lex.block (Lex.resolve 127) env true f.body = some v)
    (fee : block (measure table 241) true true true f.body = some q)
    (bounds : Within (total fields ranges roots)) (mem : q ∈ roots) :
    ∃ step, readBody hs true l ss e = some step ∧
      Nonempty (Machine.Body (Machine.Context.receiver (packed cs)) step (packed cs)) ∧
      ∀ σ : State cs, Receiver.Matches σ → ∀ depth,
        Agrees cs ctx (SourceSem.runBody ctx (some (record ctx.frame.state.name.text σ)) f)
          (step.run depth (ambient σ)) := by
  rw [body] at lex fee
  have start (σ : State cs) (good : Receiver.Matches σ) :
      Runtime (.method cs) env.vars ctx l (initial ctx σ) (ambient σ) := by
    rw [empty]
    exact (a.schema.start clean.tags clean.constants good).runtime
  obtain ⟨z,ok⟩ := a.schema.inhabited
  obtain ⟨step,read,ev,run⟩ := sequence (d := 128) (fuel := 511)
    (next := fun c ys => Machine.walk hs true 128 c ys e) a recv (start z ok) lex fee
    (rootRoom bounds mem) (fun a recv h lex fee room => walk records a recv h lex fee room)
  rw [empty] at read
  refine ⟨step,read,ev (by rw [empty]; exact Scope.initial _),?_⟩
  intro σ good depth
  rw [SourceSem.runBody,body]
  exact run (start σ good) 511 (by decide) depth

private theorem onlyTail
    (fee : block (measure table m) true true true (.mk [] e p) = some q)
    (room : Room d (fuel+1) q) :
    ∃ z, measure table m true true e = some z ∧ Room d fuel z := by
  unfold block at fee
  dsimp only at fee
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at fee
  obtain ⟨_,_,_,ys,z,paid,rfl⟩ := fee
  exact ⟨z,paid,child (inner := false) (by simpa using room) (by simp)⟩

private theorem zeroStmts {recv} :
    Machine.statements recv (fun c ys => Machine.walk hs recv d c ys e) [] l [] =
      Machine.walk hs recv d l [] e := by rfl

private theorem zeroSource {sp} :
    SourceSem.run (fuel+1) ctx s (.mk (.block (.mk [] e p)) sp) =
      SourceSem.run fuel ctx s e := by rfl

theorem initBody (records : Records cs ctx table pre)
    (a : World cs ctx l env table pre) (clean : Pass.Clean l)
    (recv : env.receiver = false) (empty : env.vars = [])
    (body : f.body = .mk [] e p)
    (lex : Lex.writes (Lex.resolve 127) env true e = some v)
    (fee : block (measure table 241) true true true f.body = some q)
    (bounds : Within (total fields ranges roots)) (mem : q ∈ roots) :
    ∃ step, readBody hs false l [] e = some step ∧
      Nonempty (Machine.Body (fun _ => none) step (packed cs)) ∧
      ∀ depth, Agrees cs ctx (SourceSem.runBody ctx none f)
        (step.run depth (fun _ => none)) := by
  have start : Runtime (mode cs true) env.vars ctx l ⟨[],none,[]⟩ (fun _ => none) := by
    rw [empty]
    exact ⟨Typed.empty clean.tags clean.constants,rfl⟩
  rw [body] at fee
  obtain ⟨z,paid,room⟩ := onlyTail (fuel := 511) fee (rootRoom bounds mem)
  obtain ⟨step,read,ev,run⟩ := literal (init := true) (hs := hs) (d := 127)
    (m := 240) records a recv (fun _ => empty) start lex paid room
  rw [recv,empty] at read
  refine ⟨step,by rw [readBody,zeroStmts]; exact read,ev (by rw [empty]; change InScope [] _; simp [InScope,Lex.lookup]),?_⟩
  intro depth
  rw [SourceSem.runBody,body,show SourceSem.budget = 511+1 by decide,zeroSource]
  exact run start 511 (by decide) depth

end B1.V1.Actions
