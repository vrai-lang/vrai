import ScalarData
import ScalarSelection
import ModelMeaning
import Surface.Check.Model

/- Development probes. Locate a direct call in the RHS of an unannotated
   action let. The tests use two integer fields and an optional choice arm.
   No such restriction occurs in the call theorems. -/
namespace B1.V1.Tests.Calls
open Surface F0029 Strict

structure Point where
  x : Int
  y : Int
  arm : Option Nat := none

def Point.source (v : Point) (ctx : SourceSem.Ctx) : SourceSem.Val :=
  .record ctx.frame.state.name.text (ctx.frame.state.fields.map (·.name.text))
    (.ofList [.int v.x,.int v.y])

def Point.machine (v : Point) : TypedTLA.Val := .pair (.int v.x) (.int v.y)

structure Sample where
  atCall : At
  machine : TypedTLA.ValEnv
  reader : ReaderAt
  rhs : Expr

-- Follow earlier scalar lets using the actual two readers and evaluators.
-- A disabled require is tested on the complete step, never as a reached call.
def locateLet (p : At) (ρ : TypedTLA.ValEnv) (r : ReaderAt) :
    List Stmt → Option (SourceSem.Env × TypedTLA.ValEnv × ReaderAt × Expr)
  | .let_ _ none e@(.mk (.call ..) _) _ :: _ => some (p.env,ρ,r,e)
  | s@(.let_ (.mk (.path ⟨[x],_⟩) _) none e _) :: ss => do
    let .ok u := SourceSem.eval (p.fuel+1) p.ctx p.env e | none
    let (l,xs,[(key,t)]) ← Machine.localBindings Machine.expression r.layout true r.locals [s]
      | none
    guard (key == x.text)
    let .ok v := t.evalIn p.depth p.calls ρ | none
    let env := p.env.bind x.text u (SourceSem.tyOf p.ctx (p.fuel+1) p.env.tys e)
    locateLet {p with env} (ρ.extend key v) {r with layout := l, locals := xs} ss
  | _ => none

def context (g : Graph) (m : String) : Option SourceSem.Ctx :=
  match SourceSem.load g m with
  | .ready ctx _ => some ctx
  | _ => none

def inputs (g : Graph) (m : String) (v : Point) (ctx : SourceSem.Ctx) :
    Option (Nat × Nat × SourceSem.Env × TypedTLA.ValEnv × ReaderAt × Expr) := do
  let src ← Machine.readSource g m
  let [file] := g.files | none
  let init ← (Machine.environment src.frame.header file.ast.items ctx.frame.state).toOption
  let layout := {init with functions := src.plan.functions, methods := src.plan.methods}
  let .mk ss tail _ := ctx.frame.next.body
  let (stmts,n) ← match v.arm with
    | none => some (ss,SourceSem.budget - 2)
    | some i => do
      guard ss.isEmpty
      let .mk (.any [] (.arms arms)) _ := tail | none
      let .mk (.block (.mk localStmts _ _)) _ ← arms[i]? | none
      some (localStmts,SourceSem.budget - 4)
  let site ← locateLet ⟨ctx,⟨[],some (v.source ctx),[]⟩,n,src.size,fun _ => none⟩
    (Machine.Source.bind v.machine) ⟨255,layout,true,[]⟩ stmts
  return (n,src.size,site)

def locate (g : Graph) (m : String) (v : Point) : Option Sample := do
  let ctx ← context g m
  let (n,d,env,ρ,r,e) ← inputs g m v ctx
  return ⟨⟨ctx,env,n,d,fun _ => none⟩,ρ,r,e⟩

def premises (g : Graph) (m : String) (v : Point) : Prop :=
  (context g m).map (·.frame.functions) =
    (header g (strict m)).map (fun h => globals h.items) ∧
  ((classify g (strict m)).any fun q => agrees g m q.reading.layout &&
    (locate g m v).any fun s => checkParts s.atCall s.machine s.reader s.rhs) = true

def Proven (g : Graph) (m : String) (v : Point) : Prop :=
  ∃ q s, Spec g (strict m) q ∧ cross g (strict m) q.reading.layout = true ∧
    Agreement g m q.reading.layout ∧ locate g m v = some s ∧
    ∃ c, prepare s.atCall s.reader s.rhs = some c ∧ s.rhs = c.expr ∧
      Machine.visit (s.reader.fuel+1) s.reader.layout s.reader.receiver s.reader.locals none s.rhs = some c.term ∧
      Related c.result (SourceSem.eval (s.atCall.fuel+1) s.atCall.ctx s.atCall.env s.rhs)
        (c.term.evalIn s.atCall.depth s.atCall.calls s.machine)

theorem exercise {g m v} (h : premises g m v) : Proven g m v := by
  obtain ⟨frame,tests⟩ := h
  obtain ⟨q,admission⟩ : ∃ q, classify g (strict m) = some q := by
    cases eq : classify g (strict m) <;> simp_all
  obtain ⟨s,site⟩ : ∃ s, locate g m v = some s := by
    cases eq : locate g m v <;> simp_all
  have spec := classify_iff.mp admission
  obtain ⟨_,formed⟩ := spec.1
  simp only [admission,site,Option.any_some,Bool.and_eq_true] at tests
  obtain ⟨ag,parts⟩ := tests
  obtain ⟨crossed,agreement⟩ := crossing spec ag
  have original : context g m = some s.atCall.ctx := by
    simp only [locate,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at site
    obtain ⟨_,ctx,⟨_,_,_,_,_,_⟩,_,rfl⟩ := site
    exact ctx
  simp only [formed.original,original,Option.map_some,Option.some.injEq] at frame
  obtain ⟨c,selected,eq,visit,rel⟩ := checked formed frame parts (want := none) (by decide)
  exact ⟨q,s,spec,crossed,agreement,site,c,selected,eq,visit,rel⟩

end B1.V1.Tests.Calls
