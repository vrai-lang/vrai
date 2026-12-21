import ScalarCall

/- Executable instantiation of the call rule. Pair the two existing
   signatures with positional arguments. No new declaration lookup. -/
namespace B1.V1.Strict
open Surface F0029.Machine
open F0029 hiding Term
open TypedTLA (ValEnv)

def gather (r : ReaderAt) :
    List Param → List (String × Machine.Shape) → List Arg → Option (List Child)
  | [], [], [] => some []
  | .mk x ty sp :: ps, (y,t) :: ts, .mk none a :: args => do
    let k ← Lex.scalar ty
    guard (Lex.allowed x.text && x.text == y && shapeOf k == some t)
    let v ← r.read (some t) a
    return ⟨x,ty,sp,k,t,a,v⟩ :: (← gather r ps ts args)
  | _, _, _ => none

variable {p : At} {r : ReaderAt} {c : Call}

theorem gather_ok {ps ts args as} (hit : gather r ps ts args = some as) :
    ps = as.map Child.param ∧ ts = as.map Child.formal ∧ args = as.map Child.input ∧
      ∀ a ∈ as, Ready r a := by
  induction ps generalizing ts args as with
  | nil =>
    unfold gather at hit
    split at hit <;> try contradiction
    cases hit
    exact ⟨rfl,rfl,rfl,by simp⟩
  | cons head ps ih =>
    unfold gather at hit
    split at hit <;> try contradiction
    rename_i eq
    cases eq
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok] at hit
    simp only [Bool.and_eq_true,
      beq_iff_eq,Option.some.injEq] at hit
    obtain ⟨k,sk,_,⟨⟨ok,rfl⟩,ty⟩,v,read,tail,rest,rfl⟩ := hit
    obtain ⟨rfl,rfl,rfl,more⟩ := ih rest
    exact ⟨rfl,rfl,rfl,List.forall_mem_cons.mpr ⟨⟨ok,sk,ty,read⟩,more⟩⟩

def prepare (p : At) (r : ReaderAt) : Expr → Option Call
  | .mk (.call (.mk (.path ⟨[x],path⟩) head) args) sp => do
    guard (x.text != "maps" && x.text != "Some" &&
      (SourceSem.ctorCall? p.ctx [x]).isNone && (r.layout.tagFor x.text).isNone)
    let fn ← SourceSem.function? p.ctx x.text
    let code ← r.layout.functions.find? (·.key == x.text)
    let k ← Lex.scalar fn.ret
    guard (shapeOf k == some code.result)
    return ⟨x,path,head,sp,fn,code,← gather r fn.params code.params args,k⟩
  | _ => none

-- Read success alone does not entitle us to distinct formal names.
-- Use the checked helper from the scheduled *source* pass.
theorem prepare_ok {g i h q} (formed : Formed g i h q)
    (original : p.ctx.frame.functions = globals h.items)
    {e} (hit : prepare p r e = some c) :
    e = c.expr ∧ Selected p r c := by
  unfold prepare at hit
  split at hit <;> try contradiction
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok] at hit
  simp only [Bool.and_eq_true,
    bne_iff_ne,Option.isNone_iff_eq_none,beq_iff_eq,Option.some.injEq] at hit
  obtain ⟨_,⟨⟨names,ctor⟩,tag⟩,fn,src,code,mach,k,out,_,expected,as,items,rfl⟩ := hit
  obtain ⟨params,compiled,rfl,ready⟩ := gather_ok items
  refine ⟨rfl,names,ctor,src,tag,mach,params,compiled,out,expected,ready,?_⟩
  have mem : fn ∈ globals h.items := original ▸ List.mem_of_find?_eq_some src
  obtain ⟨_,_,checked⟩ := formed.helpers.2 _ mem
  exact fun _ _ args => (checked_helper checked args).1

def agreesAt (k : Lex.Kind) : SourceSem.Res SourceSem.Val → TypedTLA.EvalRes → Bool
  | .ok u, .ok v => equalAt k u v
  | .fault, .err => true
  | _, _ => false

theorem agreesAt_ok {k u v} (h : agreesAt k u v = true) : Related k u v := by
  unfold agreesAt at h
  split at h
  · exact .ok (equalAt_iff.mp h)
  · exact .fault
  · contradiction

def bodyTest (p : At) (ρ : ValEnv) (c : Call) : Observation → Bool
  | .fault => true
  | .values us vs =>
    match SourceSem.bindParams p.ctx ⟨[],none,[]⟩ c.fn.params us with
    | .ok e => agreesAt c.result (SourceSem.evalBlock p.fuel p.ctx e c.fn.body)
        (c.code.body.evalIn p.depth p.calls (entered ρ vs))
    | _ => false

-- Test only recursive premises, never the two evaluations of the whole call.
def checkParts (p : At) (ρ : ValEnv) (r : ReaderAt) (e : Expr) : Bool :=
  (prepare p r e).any fun c => (children p ρ c.args).any (bodyTest p ρ c)

theorem checked {g i h q} (formed : Formed g i h q)
    (original : p.ctx.frame.functions = globals h.items)
    {e ρ} (parts : checkParts p ρ r e = true) {want} (scalar : want ≠ some Shape.nat) :
    ∃ c, prepare p r e = some c ∧ e = c.expr ∧
      visit (r.fuel+1) r.layout r.receiver r.locals want e = some c.term ∧
      Related c.result (SourceSem.eval (p.fuel+1) p.ctx p.env e)
        (c.term.evalIn p.depth p.calls ρ) := by
  unfold checkParts at parts
  cases hit : prepare p r e with
  | none => simp [hit] at parts
  | some c =>
    obtain ⟨rfl',selected⟩ := prepare_ok formed original hit
    cases hv : children p ρ c.args with
    | none => simp [hit,hv] at parts
    | some o =>
      have body : Body p ρ c o := by
        rintro us vs rfl _ env bind _ _
        simp only [hit,Option.any_some,hv,bodyTest,bind] at parts
        exact agreesAt_ok parts
      exact ⟨c,rfl,rfl',rfl'.symm ▸ (selected.read scalar).2,
        rfl'.symm ▸ compose selected hv body⟩

end B1.V1.Strict
