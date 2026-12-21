import LeafBody

namespace B1.V1.Leaf
open Surface F0029 Strict
open Machine (Shape)

structure Declaration where
  fn : FnItem
  lexical : Lex.Env
  prior : Machine.Layout
  table : Table
  cost : Size
  kind : Lex.Kind
  result : Shape

-- Static obligations for one entry of the global worklist.
structure Valid (d : Declaration) : Prop where
  slice : Covered d.fn.body
  checked : ∃ out, Lex.helper d.lexical d.fn = some out
  measured : bodySize d.table d.fn = some d.cost
  ret : Lex.scalar d.fn.ret = some d.kind
  shape : shapeOf d.kind = some d.result
  column : Machine.column d.prior d.fn.ret = some d.result
  tags : d.prior.tags = []
  constants : d.prior.constants = []
  ranges : d.prior.ranges = []

variable {d : Declaration} {us vs}

theorem scopedSignature {f : FnItem} {l : Machine.Layout} {bs t code}
    (guarded : (f.kind == .fn && f.typeParams.isEmpty && !f.isSpec &&
      Machine.variableName l f.name.text && f.selfParam.isNone) = true)
    (params : Machine.parameters l f.params = some (formalHints bs))
    (ret : Machine.column l f.ret = some t)
    (read : readBody (l.scope f.params (formalHints bs)) bs t f.body = some code) :
    Machine.scopedValue l false f = some ⟨f.name.text,formalHints bs,t,code⟩ := by
  have keys : (formalHints bs).map Prod.fst = Flat.names bs := by
    simp [formalHints,Flat.names]
  unfold Machine.scopedValue
  simp only [Bool.false_eq_true,ite_false,guarded,guard,params,ret,bind,Option.pure_def,
    Option.bind_some,keys]
  cases eq : f.body with
  | mk ss e sp =>
    rw [eq,readBody] at read
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
    obtain ⟨⟨l',xs,defs⟩,locals,b,last,rfl⟩ := read
    simp only [locals,Option.bind_some,last,ite_true]

theorem Valid.distinct (h : Valid d) (args : Parameters d.fn.params us vs) : (keys vs).Nodup :=
  (checked_helper h.checked.choose_spec args).1

-- Reconstruct the production read independently of argument execution.
-- The same proof will be used again for each genuinely bound callee.
theorem Valid.compile (h : Valid d) (args : Parameters d.fn.params us vs)
    (ctx : SourceSem.Ctx) (ρ : TypedTLA.ValEnv) {n} (hd : d.cost.height ≤ 256)
    (hn : 2 * d.cost.expanded ≤ n) (depth δ) :
    ∃ s code, SourceSem.bindParams ctx ⟨[],none,[]⟩ d.fn.params us = .ok s ∧
      Machine.scopedValue d.prior false d.fn =
        some ⟨d.fn.name.text,formalHints (vars vs),d.result,code⟩ ∧
      Flat.Evidence (vars vs) d.kind code ∧
      Related d.kind (SourceSem.evalBlock n ctx s d.fn.body) (code.evalIn depth δ (enter ρ vs)) := by
  have nd := h.distinct args
  obtain ⟨s,bound,_,aligned⟩ := args.typed nd ctx ρ h.tags h.constants
  obtain ⟨_,check⟩ := h.checked
  unfold Lex.helper at check
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok,Option.some.injEq] at check
  obtain ⟨_,ok,k,ret,bs,params,_,_,v,lex,_,kind,_⟩ := check
  cases Option.some.inj (ret.symm.trans h.ret)
  have eq : bs = vars vs := Option.some.inj (params.symm.trans args.formals)
  subst bs
  have kind := eq_of_beq kind
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨fn,spec⟩,types⟩,self⟩,allowed⟩,_⟩ := ok
  have scan := h.measured
  have pureFn : (d.fn.kind == FnKind.action) = false := by
    cases ty : d.fn.kind <;> rw [ty] at fn <;> first | rfl | contradiction
  rw [bodySize,pureFn] at scan
  have hint := h.shape
  rw [← kind] at hint
  obtain ⟨code,read,proof,run⟩ := body (ctx := ctx) h.slice lex scan aligned hint hd hn depth δ
  have empty : Typed [] ⟨[],none,[]⟩ (fun _ => none) d.prior := Typed.empty h.tags h.constants
  have name := (empty.variable allowed).1
  have decl := scopedSignature (f := d.fn) (by simp only [fn,types,spec,name,self,Bool.and_self])
    (args.signature nd h.tags h.constants h.ranges) h.column read
  exact ⟨s,code,bound,decl,kind ▸ proof,kind ▸ run⟩

theorem resolved {l f code} (hit : Machine.scopedValue l false f = some code) :
    Machine.resolveValue l false f = some code := by
  rw [Machine.resolveValue,hit]
  rfl

end B1.V1.Leaf
