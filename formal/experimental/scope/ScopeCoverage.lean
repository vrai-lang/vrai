import ScopeClassify

/-!
# Site coverage

The classifier only tests what its traversal visits, so a branch the traversal forgets
would silently widen the admitted language. This module rules that out.

`Sub` is the immediate-subterm relation of the Surface syntax, written field by field from
`Surface.Syntax` and independently of `Node.children`: one constructor for each field of
each syntax constructor that holds an expression, block, statement, binder, type or
argument. Patterns hold none. `children_complete` proves that `Node.children` lists every
such subterm. `Root` lists, item by item, every place a declaration of the entry unit or
an entry of the selected model holds syntax. `covered` proves that, for an admitted input,
every node below every root was tested and passed.
-/

namespace Scope
open Surface

inductive Sub : Node → Node → Prop where
  | genericArg : t ∈ ts → Sub (.expr (.mk (.genericPath p ts mem) s)) (.ty t)
  | tupleElem : e ∈ es → Sub (.expr (.mk (.tuple es) s)) (.expr e)
  | setElem : e ∈ es → Sub (.expr (.mk (.set es) s)) (.expr e)
  | seqElem : e ∈ es → Sub (.expr (.mk (.seq es) s)) (.expr e)
  | setOfValue : Sub (.expr (.mk (.setOf v bs f) s)) (.expr v)
  | setOfBinder : b ∈ bs → Sub (.expr (.mk (.setOf v bs f) s)) (.binder b)
  | setOfFilter : Sub (.expr (.mk (.setOf v bs (some x)) s)) (.expr x)
  | seqOfValue : Sub (.expr (.mk (.seqOf v bs f) s)) (.expr v)
  | seqOfBinder : b ∈ bs → Sub (.expr (.mk (.seqOf v bs f) s)) (.binder b)
  | seqOfFilter : Sub (.expr (.mk (.seqOf v bs (some x)) s)) (.expr x)
  | mapKey : (a, b) ∈ ps → Sub (.expr (.mk (.map ps) s)) (.expr a)
  | mapValue : (a, b) ∈ ps → Sub (.expr (.mk (.map ps) s)) (.expr b)
  | mapOfKey : Sub (.expr (.mk (.mapOf a b bs) s)) (.expr a)
  | mapOfValue : Sub (.expr (.mk (.mapOf a b bs) s)) (.expr b)
  | mapOfBinder : x ∈ bs → Sub (.expr (.mk (.mapOf a b bs) s)) (.binder x)
  | structArg : t ∈ ts → Sub (.expr (.mk (.struct p ts fs base) s)) (.ty t)
  | structField : (x, some v) ∈ fs → Sub (.expr (.mk (.struct p ts fs base) s)) (.expr v)
  | structBase : Sub (.expr (.mk (.struct p ts fs (some v)) s)) (.expr v)
  | callee : Sub (.expr (.mk (.call f args) s)) (.expr f)
  | callArg : a ∈ args → Sub (.expr (.mk (.call f args) s)) (.arg a)
  | receiver : Sub (.expr (.mk (.method r m args) s)) (.expr r)
  | methodArg : a ∈ args → Sub (.expr (.mk (.method r m args) s)) (.arg a)
  | fieldBase : Sub (.expr (.mk (.field b x) s)) (.expr b)
  | componentBase : Sub (.expr (.mk (.component b i is) s)) (.expr b)
  | indexBase : Sub (.expr (.mk (.index a b) s)) (.expr a)
  | indexKey : Sub (.expr (.mk (.index a b) s)) (.expr b)
  | unaryOperand : Sub (.expr (.mk (.unary op a) s)) (.expr a)
  | binaryLeft : Sub (.expr (.mk (.binary op a b) s)) (.expr a)
  | binaryRight : Sub (.expr (.mk (.binary op a b) s)) (.expr b)
  | rangeLo : Sub (.expr (.mk (.range a b inc) s)) (.expr a)
  | rangeHi : Sub (.expr (.mk (.range a b inc) s)) (.expr b)
  | ifCond : Sub (.expr (.mk (.if_ c t o) s)) (.expr c)
  | ifThen : Sub (.expr (.mk (.if_ c t o) s)) (.block t)
  | ifElse : Sub (.expr (.mk (.if_ c t (some x)) s)) (.expr x)
  | matchScrutinee : Sub (.expr (.mk (.match_ x arms) s)) (.expr x)
  | matchArm : Arm.mk p b sp ∈ arms → Sub (.expr (.mk (.match_ x arms) s)) (.expr b)
  | guardedScrutinee : Sub (.expr (.mk (.guardedMatch x arms) s)) (.expr x)
  | guardedArm : (Arm.mk p b sp, g) ∈ arms → Sub (.expr (.mk (.guardedMatch x arms) s)) (.expr b)
  | guardedGuard : (Arm.mk p b sp, some g) ∈ arms → Sub (.expr (.mk (.guardedMatch x arms) s)) (.expr g)
  | tryOperand : Sub (.expr (.mk (.try_ a) s)) (.expr a)
  | blockBody : Sub (.expr (.mk (.block b) s)) (.block b)
  | withinBody : Sub (.expr (.mk (.within n b) s)) (.block b)
  | quantBinder : x ∈ bs → Sub (.expr (.mk (.quant q bs b) s)) (.binder x)
  | quantBody : Sub (.expr (.mk (.quant q bs b) s)) (.block b)
  | anyArmsBinder : x ∈ bs → Sub (.expr (.mk (.any bs (.arms es)) s)) (.binder x)
  | anyBlockBinder : x ∈ bs → Sub (.expr (.mk (.any bs (.block b)) s)) (.binder x)
  | anyArm : e ∈ es → Sub (.expr (.mk (.any bs (.arms es)) s)) (.expr e)
  | anyBlock : Sub (.expr (.mk (.any bs (.block b)) s)) (.block b)
  | randomSet : Sub (.expr (.mk (.random n st b) s)) (.expr st)
  | randomBody : Sub (.expr (.mk (.random n st b) s)) (.block b)
  | closureParam : Param.mk x t sp ∈ ps → Sub (.expr (.mk (.closure ps b) s)) (.ty t)
  | closureBody : Sub (.expr (.mk (.closure ps b) s)) (.expr b)
  | lambdaParam : ClosureParam.mk p (some t) sp ∈ ps → Sub (.expr (.mk (.lambda st ps r b) s)) (.ty t)
  | lambdaResult : Sub (.expr (.mk (.lambda st ps (some t) b) s)) (.ty t)
  | lambdaBody : Sub (.expr (.mk (.lambda st ps r b) s)) (.expr b)
  | stmt : x ∈ ss → Sub (.block (.mk ss t s)) (.stmt x)
  | tail : Sub (.block (.mk ss t s)) (.expr t)
  | letType : Sub (.stmt (.let_ p (some t) v s)) (.ty t)
  | letValue : Sub (.stmt (.let_ p t v s)) (.expr v)
  | requireCond : Sub (.stmt (.require c s)) (.expr c)
  | requireLetValue : Sub (.stmt (.requireLet p v s)) (.expr v)
  | binderIn : Sub (.binder (.mk p (.in_ e) s)) (.expr e)
  | binderType : Sub (.binder (.mk p (.type t) s)) (.ty t)
  | typeArg : t ∈ args → Sub (.ty (.mk (.path p args) s)) (.ty t)
  | traitArg : t ∈ args → Sub (.ty (.mk (.anyTrait p args) s)) (.ty t)
  | fnParam : t ∈ ps → Sub (.ty (.mk (.fnType ps r) s)) (.ty t)
  | fnResult : Sub (.ty (.mk (.fnType ps r) s)) (.ty r)
  | tupleType : t ∈ ts → Sub (.ty (.mk (.tuple ts) s)) (.ty t)
  | rangeTypeLo : Sub (.ty (.mk (.range lo hi inc) s)) (.expr lo)
  | rangeTypeHi : Sub (.ty (.mk (.range lo hi inc) s)) (.expr hi)
  | argValue : Sub (.arg (.mk n v)) (.expr v)

theorem children_complete {n m : Node} (h : Sub n m) : m ∈ n.children := by
  cases h <;> simp_all [Node.children] <;>
    first
    | (exact ⟨_, ‹_›, rfl⟩)
    | (exact ⟨_, _, ‹_›, .inl rfl⟩)
    | (exact ⟨_, _, ‹_›, .inr rfl⟩)
    | (exact .inl ⟨_, ‹_›⟩)
    | (exact .inr ⟨_, ‹_›, rfl⟩)
    | (exact .inr ⟨_, ‹_›, .inl rfl⟩)
    | (exact .inr ⟨_, ‹_›, .inr rfl⟩)
    | (exact .inl ⟨_, ‹_›, rfl⟩)
    | (exact .inl ⟨_, ‹_›, by simp⟩)
    | (exact .inr ⟨_, ‹_›, by simp⟩)
    | (exact ⟨_, ‹_›, by simp⟩)
    | (exact .inl ‹_›)
    | (exact .inr ‹_›)
    | (exact .inr ⟨_, _, ‹_›, by simp⟩)

/-- `n` lies `d` immediate-subterm steps below `r`. -/
inductive Path : Node → Node → Nat → Prop where
  | refl (n : Node) : Path n n 0
  | step : Sub a b → Path b n d → Path a n (d + 1)

/-- Preorder visits every node below the root, or emits a cut on the way. -/
theorem preorder_reach {r n : Node} {d : Nat} (h : Path r n d) (k : Nat) :
    Visit.node n ∈ preorder k r ∨ ∃ s, Visit.cut s ∈ preorder k r := by
  induction h generalizing k with
  | refl n =>
    cases k with
    | zero => exact .inr ⟨_, List.mem_singleton_self _⟩
    | succ k => exact .inl (by simp [preorder])
  | step hs _ ih =>
    cases k with
    | zero => exact .inr ⟨_, List.mem_singleton_self _⟩
    | succ k =>
      have hc := children_complete hs
      rcases ih k with h | ⟨s, h⟩
      · exact .inl (by simp only [preorder, List.mem_cons, List.mem_flatMap]; exact .inr ⟨_, hc, h⟩)
      · exact .inr ⟨s, by simp only [preorder, List.mem_cons, List.mem_flatMap]
                          exact .inr ⟨_, hc, h⟩⟩

/-- Where the entry unit holds syntax, written field by field from `Surface.Syntax`.
Test items and use items hold none that a model check reads; other models are not the
selection; trait, spec and interface items, and trait impls, are refused at their item
sites, so their insides never matter. -/
inductive Root (items : List Item) (m : ModelItem) : Node → Prop where
  | implArg (i : ImplItem) (t : TypeExpr) : .impl i ∈ items → t ∈ i.tyArgs → Root items m (.ty t)
  | implParam (i : ImplItem) (f : FnItem) (x : Ident) (t : TypeExpr) (sp : Span) :
      .impl i ∈ items → f ∈ i.items → Param.mk x t sp ∈ f.params → Root items m (.ty t)
  | implRet (i : ImplItem) (f : FnItem) : .impl i ∈ items → f ∈ i.items → Root items m (.ty f.ret)
  | implBody (i : ImplItem) (f : FnItem) : .impl i ∈ items → f ∈ i.items →
      Root items m (.block f.body)
  | fnParam (f : FnItem) (x : Ident) (t : TypeExpr) (sp : Span) :
      .fn f ∈ items → Param.mk x t sp ∈ f.params → Root items m (.ty t)
  | fnRet (f : FnItem) : .fn f ∈ items → Root items m (.ty f.ret)
  | fnBody (f : FnItem) : .fn f ∈ items → Root items m (.block f.body)
  | field (st : StructItem) (fd : FieldDecl) : .struct st ∈ items → fd ∈ st.fields →
      Root items m (.ty fd.ty)
  | derivedParam (st : StructItem) (f : FnItem) (x : Ident) (t : TypeExpr) (sp : Span) :
      .struct st ∈ items → f ∈ st.derived → Param.mk x t sp ∈ f.params → Root items m (.ty t)
  | derivedRet (st : StructItem) (f : FnItem) : .struct st ∈ items → f ∈ st.derived →
      Root items m (.ty f.ret)
  | derivedBody (st : StructItem) (f : FnItem) : .struct st ∈ items → f ∈ st.derived →
      Root items m (.block f.body)
  | positional (n : Ident) (ps : List Ident) (cs : List CtorDecl) (sp : Span) (c : CtorDecl)
      (ts : List TypeExpr) (t : TypeExpr) : .type ⟨n, ps, .variant cs, sp⟩ ∈ items → c ∈ cs →
      c.payload = .positional ts → t ∈ ts → Root items m (.ty t)
  | named (n : Ident) (ps : List Ident) (cs : List CtorDecl) (sp : Span) (c : CtorDecl)
      (fs : List FieldDecl) (fd : FieldDecl) : .type ⟨n, ps, .variant cs, sp⟩ ∈ items → c ∈ cs →
      c.payload = .named fs → fd ∈ fs → Root items m (.ty fd.ty)
  | alias (n : Ident) (ps : List Ident) (t : TypeExpr) (sp : Span) :
      .type ⟨n, ps, .alias t, sp⟩ ∈ items → Root items m (.ty t)
  | constType (c : ConstItem) : .const c ∈ items → Root items m (.ty c.ty)
  | constValue (c : ConstItem) (v : Expr) : .const c ∈ items → c.value = some v →
      Root items m (.expr v)
  | entryConst (x : Ident) (v : Expr) (sp : Span) : .const x v sp ∈ m.entries →
      Root items m (.expr v)

def siteOf (c : Ctx) : Visit → Site
  | .node n => .node c n
  | .cut s => .cut s

theorem visits_eq (c : Ctx) (k : Nat) (n : Node) : visits c k n = (preorder k n).map (siteOf c) := by
  unfold visits; congr

theorem mem_indexed {α} {x : α} {xs : List α} (i : Nat) (h : x ∈ xs) : ∃ j, (j, x) ∈ indexed i xs := by
  have : x ∈ (indexed i xs).map Prod.snd := by rw [indexed_snd]; exact h
  obtain ⟨⟨j, y⟩, hm, rfl⟩ := List.mem_map.mp this
  exact ⟨j, hm⟩

theorem sig_mem {f : FnItem} (h : Param.mk x t sp ∈ f.params) : t ∈ signature f := by
  simp only [signature, List.mem_append, List.mem_map, List.mem_singleton]
  exact .inl ⟨_, h, rfl⟩

theorem ret_mem (f : FnItem) : f.ret ∈ signature f := by simp [signature]

/-- Every root's preorder is part of the body sites, under some context. -/
theorem root_sites {lim : Limits} {items : List Item} {m : ModelItem} {d : Decls} {r : Node}
    (h : Root items m r) : ∃ c, ∀ v ∈ preorder lim.depth r, siteOf c v ∈ bodySites lim items m d := by
  have item : ∀ {it x}, it ∈ items → x ∈ itemBodySites lim d it → x ∈ bodySites lim items m d :=
    fun hit hx => List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hit, hx⟩)
  have vis : ∀ {c : Ctx} {n : Node} {v : Visit}, v ∈ preorder lim.depth n →
      siteOf c v ∈ visits c lim.depth n := fun hv => by
    rw [visits_eq]; exact List.mem_map_of_mem hv
  have sig : ∀ {c : Ctx} {f : FnItem} {t : TypeExpr} {v : Visit}, t ∈ signature f →
      v ∈ preorder lim.depth (.ty t) →
      c = ⟨d, .typeOf f.name.text, []⟩ → siteOf c v ∈ itemBodySites.sigSites lim d f :=
    fun ht hv hc => List.mem_flatMap.mpr ⟨_, ht, hc ▸ vis hv⟩
  have ctor : ∀ {it : Item} {cs : List CtorDecl} {c : CtorDecl} {x}, it ∈ items →
      itemBodySites lim d it = cs.flatMap (fun c => match c.payload with
        | .none => []
        | .positional ts => ts.flatMap fun t => visits ⟨d, .typeOf c.name.text, []⟩ lim.depth (.ty t)
        | .named fs => fs.flatMap fun fd => visits ⟨d, .typeOf c.name.text, []⟩ lim.depth (.ty (FieldDecl.ty fd))) →
      c ∈ cs → x ∈ (match c.payload with
        | .none => []
        | .positional ts => ts.flatMap fun t => visits ⟨d, .typeOf c.name.text, []⟩ lim.depth (.ty t)
        | .named fs => fs.flatMap fun fd => visits ⟨d, .typeOf c.name.text, []⟩ lim.depth (.ty (FieldDecl.ty fd))) →
      x ∈ bodySites lim items m d :=
    fun hi he hc hx => item hi (he ▸ List.mem_flatMap.mpr ⟨_, hc, hx⟩)
  cases h with
  | implArg i t hi ht =>
    refine ⟨⟨d, .typeOf i.ty.text, []⟩, fun v hv => item hi ?_⟩
    simp only [itemBodySites]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, vis hv⟩)
  | implParam i f _ t _ hi hf hp =>
    refine ⟨⟨d, .typeOf f.name.text, []⟩, fun v hv => item hi ?_⟩
    simp only [itemBodySites]
    refine List.mem_append_right _ ?_
    split
    · exact List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_of_mem _ (List.mem_append_left _ (sig (sig_mem hp) hv rfl))⟩
    · obtain ⟨j, hj⟩ := mem_indexed 0 hf
      exact List.mem_flatMap.mpr ⟨(j, f), hj, List.mem_cons_of_mem _ (List.mem_append_left _ (sig (sig_mem hp) hv rfl))⟩
  | implRet i f hi hf =>
    refine ⟨⟨d, .typeOf f.name.text, []⟩, fun v hv => item hi ?_⟩
    simp only [itemBodySites]
    refine List.mem_append_right _ ?_
    split
    · exact List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_of_mem _ (List.mem_append_left _ (sig (ret_mem f) hv rfl))⟩
    · obtain ⟨j, hj⟩ := mem_indexed 0 hf
      exact List.mem_flatMap.mpr ⟨(j, f), hj, List.mem_cons_of_mem _ (List.mem_append_left _ (sig (ret_mem f) hv rfl))⟩
  | implBody i f hi hf =>
    by_cases hg : i.typeParams.length = 1
    · refine ⟨⟨d, .genericFn f.name.text (i.typeParams.map (·.text)), envOf d f⟩, fun v hv => item hi ?_⟩
      simp only [itemBodySites, hg, ite_true]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_of_mem _ (List.mem_append_right _ (vis hv))⟩)
    · obtain ⟨j, hj⟩ := mem_indexed 0 hf
      refine ⟨⟨d, .helper j f.name.text, envOf d f⟩, fun v hv => item hi ?_⟩
      simp only [itemBodySites, hg, ite_false]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(j, f), hj, List.mem_cons_of_mem _ (List.mem_append_right _ (vis hv))⟩)
  | fnParam f _ t _ hi hp =>
    refine ⟨⟨d, .typeOf f.name.text, []⟩, fun v hv => item hi ?_⟩
    simp only [itemBodySites]
    exact List.mem_append_left _ (sig (sig_mem hp) hv rfl)
  | fnRet f hi =>
    refine ⟨⟨d, .typeOf f.name.text, []⟩, fun v hv => item hi ?_⟩
    simp only [itemBodySites]
    exact List.mem_append_left _ (sig (ret_mem f) hv rfl)
  | fnBody f hi =>
    refine ⟨⟨d, .closedFn f.name.text, envOf d f⟩, fun v hv => item hi ?_⟩
    simp only [itemBodySites]
    exact List.mem_append_right _ (vis hv)
  | field st fd hi hf =>
    refine ⟨⟨d, .typeOf fd.name.text, []⟩, fun v hv => item hi ?_⟩
    simp only [itemBodySites]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨fd, hf, vis hv⟩)
  | derivedParam st f _ t _ hi hf hp =>
    refine ⟨⟨d, .typeOf f.name.text, []⟩, fun v hv => item hi ?_⟩
    simp only [itemBodySites]
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨f, hf, List.mem_cons_of_mem _ (List.mem_append_left _ (sig (sig_mem hp) hv rfl))⟩)
  | derivedRet st f hi hf =>
    refine ⟨⟨d, .typeOf f.name.text, []⟩, fun v hv => item hi ?_⟩
    simp only [itemBodySites]
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨f, hf, List.mem_cons_of_mem _ (List.mem_append_left _ (sig (ret_mem f) hv rfl))⟩)
  | derivedBody st f hi hf =>
    refine ⟨⟨d, .closedFn f.name.text, envOf d f⟩, fun v hv => item hi ?_⟩
    simp only [itemBodySites]
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨f, hf, List.mem_cons_of_mem _ (List.mem_append_right _ (vis hv))⟩)
  | positional n ps cs sp c ts t hi hc hp ht =>
    refine ⟨⟨d, .typeOf c.name.text, []⟩, fun v hv => ctor hi rfl hc ?_⟩
    rw [hp]
    exact List.mem_flatMap.mpr ⟨t, ht, vis hv⟩
  | named n ps cs sp c fs fd hi hc hp hf =>
    refine ⟨⟨d, .typeOf c.name.text, []⟩, fun v hv => ctor hi rfl hc ?_⟩
    rw [hp]
    exact List.mem_flatMap.mpr ⟨fd, hf, vis hv⟩
  | alias n ps t sp hi =>
    refine ⟨⟨d, .typeOf n.text, []⟩, fun v hv => item hi ?_⟩
    simp only [itemBodySites]
    exact vis hv
  | constType c hi =>
    refine ⟨⟨d, .typeOf c.name.text, []⟩, fun v hv => item hi ?_⟩
    simp only [itemBodySites]
    exact List.mem_append_left _ (vis hv)
  | constValue c x hi hv' =>
    refine ⟨⟨d, .constValue c.name.text, []⟩, fun v hv => item hi ?_⟩
    simp only [itemBodySites, hv', Option.map, Option.getD]
    exact List.mem_append_right _ (vis hv)
  | entryConst x v sp he =>
    refine ⟨⟨d, .constValue x.text, []⟩, fun w hw => ?_⟩
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, he, vis hw⟩)

/-- The items of the entry unit. -/
def entryItems (g : Graph) : List Item := (g.files.head?.map (·.ast.items)).getD []

theorem item_sites (d : Decls) {it : Item} :
    ∀ {p : Nat} {items : List Item}, it ∈ items → ∃ q, Site.item it d q ∈ itemSites d p items
  | _, [], h => absurd h (List.not_mem_nil)
  | p, x :: rest, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨p, by simp [itemSites]⟩
    · obtain ⟨q, hq⟩ := item_sites d (p := max p ((itemClass x).getD 0)) h
      exact ⟨q, by simp only [itemSites, List.mem_cons]; exact .inr hq⟩

theorem entry_sites {e : ModelEntry} :
    ∀ {p : Option Nat} {es : List (Nat × ModelEntry)} {j : Nat}, (j, e) ∈ es →
      ∃ q, Site.entry j e q ∈ (entrySites p es).1
  | _, [], _, h => absurd h (List.not_mem_nil)
  | p, (j', e') :: rest, j, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨p, by simp [entrySites]⟩
    · obtain ⟨q, hq⟩ := entry_sites (p := nextPhase p e') h
      exact ⟨q, by simp only [entrySites, List.mem_cons]; exact .inr hq⟩

/-- The model's sites are part of the catalog of the input that selects it. -/
theorem model_sites {lim : Limits} {g : Graph} {call : Invocation} {m : ModelItem}
    (hm : modelsNamed (entryItems g) call.model = [m]) {x : Site}
    (hx : x ∈ modelSites lim (entryItems g) m) : x ∈ (catalog lim g call).occs := by
  simp only [entryItems] at hm hx
  simp only [catalog, mem_ordered, sites, hm]
  simp [hx]

/-- **Site coverage.** For an input in scope, every syntax node below any place the entry
unit or the selected model holds syntax, at any nesting, is a site of the catalog, and its
test passed. A traversal that skipped a field would leave some such node without a site, so
a missing branch cannot widen the admitted language: a node too deep for the budget leaves
a cut site, which refuses the input. -/
theorem covered {lim : Limits} {g : Graph} {call : Invocation} {m : ModelItem} {r n : Node}
    {k : Nat} (h : InScope lim g call) (hm : modelsNamed (entryItems g) call.model = [m])
    (hr : Root (entryItems g) m r) (hp : Path r n k) :
    ∃ c, Site.node c n ∈ (catalog lim g call).occs ∧ nodeTest c n = none := by
  obtain ⟨c, hc⟩ := root_sites (lim := lim) (d := declsOf lim.depth (entryItems g) m) hr
  have mem : ∀ v ∈ preorder lim.depth r, siteOf c v ∈ (catalog lim g call).occs := fun v hv =>
    model_sites hm (by
      unfold modelSites
      simp only [List.mem_append]
      exact .inr (hc v hv))
  rcases preorder_reach hp lim.depth with hn | ⟨s, hs⟩
  · exact ⟨c, mem _ hn, h _ (mem _ hn)⟩
  · have := h _ (mem _ hs)
    simp [catalog, siteTest, siteOf] at this

/-- Every item of the entry unit has an item site, and every entry of the selected model
an entry site; for an input in scope, each test passed. -/
theorem covered_items {lim : Limits} {g : Graph} {call : Invocation} {m : ModelItem}
    (h : InScope lim g call) (hm : modelsNamed (entryItems g) call.model = [m]) {it : Item}
    (hi : it ∈ entryItems g) :
    ∃ d q, Site.item it d q ∈ (catalog lim g call).occs ∧ itemTest it d q = none := by
  have tested (d : Decls) : ∃ q, Site.item it d q ∈ declarationSites d (entryItems g) := by
    unfold declarationSites
    split
    · exact ⟨0, List.mem_map_of_mem hi⟩
    · exact item_sites d hi
  obtain ⟨q, hq⟩ := tested (declsOf lim.depth (entryItems g) m)
  have mem := model_sites (lim := lim) (call := call) hm (x := .item it _ q) (by
    unfold modelSites
    simp only [List.mem_append]
    exact .inl (.inl (.inr hq)))
  exact ⟨_, q, mem, h _ mem⟩

theorem covered_entries {lim : Limits} {g : Graph} {call : Invocation} {m : ModelItem}
    (h : InScope lim g call) (hm : modelsNamed (entryItems g) call.model = [m]) {e : ModelEntry}
    (he : e ∈ m.entries) :
    ∃ j q, Site.entry j e q ∈ (catalog lim g call).occs ∧ entryTest j e q = none := by
  have : e ∈ (indexed 0 m.entries).map Prod.snd := by rw [indexed_snd]; exact he
  obtain ⟨⟨j, e'⟩, hj, hee⟩ := List.mem_map.mp this
  simp only at hee
  subst hee
  obtain ⟨q, hq⟩ := entry_sites (p := none) hj
  have mem := model_sites (lim := lim) (call := call) hm (x := .entry j e' q) (by
    unfold modelSites
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inr hq)))))))
  exact ⟨j, q, mem, h _ mem⟩

/-! ## Model entry values and request elements -/

/-- An admitted `set` entry is one of the five listed keys, and its value has the exact
shape the grammar lists: a qualified action path, a Boolean, or a request list whose
elements `covered_elements` covers. -/
theorem entry_value {j : Nat} {q : Option Nat} {k : Ident} {v : Expr} {s : Span}
    (h : entryTest j (.set k v s) q = none) :
    ((k.text = "init" ∨ k.text = "next") ∧ v.isRef = true) ∨
    (k.text = "deadlock" ∧ ∃ b sp, v = .mk (.bool b) sp) ∨
    k.text = "assumptions" ∨ k.text = "invariants" := by
  by_cases h1 : k.text = "init"
  · have hc : setClass k v = .ordered 2 := by simp [setClass, h1]
    simp only [entryTest, entryClass, hc] at h
    split at h
    · simp only [entryShape, h1, true_or, ite_true] at h
      split at h
      · exact .inl ⟨.inl h1, ‹_›⟩
      · cases h
    · cases h
  by_cases h2 : k.text = "next"
  · have hc : setClass k v = .ordered 3 := by simp [setClass, h2]
    simp only [entryTest, entryClass, hc] at h
    split at h
    · simp only [entryShape, h2, or_true, ite_true] at h
      split at h
      · exact .inl ⟨.inr h2, ‹_›⟩
      · cases h
    · cases h
  by_cases h3 : k.text = "assumptions"
  · exact .inr (.inr (.inl h3))
  by_cases h4 : k.text = "invariants"
  · exact .inr (.inr (.inr h4))
  by_cases h5 : k.text = "deadlock"
  · have hc : setClass k v = .ordered 6 := by simp [setClass, h5]
    simp only [entryTest, entryClass, hc] at h
    split at h
    · simp only [entryShape, h5, ite_true] at h
      obtain ⟨kd, sp⟩ := v
      cases kd <;> simp at h
      exact .inr (.inl ⟨h5, _, _, rfl⟩)
    · cases h
  exfalso
  cases hc : setClass k v with
  | ordered c =>
    simp only [setClass, h1, h2, h3, h4, h5, ite_false] at hc
    split at hc
    · split at hc <;> cases hc
    · split at hc <;> cases hc
  | _ => simp [entryTest, entryClass, hc] at h

/-- The elements of a request entry's value: a list literal's elements, else the value. -/
def requestElems : Expr → List Expr
  | .mk (.seq xs) _ => xs
  | v => [v]

theorem elems_of_set {l : RequestList} {j : Nat} {k : Ident} {v : Expr} {s : Span}
    (hl : requestList k = some l) :
    ∃ r, setEntry j k v s = .requests r ∧ r.list = l ∧ r.elems = elemsOf l j (requestElems v) := by
  obtain ⟨kd, vs⟩ := v
  cases kd <;> simp [setEntry, hl, requestElems]

theorem mem_elemsOf {l : RequestList} {j : Nat} {xs : List Expr} {x : Expr} (hx : x ∈ xs) :
    ∃ i, (⟨l, j, i, x⟩ : RequestOcc) ∈ elemsOf l j xs := by
  obtain ⟨i, hi⟩ := mem_indexed 0 hx
  exact ⟨i, List.mem_map.mpr ⟨(i, x), hi, rfl⟩⟩

/-- **Request elements.** For an input in scope, every element of every request list of
the selected model is an element site of the catalog, and its test passed. -/
theorem covered_elements {lim : Limits} {g : Graph} {call : Invocation} {m : ModelItem}
    (h : InScope lim g call) (hm : modelsNamed (entryItems g) call.model = [m])
    {k : Ident} {v x : Expr} {s : Span} {l : RequestList}
    (he : ModelEntry.set k v s ∈ m.entries) (hl : requestList k = some l)
    (hx : x ∈ requestElems v) :
    ∃ o d, o.expr = x ∧ o.list = l ∧ Site.element o d ∈ (catalog lim g call).occs ∧
      elementTest o d = none := by
  obtain ⟨j, hj⟩ := mem_indexed 0 he
  obtain ⟨r, hr, hrl, hre⟩ := elems_of_set (j := j) (v := v) (s := s) hl
  obtain ⟨i, ho⟩ := mem_elemsOf (l := l) (j := j) hx
  rw [← hre] at ho
  let inv := inventory lim.depth (entryItems g) m
  have hent : EntryOcc.requests r ∈ inv.entries := by
    simp only [inv, inventory, List.mem_map]
    exact ⟨(j, .set k v s), hj, hr⟩
  have hreq : (⟨l, j, i, x⟩ : RequestOcc) ∈ inv.requests l := by
    simp only [Inventory.requests, List.mem_flatMap]
    exact ⟨_, hent, by simp [hrl, ho]⟩
  have hall : (⟨l, j, i, x⟩ : RequestOcc) ∈ inv.assumptions ++ inv.invariants := by
    cases l with
    | assumptions => exact List.mem_append_left _ hreq
    | invariants => exact List.mem_append_right _ hreq
  have mem := model_sites (lim := lim) (call := call) hm
    (x := .element ⟨l, j, i, x⟩ (declsOf lim.depth (entryItems g) m)) (by
      unfold modelSites
      simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (.inr (List.mem_map_of_mem hall))))))
  exact ⟨_, _, rfl, rfl, mem, h _ mem⟩

/-! ## Members, options and the invocation -/

theorem body_site {lim : Limits} {g : Graph} {call : Invocation} {m : ModelItem}
    (hm : modelsNamed (entryItems g) call.model = [m]) {x : Site}
    (hx : x ∈ bodySites lim (entryItems g) m (declsOf lim.depth (entryItems g) m)) :
    x ∈ (catalog lim g call).occs :=
  model_sites hm (by unfold modelSites; simp only [List.mem_append]; exact .inr hx)

/-- **Members.** For an input in scope, every function of every impl and every derived
function of every struct in the entry unit is a member site whose test passed. -/
theorem covered_members {lim : Limits} {g : Graph} {call : Invocation} {m : ModelItem}
    (h : InScope lim g call) (hm : modelsNamed (entryItems g) call.model = [m]) {f : FnItem} :
    ((∃ i, Item.impl i ∈ entryItems g ∧ f ∈ i.items) ∨
      (∃ st, Item.struct st ∈ entryItems g ∧ f ∈ st.derived)) →
    ∃ gen, Site.member f gen ∈ (catalog lim g call).occs ∧ memberTest f gen = none := by
  intro hf
  let d := declsOf lim.depth (entryItems g) m
  have item : ∀ {it x}, it ∈ entryItems g → x ∈ itemBodySites lim d it →
      x ∈ (catalog lim g call).occs := fun hit hx =>
    body_site hm (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hit, hx⟩))
  rcases hf with ⟨i, hi, hf⟩ | ⟨st, hs, hf⟩
  · by_cases hg : i.typeParams.length = 1
    · have mem : Site.member f true ∈ (catalog lim g call).occs := item hi (by
        simp only [itemBodySites, hg, ite_true]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_self⟩))
      exact ⟨true, mem, h _ mem⟩
    · obtain ⟨j, hj⟩ := mem_indexed 0 hf
      have mem : Site.member f false ∈ (catalog lim g call).occs := item hi (by
        simp only [itemBodySites, hg, ite_false]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(j, f), hj, List.mem_cons_self⟩))
      exact ⟨false, mem, h _ mem⟩
  · have mem : Site.member f false ∈ (catalog lim g call).occs := item hs (by
      simp only [itemBodySites]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_self⟩))
    exact ⟨false, mem, h _ mem⟩

theorem invocation_site {lim : Limits} {g : Graph} {call : Invocation} {x : Site}
    (hx : x ∈ sites lim g call) : x ∈ (catalog lim g call).occs := by
  simp only [catalog, mem_ordered]; exact hx

/-- **The invocation.** An input in scope is one file, the entry, with no `use` items;
it names exactly one model; it selects one certification mode; and every option passed its test in that mode. -/
theorem covered_invocation {lim : Limits} {g : Graph} {call : Invocation}
    (h : InScope lim g call) :
    g.files.length = 1 ∧ (∃ f rest, g.files = f :: rest ∧ f.path = g.entry) ∧
    (∀ it ∈ entryItems g, ∀ u, it ≠ .use u) ∧
    (modelsNamed (entryItems g) call.model).length = 1 ∧
    (modeOf call.options).isSome = true ∧
    ∀ o ∈ call.options, optionTest call.model (modeOf call.options) o.1 o.2 = none := by
  have t := fun {x} (hx : x ∈ sites lim g call) => h x (invocation_site hx)
  have hf := t (x := .files g.files.length
    (match g.files with | f :: _ => decide (f.path = g.entry) | [] => false)) (by
    simp only [sites]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))))))
  have hs := t (x := .selection call.model (modelsNamed (entryItems g) call.model).length)
    (by
      simp only [sites]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))))
  have ho := t (x := .optIn (modeOf call.options)) (by
    simp only [sites]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  simp only [catalog, siteTest] at hf hs ho
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases c : g.files.length = 1 <;> simp_all
  · revert hf
    cases hg : g.files with
    | nil => simp
    | cons f rest => intro hf; by_cases c : f.path = g.entry <;> simp_all
  · intro it hit u hu
    subst hu
    have := t (x := .useItem u.span) (by
      simp only [sites]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, by simpa [entryItems] using hit, rfl⟩))))))
    simp [catalog, siteTest] at this
  · by_cases c : (modelsNamed (entryItems g) call.model).length = 1 <;> simp_all
  · revert ho; cases modeOf call.options <;> simp
  · intro o ho'
    have := t (x := .option call.model (modeOf call.options) o.1 o.2) (by
      simp only [sites]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨o, ho', rfl⟩))))
    simpa [catalog, siteTest] using this

end Scope
