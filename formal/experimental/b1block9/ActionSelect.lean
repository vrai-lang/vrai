import ActionMethods

namespace B1.V1.Actions
open Surface F0029 Receiver Strict SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {f : FnItem} {env : Lex.Env} {ctx : SourceSem.Ctx} {l : Machine.Layout}

def select (h : Header) (key : String) := h.methods.find? (·.name.text == key)

private theorem found {key} (has : (h.methods.map (·.name.text)).contains key = true) :
    ∃ f, select h key = some f := by
  obtain ⟨f,mem,named⟩ := List.mem_map.mp (List.contains_iff_mem.mp has)
  unfold select
  cases hit : h.methods.find? (·.name.text == key) with
  | some x => exact ⟨_,rfl⟩
  | none => exact (List.find?_eq_none.mp hit f mem (by simp [named])).elim

theorem selected (s : Formed g c h q) :
    ∃ i j, select h h.init = some i ∧ select h h.next = some j := by
  have run := s.lexical
  unfold Lex.resolveAll at run
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok] at run
  obtain ⟨_,_,_,ok,_⟩ := run
  simp only [Bool.and_eq_true] at ok
  obtain ⟨i,a⟩ := found (h := h) (key := h.init) ok.1.2
  obtain ⟨j,b⟩ := found (h := h) (key := h.next) ok.2
  exact ⟨i,j,a,b⟩

private theorem charged {xs : List FnItem} {ys : List Size} {t}
    (cost : xs.mapM (bodySize t) = some ys) (mem : f ∈ xs) :
    ∃ z, bodySize t f = some z ∧ z ∈ ys := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at cost
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at cost
    obtain ⟨v,h,_,rest,rfl⟩ := cost
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,h,by simp⟩
    · obtain ⟨z,hit,tail⟩ := ih rest later
      exact ⟨z,hit,List.mem_cons_of_mem _ tail⟩

theorem budget (s : Formed g c h q) (bound : Within q.cost) (mem : f ∈ h.methods) :
    ∃ z fields ranges roots, bodySize (prices h) f = some z ∧
      Within (total fields ranges roots) ∧ z ∈ roots := by
  have counts := s.counted
  simp only [costs,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at counts
  obtain ⟨_,_,t,charge,ys,fees,tot⟩ := counts
  obtain ⟨z,fee,here⟩ := charged fees mem
  rw [← tot] at bound
  exact ⟨z,_,_,_,by simpa [prices,charge] using fee,bound,List.mem_append_right _ here⟩

structure Decl (h : Header) (f : FnItem) (recv : Bool) : Prop where
  action : (f.kind == .action) = true
  ret : Machine.bare f.ret = some h.state.name.text
  types : f.typeParams.isEmpty = true
  spec : (!f.isSpec) = true
  params : f.params = []
  self : (if recv then f.selfParam.map (·.mode) == some .move else f.selfParam.isNone) = true

private theorem decl {recv}
    (a : (!f.isSpec && f.typeParams.isEmpty && f.params.isEmpty && Lex.allowed f.name.text) = true)
    (b : (f.kind == .action && B0.namedType h.state.name.text f.ret) = true)
    (r : (if recv then f.selfParam.map (·.mode) == some .move else f.selfParam.isNone) = true) :
    Decl h f recv := by
  simp only [Bool.and_eq_true] at a b
  refine ⟨b.1,?_,a.1.1.2,a.1.1.1,List.isEmpty_iff.mp a.1.2,r⟩
  have ty := b.2
  generalize f.ret = t at ty ⊢
  unfold B0.namedType at ty
  split at ty <;> try contradiction
  exact congrArg some (eq_of_beq ty)

theorem initialRead (s : Formed g c h q) (pick : select h h.init = some f) :
    Decl h f false ∧ ∃ e p v, f.body = .mk [] e p ∧
      Lex.writes (Lex.resolve 127) (locals h false) true e = some v := by
  obtain ⟨_,lex⟩ := methods s f (List.mem_of_find?_eq_some pick)
  unfold select at pick
  have key := List.find?_some pick
  change (f.name.text == h.init) = true at key
  unfold Lex.method at lex
  simp only [key,Bool.or_true,ite_true,bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok] at lex
  obtain ⟨_,spec,_,act,_,recv,body⟩ := lex
  refine ⟨decl spec act recv,?_⟩
  split at body <;> try contradiction
  obtain ⟨v,hit,_⟩ := Option.bind_eq_some_iff.mp body
  exact ⟨_,_,v,by assumption,hit⟩

theorem nextRead (s : Formed g c h q) (pick : select h h.next = some f) :
    Decl h f true ∧ ∃ v, Lex.block (Lex.resolve 127) (locals h true) true f.body = some v := by
  obtain ⟨_,lex⟩ := methods s f (List.mem_of_find?_eq_some pick)
  unfold select at pick
  have key := List.find?_some pick
  change (f.name.text == h.next) = true at key
  have other : (f.name.text == h.init) = false := by
    obtain ⟨_,o⟩ := originalOf s
    rw [eq_of_beq key,beq_eq_false_iff_ne]
    exact Ne.symm (bne_iff_ne.mp o.different)
  unfold Lex.method at lex
  simp only [key,other,Bool.true_or,ite_true,Bool.false_eq_true,ite_false,bind,
    Option.bind_eq_some_iff,Option.pure_def,guard_ok] at lex
  obtain ⟨_,spec,_,act,_,recv,v,body,_⟩ := lex
  exact ⟨decl spec act recv,v,body⟩


-- Every other declaration is a predicate, requested or otherwise. The
-- action-helper loop cannot acquire a third selected action.
theorem otherMethod (s : Formed g c h q) (mem : f ∈ h.methods)
    (i : f.name.text ≠ h.init) (j : f.name.text ≠ h.next) :
    (f.kind == .fn) = true ∧ B0.namedType "Bool" f.ret = true ∧
    (f.selfParam.map (·.mode) == some .move) = true ∧ f.params = [] := by
  obtain ⟨_,lex⟩ := methods s f mem
  unfold Lex.method at lex
  simp only [beq_eq_false_iff_ne.mpr i,beq_eq_false_iff_ne.mpr j,Bool.false_or,
    Bool.false_eq_true,ite_false,bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok] at lex
  obtain ⟨_,spec,_,kind,_,recv,_⟩ := lex
  simp only [Bool.and_eq_true] at kind spec
  exact ⟨kind.1,kind.2,recv,List.isEmpty_iff.mp spec.1.2⟩


end B1.V1.Actions
