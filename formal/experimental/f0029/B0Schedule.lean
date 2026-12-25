import B0Actions

namespace F0029.B0
open Surface Rules Machine

inductive HasMethod (p : Predicate n) : Machine.Function → Prop where
  | mk : Represents p.body t → HasMethod p ⟨p.decl.name.text,[],.bool,t⟩

def other (s : Source) (f : FnItem) :=
  f.name.text != s.initial.member.text && f.name.text != s.step.member.text

/-- Names for the two loop bodies in resolveInline. The bridge to that
    definition below uses definitional equality, including both branches. -/
def methodStep (f : FnItem) (prev : Layout) : Except Stop (ForInStep Layout) := do
  let mut l := prev
  if f.kind == .fn && f.selfParam.isNone then
    if let some decl := scopedValue l false f then
      let key := l.owner ++ "::" ++ decl.key
      l := {l with functions := l.functions ++ [{decl with key := key}]}
  if f.kind == .fn && f.selfParam.isSome then
    if let some decl := resolveValue l true f then
      l := {l with methods := l.methods ++ [decl]}
  return .yield l

def helperStep (s : Source) (l : Layout) (f : FnItem) (prev : List Helper) :
    Except Stop (ForInStep (List Helper)) := do
  let mut helpers := prev
  if f.kind == .action && f.selfParam.isSome &&
      ![s.initial.member.text,s.step.member.text].contains f.name.text then
    let decl ← need (.action f.name.text) (runBlock l helpers true l.owner f)
    helpers := helpers ++ [decl]
  return .yield helpers

variable {g : Graph} {m : String} {s : Source} {rs : List Reference}

theorem resolve_predicate (d : Declared g m s rs) (prev) {f : FnItem} {p}
    (legalName : identifier f.name.text = true)
    (spec : (predicate s.fs f).Yields p) (room : p.body.depth 1 ≤ 256) :
    f.kind = .fn ∧ f.selfParam.isSome = true ∧ p.decl.name = f.name ∧
      ∃ v, resolveValue (layout s prev) true f = some v ∧ HasMethod p v := by
  obtain ⟨name,spec⟩ := ensure_bind.mp spec
  obtain ⟨e,he,spec⟩ := bind_iff.mp spec
  obtain ⟨⟨x,read⟩,_,spec⟩ := bind_iff.mp spec
  cases pure_iff.mp spec
  obtain ⟨t,ht,rel⟩ := read.resolve (d.layoutFor prev) room
  have info := body_info he
  have mode := info.mode
  simp only [ite_true] at mode
  have recv : f.selfParam.isSome = true := by
    cases h : f.selfParam
    · rw [h] at mode; contradiction
    · rfl
  let v : Machine.Function := ⟨f.name.text,[],.bool,t⟩
  refine ⟨info.kind,recv,rfl,v,?_,.mk rel⟩
  have varname : variableName (layout s prev) f.name.text = true := by
    obtain ⟨ne,ns,hash⟩ := legal legalName
    simp at name
    simp [variableName,layout,ne,ns,hash]
    exact ⟨name.2,name.1⟩
  have direct : scopedValue (layout s prev) true f = some v := by
    obtain ⟨sp,block⟩ := info.tail
    have args : parameters (layout s prev) [] = some [] := rfl
    have col := (bool_column (l := layout s prev) rfl info.result).1
    have valid : (FnKind.fn == FnKind.fn) = true := rfl
    have locals : localBindings Machine.expression ((layout s prev).scope [] []) true [] [] =
        some (layout s prev,[],[]) := rfl
    have val : Machine.expression (layout s prev) true [] (some .bool) e = some t := ht
    simp [scopedValue,info.kind,valid,info.mono,info.ordinary,varname,mode,info.args,
      args,col,block,locals,val,v,guard]
  rw [resolveValue,direct]
  rfl

theorem yield_step {f : FnItem} {xs : List FnItem} {l l' : α}
    {step : FnItem → α → Except Stop (ForInStep α)} (h : step f l = .ok (.yield l')) :
    forIn (f :: xs) l step = forIn xs l' step := by
  rw [List.forIn_cons,h]
  rfl

/-- The prefix is arbitrary, including empty, and every unrequested
    predicate participates. The helper pass adds no declarations. -/
theorem schedule (d : Declared g m s rs) {fs : List FnItem}
    {ps : List (Predicate s.fs.length)} (prev : List Machine.Function)
    (legalNames : ∀ f ∈ fs, identifier f.name.text = true)
    (actions : ∀ f ∈ fs, other s f = false → f.kind = .action)
    (spec : Across (fun f p => (predicate s.fs f).Yields p) (fs.filter (other s)) ps)
    (room : ∀ p ∈ ps, p.body.depth 1 ≤ 256) :
    ∃ ms, forIn fs (layout s prev) methodStep = .ok (layout s (prev ++ ms)) ∧
      Across HasMethod ps ms ∧
      (∀ l, forIn fs [] (helperStep s l) = .ok []) ∧
      ps.map (·.decl.name.text) = (fs.filter (other s)).map (·.name.text) := by
  induction fs generalizing prev ps with
  | nil =>
    simp only [List.filter_nil] at spec
    cases spec
    exact ⟨[],by simp; rfl,.nil,fun _ => rfl,rfl⟩
  | cons f fs ih =>
    obtain ⟨name,ns⟩ := List.forall_mem_cons.mp legalNames
    obtain ⟨act,acts⟩ := List.forall_mem_cons.mp actions
    cases test : other s f with
    | false =>
      simp only [List.filter_cons,test,Bool.false_eq_true,ite_false] at spec ⊢
      obtain ⟨ms,pass,rel,helpers,keys⟩ := ih prev ns acts spec room
      have kind := act test
      have selected : f.name.text = s.initial.member.text ∨ f.name.text = s.step.member.text := by
        simp [other] at test
        by_cases eq : f.name.text = s.initial.member.text
        · exact .inl eq
        · exact .inr (test eq)
      have skip : methodStep f (layout s prev) = .ok (.yield (layout s prev)) := by
        rw [methodStep,kind]; rfl
      have chosen (l) : helperStep s l f [] = .ok (.yield []) := by
        rcases selected with eq | eq <;> simp [helperStep,eq] <;> rfl
      exact ⟨ms,(yield_step skip).trans pass,rel,fun l =>
        (yield_step (chosen l)).trans (helpers l),keys⟩
    | true =>
      simp only [List.filter_cons,test,ite_true] at spec ⊢
      cases spec with
      | @cons _ p _ tail head rest =>
        obtain ⟨hp,rt⟩ := List.forall_mem_cons.mp room
        obtain ⟨k,recv,key,v,ok,rel⟩ := resolve_predicate d prev name head hp
        obtain ⟨ms,pass,rels,helpers,keys⟩ := ih (prev ++ [v]) ns acts rest rt
        have push : methodStep f (layout s prev) = .ok (.yield (layout s (prev ++ [v]))) := by
          have none : f.selfParam.isNone = false := by
            cases eq : f.selfParam <;> rw [eq] at recv <;> first | rfl | contradiction
          simp only [methodStep,k,none,recv,Bool.and_false, Bool.false_eq_true,ite_false,
            show (FnKind.fn == FnKind.fn) = true from rfl,Bool.and_self,ite_true,ok]
          rfl
        have skip (l) : helperStep s l f [] = .ok (.yield []) := by
          rw [helperStep,k]; rfl
        refine ⟨v :: ms,?_,.cons rel rels,fun l =>
          (yield_step (skip l)).trans (helpers l),by simp [key,keys]⟩
        rw [yield_step push]
        simpa using pass

end F0029.B0
