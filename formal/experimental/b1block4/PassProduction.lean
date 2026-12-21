import PassPrefix
import B0Schedule

namespace B1.V1.Pass
open Surface F0029
open Machine (Stop need)

variable {g : Graph} {c : Scope.Invocation} {h : Header} {q : Candidate}
  {xs : List Entry} {base last : Machine.Layout}

structure Finished (base : Machine.Layout) (xs : List Entry) (fs : List FnItem)
    (last : Machine.Layout) : Prop where
  built : Built base xs last
  firstPass : first base fs = .ok (last,[])
  loop : rounds base fs = .ok (last,fs)
  ordered : reorder last fs = .ok last.functions

theorem finish (s : Source g c h q xs) (clean : Clean base) (empty : base.functions = [])
    (stepOK : Compile base xs) :
    ∃ last, Finished base xs (globals h.items) last := by
  obtain ⟨l,run,b⟩ := walk stepOK s.ordered (List.nil_append xs).symm (.empty clean empty)
  rw [← s.original]
  exact ⟨l,b,run,once run,b.reorder s.unique⟩

-- Preconditions of the production cut, only through stateBounds.
structure Setup (items : List Item) (input : Frame.Input) (st : StructItem)
    (i : ImplItem) (base : Machine.Layout) (state : Machine.Shape)
    (generated : Option Machine.Term) : Prop where
  record : items.filterMap (fun
    | .struct r => if r.name.text == input.init.owner.text then some r else none
    | _ => none) = [st]
  impl : items.filterMap (fun | .impl x => some x | _ => none) = [i]
  checks : (st.typeParams.isEmpty && st.derived.isEmpty && i.ty.text == st.name.text &&
    i.tyArgs.isEmpty && i.typeParams.isEmpty && i.traitPath.isNone &&
    i.traitArgs.isEmpty && i.bounds.isEmpty && Machine.distinct (i.items.map (·.name.text)) &&
    Machine.distinct ((globals items).map (·.name.text)) && input.init.owner.text == st.name.text &&
    input.next.owner.text == st.name.text && input.init.member.text != input.next.member.text) = true
  env : Machine.environment input items st = .ok base
  packed : Machine.pack Machine.Shape.pair (base.columns.map Prod.snd) = some state
  bounds : Machine.stateBounds base st.fields = some generated

-- The continuation of the existing producer. Its outcome is unconstrained.
-- The equation below checks this cut by definitional equality against
-- resolveInline, including the retry branch in the outer loop.
def remaining (h : Frame.Input) (fs : List FnItem) (l : Machine.Layout)
    (state : Machine.Shape) (generated : Option Machine.Term) : Run Machine.Program := do
  let l ← forIn fs l B0.methodStep
  let predicates := l.methods.filterMap fun f =>
    if f.params.isEmpty && f.result == .bool then some (f.key,f.body) else none
  let selected := [h.init.member.text,h.next.member.text]
  let mut helpers := []
  for f in fs do
    if f.kind == .action && f.selfParam.isSome && !selected.contains f.name.text then
      let decl ← need (.action f.name.text) (Machine.runBlock l helpers true l.owner f)
      helpers := helpers ++ [decl]
  let read := fun (x : String) (recv : Bool) => do
    let f ← fs.find? (·.name.text == x)
    guard f.params.isEmpty
    return (← Machine.runBlock l helpers recv l.owner f).body
  let init ← need (.action h.init.member.text) (read h.init.member.text false)
  let next ← need (.action h.next.member.text) (read h.next.member.text true)
  unless generated.isSome || !h.invs.isEmpty || (h.deadlock && match h.tail with
    | .plain => true | _ => false) do throw .requests
  return ⟨l.owner,state,init,next,helpers,l.functions,predicates,generated,l.constants,l.methods,l.ranges⟩

private theorem ok_bind {a : α} {k : α → Run β} : (Except.ok a >>= k) = k a := rfl
private theorem need_some {e x} : need (α := α) e (some x) = .ok x := rfl

set_option maxHeartbeats 1000000 in
theorem production {input st i state generated} (s : Source g c h q xs)
    (setup : Setup h.items input st i base state generated)
    (clean : Clean base) (empty : base.functions = []) (stepOK : Compile base xs) :
    ∃ last, Finished base xs (globals h.items) last ∧
      Machine.resolveInline h.items input = remaining input i.items last state generated := by
  obtain ⟨l,done⟩ := finish s clean empty stepOK
  refine ⟨l,done,?_⟩
  have checks := setup.checks
  unfold globals at checks
  unfold Machine.resolveInline
  erw [setup.record,setup.impl]
  simp only [setup.env,ok_bind,setup.packed,setup.bounds,need_some]
  erw [checks]
  simp only [ite_true]
  change (do
    let p ← rounds base (globals h.items)
    let ordered ← reorder p.1 (globals h.items)
    remaining input i.items {p.1 with functions := ordered} state generated) = remaining input i.items l state generated
  rw [done.loop,ok_bind]
  simp only [done.ordered,ok_bind]

end B1.V1.Pass
