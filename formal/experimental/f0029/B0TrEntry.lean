import B0TrWrites

namespace F0029.B0
open Surface Surface.Check
set_option Elab.async false

open Pipeline.Surface Pipeline.Surface.Tr
open TypedTLA (TyEnv ValEnv Val evalM evalActionM)

variable {Γ : TyEnv} {n : Nat} {fs : List Ident} {cx : Cx} {d : Nat} {e : Surface.Expr}

variable {g : Graph} {m : String} {s : Source} {q : Reading} {st : Check.St}
  {f : Surface.FnItem} {r : Reference} {recv : Bool}

def methodCx (st : Check.St) (r : Reference) (f : Surface.FnItem) (recv : Bool) : Cx :=
  {st, unit := 0, key := r.qualified, fn := f.name.text, stack := [f.name.text],
   self := if recv then some "self" else none}

structure Entry (s : Source) (st : Check.St) (r : Reference) (f : Surface.FnItem) : Prop where
  link : Linked st r f
  effects : st.effects = []
  context : ∀ b, TranslationContext s.fs (methodCx st r f b)
  neededTypes : ∀ b, TypesAt (methodCx st r f b) (needed f)

def Entries (q : Reading) (st : Check.St) : Prop :=
  ∀ r ∈ references q, ∀ f ∈ q.source.methods.items, f.name.text = r.member.text →
    Entry q.source st r f

theorem Recorded.entries (a : Recorded g q st) (plain : Plain g m)
    (spec : SpecB0 g m q) (bound : Within language q) (obs : Observed q st) : Entries q st := by
  obtain ⟨rs,decls,h⟩ := spec.1
  have d := declared decls
  obtain ⟨_,origin,_⟩ := source_has_checked spec bound
  have length := layout_budget bound
  rw [origin.fields] at length
  have slot : st.types[0]? =
      some ⟨q.source.record.name.text,.struct (columnsOf q.source)⟩ := by
    rw [a.types,table_frame]; rfl
  have clear : st.opaqueTys = [] := by rw [a.opaqueTypes,table_frame]; rfl
  intro r mem f hf name
  have owner : r.owner.text = q.source.record.name.text := by
    rcases List.mem_cons.mp mem with rfl | rest
    · exact origin.header.initialOwner
    rcases List.mem_cons.mp rest with rfl | inv
    · exact origin.header.stepOwner
    exact origin.header.owners r inv
  obtain ⟨key,hit,_⟩ := d.installed plain h owner hf name
  refine ⟨⟨name,a.paths r mem,by rw [a.definitions]; exact hit⟩,a.effects,?_,?_⟩
  · intro b
    refine ⟨(d.layoutFor []).distinct,?_,⟨_,by rw [← bool_columns]; exact slot⟩,clear,?_⟩
    · intro p
      have no : (0,p.lo,p.hi) ∉ st.wantAt := Std.HashMap.not_mem_of_isEmpty a.wants
      simp [methodCx,Cx.wantAtRec,obs.1,no]
    · have lay := columns_lay q.source st slot (by rw [clear]; rfl) length
      simp only [Cx.lay,methodCx,lay]; rfl
  · intro b p hp
    have ty := obs.2 f hf p hp (methodCx st r f b) rfl key.symm
    rw [Cx.checkTy,show (methodCx st r f b).unit = 0 from rfl,ty]; rfl

private theorem bind_state (args : f.params = []) (effects : st.effects = []) :
    ((methodCx st r f false).checkedState f) = .ok (methodCx st r f true) := by
  simp only [Cx.checkedState,methodCx,effects,Cx.bindState,args]
  cases f.selfParam <;> rfl

set_option maxRecDepth 4096 in
theorem Entry.action {id : Ident} {p sp} {assign : Fields}
    (input : Entry s st r f)
    (body : BodyInfo f .action recv s.record.name.text
      (.mk (.struct ⟨[id],p⟩ [] assign none) sp))
    {v : Tm .empty Γ (boolTuple s.fs.length)}
    (run : tr 998 .empty Γ (methodCx st r f recv) (.mk (.struct ⟨[id],p⟩ [] assign none) sp) =
      .ok ⟨_,v⟩) :
    stepActOf st (boolTuple s.fs.length) (f,0,r.qualified) Γ recv = .ok (Ta.ret v) := by
  obtain ⟨outer,eq⟩ := body.tail
  have entry := bind_state (r := r) body.args input.effects
  simp only [methodCx,Bool.false_eq_true,↓reduceIte] at entry
  have block : trBlockA 1000 .empty Γ (methodCx st r f recv) _ (Alg.act .empty (boolTuple s.fs.length))
      (Out.top (boolTuple s.fs.length)) [] (.mk (.struct ⟨[id],p⟩ [] assign none) sp) =
        .ok (Ta.ret v) := by
    rw [show 1000 = 999+1 by rfl,trBlockA,show 999 = 998+1 by rfl,trA] <;> try solve | simp
    simp only [run,Out.top,Bind.bind,Except.bind,STm.at,at_same]
    rfl
  cases recv <;> simp only [stepActOf,stepIn,eq,Steps.act,Bool.false_eq_true,↓reduceIte,
    entry,Bind.bind,Except.bind] <;> exact block

set_option maxRecDepth 4096 in
theorem Entry.predicate (input : Entry s st r f)
    (body : BodyInfo f .fn true "Bool" e)
    {v : Tm .empty (Pipeline.Model.selfTy (boolTuple s.fs.length)) .bool}
    (run : tr 998 .empty (Pipeline.Model.selfTy (boolTuple s.fs.length))
      (methodCx st r f true) e = .ok ⟨_,v⟩) :
    statePred st (boolTuple s.fs.length) r.ref.expr = .ok v := by
  have len : f.selfParam.toList.length + f.params.length = 1 := by
    have self := body.self
    rw [body.args]
    cases eq : f.selfParam <;> rw [eq] at self <;> first | rfl | contradiction
  obtain ⟨outer,eq⟩ := body.tail
  have entry := bind_state (r := r) body.args input.effects
  simp only [methodCx,Bool.false_eq_true,↓reduceIte] at entry run
  unfold Pipeline.Model.selfTy at run
  simp only [statePred,statePredIn,input.link.refFn,Bind.bind,Except.bind,statePredFn,len,
    beq_self_eq_true,↓reduceIte,eq,entry]
  rw [show 1000 = 999+1 by rfl,trBlockAt,show 999 = 998+1 by rfl,trBlock]
  simp only [run,Bind.bind,Except.bind,STm.at]
  exact at_same v _

end F0029.B0
