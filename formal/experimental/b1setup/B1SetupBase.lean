import B1SetupOriginal

namespace B1.V1.SetupProof
open Surface F0029 Receiver

variable {g : Graph} {c : Scope.Invocation} {h : Header} {q : Candidate}
  {ctx : SourceSem.Ctx} {starts : List SourceSem.Val} {u : Frame.Input} {i : ImplItem}

def seed (st : StructItem) : Machine.Layout :=
  {atom := "",variants := [],owner := st.name.text,outer := none,tags := [],
   fields := st.fields.map (·.name.text)}

def base (st : StructItem) : Machine.Layout :=
  {seed st with columns := (columns st).map fun a => (a.key,a.slot)}

private theorem reserved {x} (valid : ownerAllowed x = true) (ne : x.isEmpty = false) :
    Machine.distinct (["Int","Bool","Nat","Set","Seq","Map","Option","Self"] ++ [x]) = true := by
  have absent : x ∉ ["Self","Bool","Int","Nat","Map","Set","Seq","Option"] := by
    simpa [ownerAllowed] using valid
  refine Bool.and_eq_true_iff.mpr ⟨by simp [ne],decide_eq_true ?_⟩
  refine List.nodup_append.mpr ⟨by decide,by simp,?_⟩
  intro a m b n eq
  subst b
  have same := List.mem_singleton.mp n
  subst a
  apply absent
  simp at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem inventory (items : List Item) (ok : items.all Pass.allowedItem = true) :
    items.filterMap (fun | .type ⟨k,[],.atoms,_⟩ => some k.text | _ => none) = [] ∧
    items.filterMap (fun | .type t => some t.name.text | _ => none) = [] ∧
    items.filterMap (fun | .const a => some a.name.text | _ => none) = [] ∧
    items.filterMap (fun | .struct r => some r.name.text | _ => none) =
      (records items).map (·.name.text) := by
  induction items with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨head,tail⟩ := ok
    obtain ⟨p,r,s,t⟩ := ih tail
    cases a <;> try contradiction
    all_goals first | exact ⟨p,r,s,t⟩ | exact ⟨p,r,s,congrArg (_ :: ·) t⟩

private theorem loop {l : Machine.Layout} {xs : List Item}
    {f : Item → Machine.Layout → Except Machine.Stop (ForInStep Machine.Layout)}
    (ok : ∀ a ∈ xs, f a l = .ok (.yield l)) : forIn xs l f = .ok l := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.forIn_cons,ok a List.mem_cons_self]
    exact ih (fun x h => ok x (List.mem_cons_of_mem a h))

private theorem stored (st : StructItem) (fs : List FieldDecl)
    (all : ∀ a ∈ fs.map make, Direct a.decl.ty a.kind) :
    fs.mapM (fun f => do
      let t ← Machine.need (.column f.name.text) (Machine.storedColumn (seed st) f.ty)
      return (f.name.text,t)) = .ok ((fs.map make).map fun a => (a.key,a.slot)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have head := all (make f) (by simp)
    have ok : Machine.storedColumn (seed st) f.ty = some (make f).slot := by
      change Direct f.ty (make f).kind at head
      unfold Column.slot
      generalize (make f).kind = k at head ⊢
      generalize f.ty = t at head ⊢
      cases head <;> rfl
    rw [List.mapM_cons,ih (fun a m => all a (List.mem_cons_of_mem _ m))]
    simp only [ok]
    rfl

private theorem sameState (decl : Original h i) {st} (mem : Item.struct st ∈ h.items) :
    st = h.state := by
  have hit : st ∈ records h.items := List.mem_filterMap.mpr ⟨_,mem,rfl⟩
  rw [decl.one] at hit
  exact List.mem_singleton.mp hit

set_option maxHeartbeats 1400000 in
theorem environment (s : Formed g c h q) (room : Within q.cost)
    (decl : Original h i) (a : Aligned h u) :
    Machine.environment u h.items h.state = .ok (base h.state) := by
  obtain ⟨atoms,types,cs,rs⟩ := inventory _ decl.allowed
  rw [decl.one,List.map_cons,List.map_nil] at rs
  have n := namesOf s
  have check := decl.checked
  simp only [Bool.and_eq_true,and_assoc] at check
  have ne := check.2.2.1
  have unique := reserved (x := h.state.name.text) s.owner n.owner
  unfold Machine.environment
  erw [atoms,types,cs,rs,a.domains,a.given]
  simp only [Option.map_none,Option.toList_none,List.append_nil,unique,n.fields,ne,
    Bool.true_and,List.map_nil,List.all_nil,beq_self_eq_true]
  generalize eq : (fun (item : Item) (l : Machine.Layout) => _) = step
  have skip : forIn h.items (seed h.state) step = .ok (seed h.state) := by
    apply loop
    intro x m
    have ok := List.all_eq_true.mp decl.allowed x m
    rw [← eq]
    cases x <;> try first | contradiction | rfl
    next r =>
      rw [sameState decl m]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rfl
  erw [skip]
  have read := stored h.state h.state.fields (measuredFields s room).1
  change (do
    let cols ← h.state.fields.mapM fun f => do
      let t ← Machine.need (.column f.name.text) (Machine.storedColumn (seed h.state) f.ty)
      return (f.name.text,t)
    pure {seed h.state with columns := cols}) = (Except.ok (ε := Machine.Stop) (base h.state))
  rw [read]
  rfl

-- The frame alignment concerns the original source declaration only.
structure Prepared (h : Header) (ctx : SourceSem.Ctx) (u : Frame.Input) : Prop where
  source : ctx.frame.state = h.state
  helpers : ctx.frame.functions = globals h.items ∧ ctx.frame.ctors = []
  direct : ∀ a ∈ columns h.state, Direct a.decl.ty a.kind
  env : Machine.environment u h.items h.state = .ok (base h.state)
  schema : Schema (columns h.state) ctx (base h.state)
  clean : Pass.Clean (base h.state)
  empty : (base h.state).functions = []
  packed : Machine.pack Machine.Shape.pair ((base h.state).columns.map Prod.snd) =
    some (Receiver.packed (columns h.state))

theorem prepare (s : Formed g c h q) (room : Within q.cost)
    (ready : SourceSem.load g c.model = .ready ctx starts)
    (aligned : ctx.frame.state = h.state) (a : Aligned h u) : Prepared h ctx u := by
  obtain ⟨i,decl⟩ := originalOf s
  have helpers := Pass.loaded s ready
  rw [free_order] at helpers
  have ds := (measuredFields s room).1
  have schema : Schema (columns h.state) ctx (base h.state) := by
    have ne := decl.checked
    simp only [Bool.and_eq_true,and_assoc] at ne
    have nonempty := ne.2.2.1
    have unique := of_decide_eq_true (Bool.and_eq_true_iff.mp (namesOf s).fields).2
    refine ⟨?_,?_,?_,?_,?_,rfl,rfl,fun a m => ⟨(ds a m).lex,(ds a m).typed ctx⟩⟩
    · simpa [columns] using nonempty
    · rw [columns,List.map_map]
      exact unique
    · rw [aligned]; rfl
    · rw [aligned,decls]
    · rw [columns,List.map_map]; rfl
  exact ⟨aligned,helpers,ds,environment s room decl a,schema,⟨rfl,rfl,rfl⟩,rfl,schema.pack⟩

#print axioms prepare
end B1.V1.SetupProof
