import ActionRules

/- The record form over any scalar reader: a complete literal or a partial
   update of self. Written fields are evaluated in source order, and all of
   them in the old state. -/
namespace B1.V1.Actions.Rules
open Surface F0029 Receiver Strict Assembly

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {σ : State cs}
  {hs : List Machine.Helper} {d fuel depth N : Nat} {r : Literal} {δ : Machine.Calls}
  {read : Reads} {good : Machine.Layout → Lex.Env → Prop}
  {ts : Fin cs.length → Machine.Term}

def field (read : Reads) (env : Lex.Env) (w : Write) : Option Nat := do
  let f ← Lex.lookup env.fields (key w)
  match w.2 with
  | none =>
    let a ← Lex.lookup env.vars (key w)
    guard (a.kind == f.kind)
    return 0
  | some e =>
    let (v,q) ← read env e
    guard (v.kind == f.kind)
    return q.expanded

def covers (env : Lex.Env) (r : Literal) : Bool :=
  match r.spread with
  | none => r.fs.length == env.fields.length &&
      env.fields.all fun b => (r.fs.map key).contains b.name
  | some (.mk .selfValue _) => true
  | _ => false

def most (xs : List Nat) : Nat := xs.foldr max 0

theorem underMost {xs : List Nat} {x} (mem : x ∈ xs) : x ≤ most xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    change x ≤ max a (most xs)
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih later) (Nat.le_max_right ..)

def literal (read : Reads) (env : Lex.Env) (r : Literal) : Option Nat := do
  guard (r.id.text == env.record || r.id.text == "Self")
  guard (Machine.distinct (r.fs.map key))
  guard ((r.fs.map key).eraseDups.length == (r.fs.map key).length)
  guard (covers env r)
  return most (← r.fs.mapM (field read env)) + 1

private structure Written (read : Reads) (env : Lex.Env) (N : Nat) (r : Literal) : Prop where
  owner : (r.id.text == env.record || r.id.text == "Self") = true
  distinct : Machine.distinct (r.fs.map key) = true
  once : ((r.fs.map key).eraseDups.length == (r.fs.map key).length) = true
  covers : covers env r = true
  children : ∀ w ∈ r.fs, ∃ n, field read env w = some n ∧ n < N
  positive : 0 < N

theorem mapped {f : α → Option β} {xs ys} (h : List.mapM f xs = some ys) :
    ∀ x ∈ xs, ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨a,ok,rest,hit,rfl⟩ := h
    intro y m
    rcases List.mem_cons.mp m with rfl | mem
    · exact ⟨_,by simp,ok⟩
    obtain ⟨b,mb,hb⟩ := ih hit y mem
    exact ⟨b,List.mem_cons_of_mem _ mb,hb⟩

private theorem written (hit : literal read env r = some N) : Written read env N r := by
  simp only [literal,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,owner,_,nd,_,once,_,all,ns,fees,rfl⟩ := hit
  refine ⟨owner,nd,once,all,?_,by omega⟩
  intro w mem
  obtain ⟨n,mn,ok⟩ := mapped fees w mem
  exact ⟨n,ok,Nat.lt_succ_of_le (underMost mn)⟩

private theorem picks {xs : List α} (name : α → String) (nd : (xs.map name).Nodup)
    {x : α} (mem : x ∈ xs) : xs.find? (fun a => name a == name x) = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl | m
    · simp
    · have ne : name y ≠ name x := fun h => fresh (h.symm ▸ List.mem_map_of_mem m)
      simp [ne,ih tail m]

private theorem declared (schema : Schema cs ctx l) (fields : env.fields = cs.map Column.binder)
    (i : Fin cs.length) :
    Lex.lookup env.fields (cs.get i).key = some (cs.get i).binder := by
  rw [fields]
  have unique : ((cs.map Column.binder).map Lex.Binder.name).Nodup := by
    rw [List.map_map]; exact schema.unique
  exact picks _ unique (List.mem_map_of_mem (cs.get_mem i))

private theorem parts (fields : env.fields = cs.map Column.binder) (ok : Written read env N r) :
    Partition cs r := by
  refine ⟨ok.distinct,?_,?_⟩
  · intro x mem
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨n,hit,_⟩ := ok.children w m
    obtain ⟨b,pick,_⟩ := Option.bind_eq_some_iff.mp hit
    have name : b.name = key w := eq_of_beq (List.find?_some
      (p := fun z : Lex.Binder => z.name == key w) pick)
    rw [fields] at pick
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some pick)
    rw [← name]
    exact List.mem_map_of_mem mem
  · intro absent k mem
    have all := ok.covers
    simp only [covers,absent,Bool.and_eq_true,List.all_eq_true,fields] at all
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mem
    exact List.contains_iff_mem.mp (all.2 _ (List.mem_map_of_mem mc))

private def size (N : Nat) : Size := ⟨0,0,N,0⟩

private theorem restored (vs : List SourceSem.Val) : (SourceSem.Vals.ofList vs).toList = vs := by
  induction vs <;> simp_all [SourceSem.Vals.ofList,SourceSem.Vals.toList]

private theorem spreads (fields : env.fields = cs.map Column.binder) (ok : Written read env N r)
    (i : Fin cs.length) (miss : find r.fs (cs.get i).key = none) :
    r.spread.isSome = true := by
  cases e : r.spread with
  | some _ => rfl
  | none =>
    obtain ⟨w,mem,hit⟩ := List.mem_map.mp
      ((parts fields ok).complete e (List.mem_map_of_mem (cs.get_mem i)))
    exact (List.find?_eq_none.mp miss w mem (beq_iff_eq.mpr hit)).elim

private theorem column (S : Scalars cs ctx read good) (g : good l env)
    (h : Rel cs env.vars ctx l s ρ σ) (ok : Written read env N r) (i : Fin cs.length) :
    ∃ code, Field cs ctx l env (size N) r s ρ i code := by
  obtain ⟨fields,_,recv⟩ := S.fields g
  obtain ⟨_,col,shape⟩ := h.lookup i
  cases hit : find r.fs (cs.get i).key with
  | none =>
    have spread := spreads fields ok i hit
    refine ⟨Receiver.path i,?_,?_,?_⟩
    · rw [emitAt,hit,recv]; exact h.schema.project i
    · intro Γ scope
      exact Receiver.evidence (Φ := Machine.Signatures.empty) ⟨scope.locals,scope.self recv⟩ i
    · intro fuel _ depth δ
      have get := (Receiver.named h.schema.unique i σ).2.2
      rw [readAt,hit,Receiver.target h]
      simp only [prior,spread,ite_true,h.source,Receiver.record,copy,restored,get]
      exact .ok (h.same i)
  | some w =>
    have mem := List.mem_of_find?_eq_some hit
    have name : key w = (cs.get i).key :=
      eq_of_beq (List.find?_some (p := fun w : Write => key w == (cs.get i).key) hit)
    obtain ⟨n,fee,small⟩ := ok.children w mem
    rw [field,name,declared h.schema fields i] at fee
    simp only [bind,Option.bind_some] at fee
    rcases w with ⟨x,_|e⟩ <;>
      simp only [Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at fee
    · obtain ⟨b,pick,_,kind,_⟩ := fee
      have kind : b.kind = (cs.get i).kind := eq_of_beq kind
      rw [← name] at pick
      change Lex.lookup env.vars x.text = some b at pick
      refine ⟨Flat.raw (Raw.path x x.span x.span),?_,?_,?_⟩
      · rw [emitAt,hit,← show x.text = (cs.get i).key from name]
        simp only [Flat.visible pick]; rfl
      · intro Γ scope
        obtain ⟨_,eq,ev⟩ := (Flat.Inline.path pick h.locals x.span x.span).evidence scope.locals
          Machine.Signatures.empty
        rw [kind] at eq
        cases Option.some.inj (eq.symm.trans shape)
        exact ev
      · intro fuel _ depth δ
        obtain ⟨_,u,v,same,left,right⟩ := h.locals.values pick
        rw [readAt,hit]
        simp only [rhs,SourceSem.resolveName,left,Flat.raw,Raw.path,Machine.Term.evalIn,
          Machine.Site.eval,Raw.observeRaw,right]
        exact .ok (kind ▸ same)
    · obtain ⟨⟨v,q⟩,lex,_,kind,rfl⟩ := fee
      have kind : v.kind = (cs.get i).kind := eq_of_beq kind
      have small : q.expanded < N := small
      have safe : some (cs.get i).slot ≠ some Machine.Shape.nat := by
        have ty := (h.schema.typed _ (cs.get_mem i)).2
        unfold Column.slot
        generalize (cs.get i).kind = k at ty ⊢
        generalize SourceSem.ofType _ _ = u at ty
        cases ty <;> decide
      obtain ⟨t,em⟩ := S.compile g h.runtime lex _ safe
      refine ⟨t,?_,?_,?_⟩
      · rw [emitAt,hit,recv,col]; exact em.read
      · intro Γ scope
        obtain ⟨_,eq,ev,_⟩ := em.infer (show ContextOK (.method cs) env.vars Γ from
          ⟨scope.locals,scope.self recv⟩) Machine.Signatures.empty
        rw [kind] at eq
        cases Option.some.inj (eq.symm.trans shape)
        exact ⟨ev⟩
      · intro fuel enough depth δ
        rw [readAt,hit]
        exact kind ▸ (em.uniform h.runtime).run [] fuel
          (by simp only [size] at enough; omega) depth δ

private theorem packedType {cs : Columns} {ts : Fin cs.length → Machine.Term} {Γ} (ne : cs ≠ [])
    (p : ∀ i, Nonempty (Machine.Value Γ (ts i) (cs.get i).slot)) :
    Nonempty (Machine.Value Γ (bundle ts) (packed cs)) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    unfold bundle
    rw [List.ofFn_succ]
    cases cs with
    | nil => exact p 0
    | cons d ds =>
      obtain ⟨a⟩ := p 0
      obtain ⟨b⟩ := ih (ts := fun i => ts i.succ) (by simp) (fun i => p i.succ)
      rw [List.ofFn_succ]
      exact ⟨.join a (by unfold bundle at b; rw [List.ofFn_succ] at b; exact b)⟩

private theorem packedTerm {xs : List Machine.Term} (ne : xs ≠ []) :
    Machine.pack Machine.Term.join xs = some (tuple Machine.Term.join (.flag false) xs) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs => simp [Machine.pack,tuple,ih (by simp)]

private theorem gather {f : String → Option Machine.Term}
    (all : ∀ i, f (cs.get i).key = some (ts i)) :
    (cs.map Column.key).mapM f = some (List.ofFn ts) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.mapM_cons,List.ofFn_succ,show f c.key = _ from all 0,
      ih (ts := fun i => ts i.succ) (fun i => all i.succ)]
    rfl

private theorem assigned (S : Scalars cs ctx read good) (g : good l env)
    (ok : Written read env N r) (per : ∀ i, Field cs ctx l env (size N) r s ρ i (ts i)) :
    Machine.assignments l env.receiver (Flat.names env.vars) r.fs = some (.give (bundle ts)) := by
  have schema := S.schema g
  have part := parts (S.fields g).1 ok
  have valid : (Machine.distinct (r.fs.map key) && (r.fs.map key).all l.fields.contains) = true :=
    Bool.and_eq_true_iff.mpr ⟨part.distinct,List.all_eq_true.mpr fun k m => by
      simp [schema.fields,part.subset m]⟩
  have map : l.fields.mapM (emitAt l env r) = some (List.ofFn ts) := by
    rw [schema.fields]; exact gather fun i => (per i).read
  unfold Machine.assignments
  change (do guard (Machine.distinct (r.fs.map key) && (r.fs.map key).all l.fields.contains)
             let vs ← l.fields.mapM (emitAt l env r)
             return Machine.Step.give (← Machine.pack Machine.Term.join vs)) = _
  rw [valid,map]
  simp [guard,packedTerm (xs := List.ofFn ts) (by simp [schema.nonempty]),bundle]

private theorem emitted (S : Scalars cs ctx read good) (g : good l env)
    (ok : Written read env N r) (per : ∀ i, Field cs ctx l env (size N) r s ρ i (ts i)) :
    Machine.record l env.receiver (Flat.names env.vars) r.expr = some (.give (bundle ts)) := by
  obtain ⟨fields,named,recv⟩ := S.fields g
  have schema := S.schema g
  have assign := assigned S g ok per
  have owner : l.ownsRecord r.id = true := by
    rw [Machine.Layout.ownsRecord,← named]; exact ok.owner
  have all := ok.covers
  rw [recv] at assign ⊢
  rw [Literal.expr]
  unfold covers at all
  split at all <;> try contradiction
  · next e =>
    have complete : Machine.completeRecord l r.id r.fs.length = true := by
      have len := eq_of_beq (Bool.and_eq_true_iff.mp all).1
      simp [Machine.completeRecord,owner,schema.fields,len,fields]
    rw [e,Machine.record]
    simpa [schema.outer,complete,guard] using assign
  · next e =>
    rw [e,Machine.record]
    simpa [schema.outer,owner,guard] using assign

private theorem supported (S : Scalars cs ctx read good) (g : good l env)
    (ok : Written read env N r) :
    SourceSem.recordIssue ctx.frame.state ⟨[r.id],r.path⟩ r.fs r.spread = none := by
  obtain ⟨fields,named,_⟩ := S.fields g
  have schema := S.schema g
  have name := ok.owner
  rw [named,schema.owner,Bool.or_comm] at name
  have part := parts fields ok
  have decls : ctx.frame.state.fields.map (·.name.text) = cs.map Column.key := by
    rw [schema.source,List.map_map]; rfl
  have none {ks ds : List String} (h : ks ⊆ ds) : ks.any (· ∉ ds) = false :=
    List.any_eq_false.mpr fun k m => by simp [h m]
  have absent : r.spread.isNone = true →
      (cs.map Column.key).any (· ∉ r.fs.map key) = false :=
    fun h => none (part.complete (Option.isNone_iff_eq_none.mp h))
  unfold SourceSem.recordIssue
  have nd := eq_of_beq ok.once
  have sub := none part.subset
  unfold key at nd absent sub
  simp only [name,decls,nd,sub]
  by_cases h : r.spread.isNone = true
  · simp only [absent h]; simp
  · simp [h]

private theorem source (S : Scalars cs ctx read good) (g : good l env)
    (h : Rel cs env.vars ctx l s ρ σ) (ok : Written read env N r) (enough : 0 < fuel) :
    SourceSem.eval (fuel+1) ctx s r.expr =
      (SourceSem.mapM' (Assembly.written fuel ctx s) r.fs >>= assemble ctx s r) := by
  have sup : SourceSem.support ctx s fuel r.expr = none := by
    rw [Literal.expr,SourceSem.support]
    simp only [supported S g ok]; rfl
  rw [Literal.expr] at sup ⊢
  rw [SourceSem.eval]
  simp only [sup]
  have shape := ok.covers
  unfold covers at shape
  unfold assemble prior
  split at shape <;> try contradiction
  · next e => rw [e]; rfl
  · next e =>
    obtain ⟨k,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
    simp only [e,SourceSem.eval,SourceSem.support,h.source]; rfl

private theorem packedValue {cs : Columns} {ts : Fin cs.length → Machine.Term} {σ : State cs}
    (ne : cs ≠ []) (all : ∀ i, (ts i).evalIn depth δ ρ = .ok (σ i).2) :
    (bundle ts).evalIn depth δ ρ = .ok (value σ) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    unfold bundle value
    simp only [List.length_cons,List.ofFn_succ]
    cases cs with
    | nil => exact all 0
    | cons d ds =>
      have tail := ih (ts := fun i => ts i.succ) (σ := fun i => σ i.succ) (by simp)
        (fun i => all i.succ)
      unfold bundle value at tail
      simp only [List.length_cons,List.ofFn_succ] at tail ⊢
      rw [tuple,Machine.Term.evalIn,all,tail]
      rfl

private theorem packedFault {k} {terms : Fin k → Machine.Term} (i : Fin k)
    (bad : (terms i).evalIn depth δ ρ = .err) : (bundle terms).evalIn depth δ ρ = .err := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    unfold bundle
    rw [List.ofFn_succ]
    cases k with
    | zero => rw [show i = 0 from Fin.ext (by omega)] at bad; exact bad
    | succ k =>
      rw [List.ofFn_succ,tuple,Machine.Term.evalIn]
      cases i using Fin.cases with
      | zero => rw [bad]
      | succ i =>
        have tail := ih (terms := fun i => terms i.succ) i bad
        unfold bundle at tail
        rw [List.ofFn_succ] at tail
        rw [tail]
        cases (terms 0).evalIn depth δ ρ <;> rfl

private theorem execute (S : Scalars cs ctx read good) (g : good l env)
    (h : Rel cs env.vars ctx l s ρ σ) (ok : Written read env N r)
    (p : Plan cs ctx l env (size N) r s ρ ts) (enough : 2*N ≤ fuel) :
    Agrees cs ctx (.ofRes (SourceSem.eval fuel ctx s r.expr))
      ((Machine.Step.give (bundle ts)).run depth ρ) := by
  have pos := ok.positive
  obtain ⟨k,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
  have part := parts (S.fields g).1 ok
  rw [source S g h ok (by omega),Machine.Step.run]
  rcases sweep (p.total part enough) with ⟨bad,w,mem,fail⟩ | ⟨ws,fine,found⟩
  · obtain ⟨i,pick⟩ := part.active mem
    have run := (p.per i).runs k enough depth (fun _ => none)
    simp only [readAt,pick,fail] at run
    have err : (ts i).evalIn depth (fun _ => none) ρ = .err := by
      generalize (ts i).evalIn depth (fun _ => none) ρ = y at run ⊢
      cases run; rfl
    rw [bad,Machine.Term.eval,packedFault i err]
    exact ⟨[],by simp,rfl,rfl⟩
  · obtain ⟨τ,same,done,each⟩ := gathered (S.schema g) p enough found depth (fun _ => none)
    rw [fine,Machine.Term.eval,packedValue (S.schema g).nonempty each]
    change Agrees _ _ (.ofRes (assemble ctx s r ws)) _
    rw [done]
    exact ⟨[τ],by simpa using same,rfl,rfl⟩

/-- Any record literal that the check admits, from any scalar reader. A
fault of any written field is the fault of the whole update. -/
theorem update (S : Scalars cs ctx read good) (g : good l env)
    (h : Runtime (.method cs) env.vars ctx l s ρ) (hit : literal read env r = some N) :
    Walks cs ctx hs l env.vars (d+1) (2*N+1) r.expr := by
  have ok := written hit
  have schema := S.schema g
  have one {s ρ} (h : Runtime (.method cs) env.vars ctx l s ρ) :
      ∃ ts : Fin cs.length → Machine.Term,
        Machine.record l true (Flat.names env.vars) r.expr = some (.give (bundle ts)) ∧
        (∀ {Γ}, ContextOK (.method cs) env.vars Γ →
          Nonempty (Machine.Body Γ (.give (bundle ts)) (packed cs))) ∧
        ∀ j, 2*N ≤ j → ∀ depth, Agrees cs ctx (.ofRes (SourceSem.eval j ctx s r.expr))
          ((Machine.Step.give (bundle ts)).run depth ρ) := by
    obtain ⟨σ,rel⟩ := h
    have cols := column S g rel ok
    let ts := fun i => Classical.choose (cols i)
    have per : ∀ i, Field cs ctx l env (size N) r s ρ i (ts i) :=
      fun i => Classical.choose_spec (cols i)
    have hit := emitted S g ok per
    have typed {Γ} (vis : Visible cs env Γ) := packedType schema.nonempty fun i => (per i).typed vis
    refine ⟨ts,(S.fields g).2.2 ▸ hit,?_,?_⟩
    · intro Γ scope
      obtain ⟨v⟩ := typed (Γ := Γ) ⟨scope.locals,fun _ => Scope.self scope⟩
      exact ⟨.give v⟩
    · have plan : Plan cs ctx l env (size N) r s ρ ts := by
        refine ⟨per,?_,hit,fun vis => ?_⟩
        · exact assigned S g ok per
        · obtain ⟨v⟩ := typed vis
          exact ⟨_,Machine.Body.complete (.give v)⟩
      exact fun j enough depth => execute S g rel ok plan enough
  obtain ⟨ts,read,ev,_⟩ := one h
  refine ⟨.give (bundle ts),(fallback (ctx := ctx) (s := s) schema.outer read).1,ev,?_⟩
  intro s ρ r' j enough depth
  obtain ⟨us,other,_,run⟩ := one r'
  have eq := Machine.Step.give.inj (Option.some.inj (other.symm.trans read))
  obtain ⟨j,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  dsimp only
  rw [(fallback (hs := hs) (d := d) schema.outer read).2 j,← eq]
  exact run j (by omega) depth

#print axioms update
end B1.V1.Actions.Rules
