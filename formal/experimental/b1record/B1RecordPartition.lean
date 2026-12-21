import B1RecordSyntax

namespace B1.V1.Assembly
open Surface F0029 Receiver

structure Layout (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout) (env : Lex.Env) : Prop where
  schema : Schema cs ctx l
  names : (cs.map Column.key).all B0.identifier = true
  fields : env.fields = cs.map Column.binder
  owner : env.record = l.owner

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {n m : Nat} {t : Table} {init flat : Bool} {q : Size} {r : Literal}

-- Field spelling is a lexical check beyond order and uniqueness.
private theorem keys {fs : List FieldDecl} {bs}
    (hit : fs.mapM (fun f => do
      return Lex.Binder.mk f.name.text f.name.span (← Lex.column f.ty)) = some bs) :
    bs.map Lex.Binder.name = fs.map (·.name.text) := by
  induction fs generalizing bs with
  | nil => simp_all
  | cons f fs ih =>
    rw [List.mapM_cons] at hit
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,⟨_,_,rfl⟩,_,tail,rfl⟩ := hit
    exact congrArg (_ :: ·) (ih tail)

theorem legal {g c h a} (s : Formed g c h a) :
    ((SetupProof.columns h.state).map Column.key).all B0.identifier = true := by
  have run := s.lexical
  unfold Lex.resolveAll at run
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok] at run
  obtain ⟨_,fields,_,distinct,_,_,_,_,_⟩ := run
  simp only [Bool.and_eq_true,and_assoc] at distinct
  have spell := (Bool.and_eq_true_iff.mp distinct.1).1
  rw [keys fields] at spell
  rw [SetupProof.columns,List.map_map]
  exact spell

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

theorem Layout.lookup (a : Layout cs ctx l env) (i : Fin cs.length) :
    Lex.lookup env.fields (cs.get i).key = some (cs.get i).binder := by
  rw [a.fields]
  have unique : ((cs.map Column.binder).map Lex.Binder.name).Nodup := by
    rw [List.map_map]; exact a.schema.unique
  exact picks _ unique (List.mem_map_of_mem (cs.get_mem i))

theorem Layout.contains (a : Layout cs ctx l env) {w : Write}
    (h : Checked n env init t m flat q w) : key w ∈ cs.map Column.key := by
  obtain ⟨b,pick,_⟩ := h
  have name : b.name = key w := eq_of_beq (List.find?_some
    (p := fun z : Lex.Binder => z.name == key w) pick)
  rw [a.fields] at pick
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some pick)
  rw [← name]
  exact List.mem_map_of_mem mem

structure Partition (cs : Columns) (r : Literal) : Prop where
  distinct : Machine.distinct (r.fs.map key) = true
  subset : r.fs.map key ⊆ cs.map Column.key
  complete : r.spread = none → cs.map Column.key ⊆ r.fs.map key

theorem partition (a : Layout cs ctx l env) (ok : Syntax n env init t m flat q r) :
    Partition cs r := by
  have subset : r.fs.map key ⊆ cs.map Column.key := by
    intro x mem
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp mem
    exact a.contains (ok.children w m)
  have all := List.all_eq_true.mpr (fun x m => List.all_eq_true.mp a.names x (subset m))
  have nd := distinct_keys (xs := r.fs.map key) (Bool.and_eq_true_iff.mpr ⟨all,ok.unique⟩)
  refine ⟨Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,decide_eq_true nd⟩,subset,?_⟩
  · intro k m
    simp [(B0.legal (List.all_eq_true.mp all k m)).1]
  · intro absent k mem
    have size := ok.spread
    simp only [Spread,absent,a.fields,List.length_map] at size
    apply Classical.byContradiction
    intro missing
    have more : k :: r.fs.map key ⊆ cs.map Column.key := List.cons_subset.mpr ⟨mem,subset⟩
    have bad := (List.nodup_cons.mpr ⟨missing,nd⟩).length_le_of_subset more
    simp [size] at bad
    omega

theorem Partition.active (a : Partition cs r) {w} (m : w ∈ r.fs) :
    ∃ i : Fin cs.length, find r.fs (cs.get i).key = some w := by
  obtain ⟨c,mc,eq⟩ := List.mem_map.mp (a.subset (List.mem_map_of_mem m))
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mc
  refine ⟨i,?_⟩
  rw [eq]
  exact picks key (of_decide_eq_true (Bool.and_eq_true_iff.mp a.distinct).2) m

theorem Partition.omitted (a : Partition cs r) (ok : Syntax n env init t m flat q r)
    (i : Fin cs.length) (miss : find r.fs (cs.get i).key = none) :
    init = false ∧ env.receiver = true ∧ ∃ sp, r.spread = some (.mk .selfValue sp) := by
  have base := ok.spread
  unfold Spread at base
  split at base
  · next eq =>
      obtain ⟨w,mem,hit⟩ := List.mem_map.mp (a.complete eq (List.mem_map_of_mem (cs.get_mem i)))
      exact (List.find?_eq_none.mp miss w mem (beq_iff_eq.mpr hit)).elim
  · next e eq =>
      obtain ⟨i,r,sp,rfl⟩ := base
      exact ⟨i,r,sp,eq⟩

end B1.V1.Assembly
