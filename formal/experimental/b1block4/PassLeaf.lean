import PassLookup
import LeafCall

namespace B1.V1.Pass
open Surface F0029 Strict

def Entry.decl (a : Entry) (l : Machine.Layout) : Leaf.Declaration :=
  ⟨a.fn,a.env,l,a.table,a.size,a.kind,(shapeOf a.kind).getD .bool⟩

theorem scalarColumn {t k} {l : Machine.Layout} (ty : Lex.scalar t = some k)
    (ranges : l.ranges = []) :
    shapeOf k = some ((shapeOf k).getD .bool) ∧ Machine.column l t = shapeOf k := by
  unfold Lex.scalar at ty
  split at ty
  · next hi =>
    cases ty
    unfold B0.namedType at hi
    split at hi <;> try contradiction
    exact ⟨rfl,by simp only [Machine.column]; rw [Machine.scalar,Machine.bare,eq_of_beq hi,ranges]; rfl⟩
  · split at ty
    · next hb =>
      cases ty
      unfold B0.namedType at hb
      split at hb <;> try contradiction
      exact ⟨rfl,by simp only [Machine.column]; rw [Machine.scalar,Machine.bare,eq_of_beq hb,ranges]; rfl⟩
    · contradiction

theorem Recorded.valid {a : Entry} {l} (r : Recorded a) (leaf : Leaf.Covered a.fn.body)
    (clean : Clean l) : Leaf.Valid (a.decl l) := by
  obtain ⟨shape,col⟩ := scalarColumn r.ret clean.ranges
  exact ⟨leaf,⟨_,r.lexical⟩,r.size,r.ret,shape,col.trans shape,clean.tags,clean.constants,clean.ranges⟩

-- A signature witness suffices to read the declaration before any use.
theorem parameterWitness {ps bs} (ok : ps.mapM formal = some bs) :
    ∃ us vs, Parameters ps us vs := by
  induction ps generalizing bs with
  | nil => exact ⟨_,_,.nil⟩
  | cons p ps ih =>
    cases p with
    | mk x t sp =>
      simp only [List.mapM_cons,formal,bind,Option.bind_eq_some_iff,Option.pure_def,
        guard_ok,Option.some.injEq] at ok
      obtain ⟨_,⟨_,legal,k,ty,rfl⟩,_,rest,_⟩ := ok
      obtain ⟨us,vs,args⟩ := ih rest
      have value : ∃ u v, Same k u v := by
        unfold Lex.scalar at ty
        split at ty
        · cases ty; exact ⟨_,_,.int 0⟩
        · split at ty
          · cases ty; exact ⟨_,_,.flag false⟩
          · contradiction
      obtain ⟨_,_,same⟩ := value
      exact ⟨_,_,.cons legal ty same args⟩

variable {g : Graph} {c : Scope.Invocation} {h : Header} {q : Candidate}
  {xs pre rest : List Entry} {base : Machine.Layout}

theorem Source.buildLeaves (s : Source g c h q xs) (bound : Within q.cost)
    (split : xs = pre ++ rest) (leaves : ∀ a ∈ pre, Leaf.Covered a.fn.body)
    (ctx : SourceSem.Ctx) (clean : Clean base) (empty : base.functions = []) :
    ∃ l, first base (pre.map Entry.fn) = .ok (l,[]) ∧ Built base pre l := by
  have ord := s.ordered
  rw [split] at ord
  refine walk ?_ ord.left (List.nil_append _).symm (.empty clean empty)
  intro left a right l eq built r _
  have mem : a ∈ pre := by rw [eq]; simp
  obtain ⟨hd,hn⟩ := s.room bound (by rw [split]; exact List.mem_append_left _ mem)
  have valid := r.valid (leaves a mem) built.clean
  obtain ⟨_,_,args⟩ := parameterWitness r.params
  obtain ⟨_,_,_,hit,_⟩ := valid.compile args ctx (fun _ => none) hd
    (n := SourceSem.budget) (by change 2 * a.size.expanded ≤ _; omega) 0 (fun _ => none)
  exact ⟨_,Leaf.resolved hit,rfl⟩

end B1.V1.Pass
