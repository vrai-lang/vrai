import PassProduction

namespace B1.V1.Pass
open Surface F0029

variable {g : Graph} {c : Scope.Invocation} {h : Header} {q : Candidate}
  {xs pre : List Entry} {a : Entry} {ctx : SourceSem.Ctx} {starts}

private theorem distinctRev {ys : List String} (nd : ys.Nodup) : ys.reverse.Nodup := by
  induction ys with
  | nil => exact .nil
  | cons y ys ih =>
    obtain ⟨no,more⟩ := List.nodup_cons.mp nd
    rw [List.reverse_cons]
    refine List.nodup_append.mpr ⟨ih more,by simp,?_⟩
    intro k mem b last eq
    cases List.mem_singleton.mp last
    subst k
    exact no (List.mem_reverse.mp mem)

theorem prices (nd : (xs.map Entry.key).Nodup) (mem : a ∈ xs) :
    (table xs).lookup a.key = some a.size := by
  have rev : (xs.reverse.map Entry.key).Nodup := by
    rw [List.map_reverse]; exact distinctRev nd
  have hit := List.mem_reverse.mpr mem
  unfold table
  generalize xs.reverse = ys at rev hit ⊢
  clear nd mem
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨no,more⟩ := List.nodup_cons.mp rev
    rcases List.mem_cons.mp hit with rfl | later
    · simp [Entry.charge]
    · have ne : a.key ≠ y.key := fun eq => no (List.mem_map.mpr ⟨_,later,eq⟩)
      rw [List.map_cons,List.lookup_cons]
      simp only [Entry.charge,beq_eq_false_iff_ne.mpr ne]
      exact ih more later

theorem signature (nd : (xs.map Entry.key).Nodup) (mem : a ∈ xs) :
    (signatures xs).find? (·.1.name == a.key) = some a.signature := by
  have rev : ((signatures xs).map (fun x => x.1.name)).Nodup := by
    rw [signatures,List.map_map,List.map_reverse]
    exact distinctRev nd
  exact found (fun x : Lex.Binder × List Lex.Kind => x.1.name) rev
    (List.mem_map.mpr ⟨_,List.mem_reverse.mpr mem,rfl⟩)

theorem Source.functions (s : Source g c h q xs) (ready : SourceSem.load g c.model = .ready ctx starts) :
    ctx.frame.functions = xs.map Entry.fn ∧ ctx.frame.ctors = [] := by
  rw [s.original,← free_order h]
  exact loaded s.formed ready

private theorem select {fs : List FnItem} (nd : (fs.map (·.name.text)).Nodup)
    (r : Recorded a) (mem : a.fn ∈ fs) :
    fs.find? (fun f => f.name.text = a.key ∧ f.kind == .fn ∧ f.selfParam.isNone) = some a.fn := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    obtain ⟨no,more⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with hit | later
    · subst f
      have kind : (a.fn.kind == FnKind.fn) = true := by rw [r.fn]; rfl
      simp only [List.find?_cons,Entry.key,eq_self,kind,r.self,and_self,decide_true]
    · have ne : f.name.text ≠ a.key := fun eq => no (List.mem_map.mpr ⟨_,later,eq.symm⟩)
      simp only [List.find?_cons,ne,false_and,decide_false,ih more later]

theorem Source.lookup (s : Source g c h q xs) (ready : SourceSem.load g c.model = .ready ctx starts)
    (mem : a ∈ xs) : SourceSem.function? ctx a.key = some a.fn := by
  rw [SourceSem.function?,(s.functions ready).1]
  exact select (by rw [List.map_map]; exact s.unique) (s.ordered.mem mem)
    (List.mem_map.mpr ⟨_,mem,rfl⟩)

-- All four views refer to the same original syntax, even after the
-- production mapM reorders the final function table.
theorem aligned {base last} (s : Source g c h q xs)
    (ready : SourceSem.load g c.model = .ready ctx starts)
    (done : Finished base xs (globals h.items) last) (mem : a ∈ xs) :
    SourceSem.function? ctx a.key = some a.fn ∧
    (signatures xs).find? (·.1.name == a.key) = some a.signature ∧
    (table xs).lookup a.key = some a.size ∧
    ∃ left right prior, xs = left ++ a :: right ∧ Built base left prior ∧
      last.functions.find? (·.key == a.key) = Machine.resolveValue prior false a.fn :=
  ⟨s.lookup ready mem,signature s.unique mem,prices s.unique mem,done.built.lookup s.unique mem⟩

end B1.V1.Pass
