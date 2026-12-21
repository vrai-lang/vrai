import ActionRecord

namespace B1.V1.Actions
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {table : Table} {pre : List Pass.Entry} {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}
  {n m d fuel : Nat} {v : Lex.Value} {q : Size} {e : Expr}

theorem Agrees.join {r t x y} (p : Agrees cs ctx r x) (q : Agrees cs ctx t y) :
    Agrees cs ctx (r.join t) (Machine.together x y) := by
  obtain ⟨as,ha,rfl,xa⟩ := p
  obtain ⟨bs,hb,rfl,yb⟩ := q
  refine ⟨as ++ bs,fun z mem => (List.mem_append.mp mem).elim (ha z) (hb z),?_⟩
  simp [SourceSem.Run.join,Machine.together,xa,yb]

theorem Agrees.finish {r x} (p : Agrees cs ctx r x) :
    Agrees cs ctx (r.join (.done [] false)) x := by
  obtain ⟨as,ha,rfl,xa⟩ := p
  exact ⟨as,ha,by simp [SourceSem.Run.join],xa⟩

variable {mode : Mode} {bs : Lex.Names} {read : Expr → Option Machine.Step}

def alternatives (read : Expr → Option Machine.Step) (es : List Expr) := do
  Machine.pack Machine.Step.either (← es.mapM read)

-- The singleton in pack has no wrapper. Longer lists build a right spine.
theorem choices {es : List Expr} (ne : es ≠ [])
    (arms : ∀ e ∈ es, Emits mode cs ctx l bs fuel (read e)
      (fun j s => SourceSem.run j ctx s e)) :
    Emits mode cs ctx l bs fuel (alternatives read es)
      (fun j s => SourceSem.Run.concat (es.map (SourceSem.run j ctx s))) := by
  induction es with
  | nil => contradiction
  | cons a rest ih =>
    obtain ⟨x,head,hx,rx⟩ := arms a (by simp)
    cases rest with
    | nil =>
      refine ⟨x,by simp [alternatives,head,Machine.pack],hx,?_⟩
      intro _ _ r j enough depth
      exact (rx r j enough depth).finish
    | cons b rest =>
      obtain ⟨y,tail,hy,ry⟩ := ih (by simp) (fun e h => arms e (List.mem_cons_of_mem _ h))
      unfold alternatives at tail
      simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at tail
      obtain ⟨_,⟨z,rb,zs,rs,rfl⟩,p⟩ := tail
      refine ⟨.either x y,?_,fun g => ?_,?_⟩
      · simp [alternatives,head,rb,rs,Machine.pack.eq_3,p]
      · obtain ⟨u⟩ := hx g
        obtain ⟨v⟩ := hy g
        exact ⟨.either u v⟩
      · intro _ _ r j enough depth
        exact (rx r j enough depth).join (ry r j enough depth)

end B1.V1.Actions
