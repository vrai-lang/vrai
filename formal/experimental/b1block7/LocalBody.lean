import LocalOrder
import SharedRead

namespace B1.V1.Receiver.Locals
open Surface F0029 Strict

def chain (defs : Defs) (u : Machine.Term) :=
  defs.foldr (fun (x,a) b => Machine.Term.bind x a b) u

def blockExpr (ss : List Stmt) (tail : Expr) (p sp : Span) :=
  Expr.mk (.block (.mk ss tail p)) sp

-- d is the common child reader depth. fuel bounds each child in the
-- list, after the two ticks paid once by eval and evalBlock.
structure Body (mode : Mode) (ctx : SourceSem.Ctx) (l : Machine.Layout) (bs : Lex.Names)
    (ss : List Stmt) (tail : Expr) (k : Lex.Kind) (d fuel : Nat)
    (want : Option Machine.Shape) (t : Machine.Term) : Prop where
  code : ∃ after ns defs u, Steps mode.recv d l (Flat.names bs) ss (after,ns,defs) ∧
    Machine.visit d after mode.recv ns want tail = some u ∧ t = chain defs u
  proof : ∀ {Γ}, ContextOK mode bs Γ → ∀ Φ, ∃ shape, shapeOf k = some shape ∧
    Nonempty (Machine.ValueIn Φ Γ t shape)
  known : ∀ {s ρ}, Runtime mode bs ctx l s ρ → ∀ n, fuel ≤ n → ∀ p sp,
    HasType k (SourceSem.tyOf ctx (n+1) s.tys (blockExpr ss tail p sp))
  run : ∀ {s ρ}, Runtime mode bs ctx l s ρ → ∀ xs n, fuel ≤ n → ∀ depth δ,
    Related k (SourceSem.blockWith ctx (SourceSem.eval n ctx)
      (fun env e => SourceSem.tyOf ctx n env.tys e) s ss tail)
      (t.evalIn depth δ (stage ρ xs))

variable {mode : Mode} {ctx : SourceSem.Ctx} {l : Machine.Layout} {bs : Lex.Names}
  {ss : List Stmt} {a b : Expr} {x : Ident} {i j r : Span}
  {d fuel : Nat} {w : Option Machine.Shape} {z k : Lex.Kind} {t u : Machine.Term} {q : Size}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}

theorem Body.tail (h : Runtime mode bs ctx l s ρ)
    (last : Emitted mode ctx l bs b k q d w t) (bound : 2*q.expanded ≤ fuel) :
    Body mode ctx l bs [] b k d fuel w t := by
  refine ⟨⟨_,_,_,_,.nil,last.read,rfl⟩,(last.uniform h).proof,?_,?_⟩
  · intro s ρ rel n room p sp
    exact (last.uniform rel).known n (by omega)
  · intro s ρ rel xs n room depth δ
    exact (last.uniform rel).run xs n (by omega) depth δ

-- Compile the suffix using only a typed inhabitant. For evaluation, use
-- the actual successful value or propagate a fault without running it.
theorem Body.cons (h : Runtime mode bs ctx l s ρ)
    (step : Lex.extend bs ⟨x.text,x.span,z⟩ = some (⟨x.text,x.span,z⟩ :: bs))
    (first : Emitted mode ctx l bs a z q d none t) (bound : 2*q.expanded ≤ fuel)
    (rest : Body mode ctx (push l x.text (Machine.hint l a)) (⟨x.text,x.span,z⟩ :: bs)
        ss b k d fuel w u) :
    Body mode ctx l bs (localLet x i j r a :: ss) b k d fuel w (.bind x.text t u) := by
  obtain ⟨after,ns,defs,last,prog,read,eq⟩ := rest.code
  obtain ⟨ok,ne⟩ := h.locals.variable (step_eq step).2
  refine ⟨⟨after,ns,(x.text,t) :: defs,last,.cons ok ne first.read prog,read,by rw [eq]; rfl⟩,
    ?_,?_,?_⟩
  · intro Γ scope Φ
    obtain ⟨_,kind,⟨ev⟩⟩ := (first.uniform h).proof scope Φ
    obtain ⟨_,out,⟨ev'⟩⟩ := rest.proof (scope.under step kind) Φ
    exact ⟨_,out,⟨.bind _ ev ev'⟩⟩
  · intro s ρ rel n room p sp
    have v := first.uniform rel
    obtain ⟨_,_,ext⟩ := rel.seed step (v.known n (by omega)) v.hint
    exact rest.known ext n room p sp
  · intro s ρ rel xs n room depth δ
    have v := first.uniform rel
    have run := v.run xs n (by omega) depth δ
    rw [localLet,SourceSem.blockWith,Machine.Term.evalIn]
    simp only [SourceSem.patternName,Option.any_none]
    generalize SourceSem.eval n ctx s a = src, t.evalIn depth δ (stage ρ xs) = tgt at run ⊢
    cases run with
    | fault => exact .fault
    | ok same =>
      have ext := rel.enter step same (v.known n (by omega)) v.hint xs
      exact rest.run ext [] n room depth δ

theorem Body.emit {p sp} (h : Runtime mode bs ctx l s ρ)
    (body : Body mode ctx l bs ss b k d fuel w t)
    (room : fuel + 2 ≤ 2*q.expanded) (safe : w ≠ some .nat)
    (ordinary : Machine.shared l (Flat.names bs) (blockExpr ss b p sp) ≠ true) :
    Machine.visit (d+1) l mode.recv (Flat.names bs) w (blockExpr ss b p sp) = some t ∧
      Result mode bs ctx l s ρ (blockExpr ss b p sp) k q t := by
  obtain ⟨last,ns,defs,u,steps,visit,eq⟩ := body.code
  refine ⟨?_,?_,fun _ _ => rfl,.inl rfl,body.proof,?_⟩
  · rw [blockExpr,Machine.visit]
    unfold blockExpr at ordinary
    simp only [beq_eq_false_iff_ne.mpr safe,Bool.false_eq_true,ite_false,ordinary,
      steps.actual,bind,Option.bind_some,visit,eq] <;> rfl
  · intro n hn
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    exact body.known h m (by omega) p sp
  · intro xs n hn depth δ
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    exact body.run h xs m (by omega) depth δ

end B1.V1.Receiver.Locals
