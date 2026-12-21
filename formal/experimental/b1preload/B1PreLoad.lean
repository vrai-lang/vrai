import B1PreRow

namespace B1.V1.PreLoad
open Surface F0029 Receiver SetupProof Assembly

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {f : FnItem} {env : Lex.Env}

-- The loader checks endpoints, not membership of the initial values.
private theorem endpoints {k ty} (ok : Direct ty k) (rest : List TypeExpr) :
    SourceSem.checkBounds (SourceSem.rangesIn 16 ty ++ rest) =
      SourceSem.checkBounds rest := by
  cases ok with
  | int | flag => rfl
  | range a b x y sp range =>
    have valid : ∀ i : Int, a ≤ i → i ≤ b → SourceSem.inRange i = true := by
      intro i lo hi
      simp only [SourceSem.inRange,SourceSem.minI64,SourceSem.maxI64,Bool.and_eq_true]
      constructor <;> apply decide_eq_true <;> omega
    simp only [SourceSem.rangesIn,List.cons_append,List.nil_append,SourceSem.checkBounds,
      SourceSem.boundOf,SourceSem.literalInt,valid a (by omega) (by omega),
      valid b (by omega) (by omega),ite_true]
    rfl

private theorem bounds {cs : Columns} (ok : ∀ a ∈ cs, Direct a.decl.ty a.kind) :
    SourceSem.checkBounds ((cs.map Column.decl).flatMap
      (fun d => SourceSem.rangesIn 16 d.ty)) = none := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    rw [List.map_cons,List.flatMap_cons,endpoints (ok _ List.mem_cons_self)]
    exact ih (fun c m => ok c (List.mem_cons_of_mem _ m))

-- A separate reading-to-load cut. In particular beforeLoad does not
-- take successful readFrame or the right hand side of this theorem.
theorem load {u} (s : Formed g c h q) (room : Within q.cost)
    (sel : Selection g c h fr u) (read : SourceSem.readFrame g c.model = .ok fr)
    (aliases : fr.aliases = []) (ctors : fr.ctors = []) (assumptions : fr.assumptions = []) :
    ∃ σ : State (columns h.state), Receiver.Matches σ ∧
      SourceSem.load g c.model = .ready (ctx fr) [start (h := h) fr σ] := by
  have valid : SourceSem.checkBounds (SourceSem.boundTypes fr) = none := by
    have h := bounds (measuredFields s room).1
    rw [decls] at h
    simpa [SourceSem.boundTypes,aliases,ctors,sel.state] using h
  obtain ⟨constants,σ,same,run⟩ := beforeLoad s room sel
  refine ⟨σ,same,?_⟩
  simp only [SourceSem.load,read,constants,valid]
  have emptyOrder : SourceSem.constOrder fr.consts = [] := by rw [sel.constants]; rfl
  simp only [emptyOrder,assumptions,SourceSem.checkAssumptions,SourceSem.checkConstBounds,
    Option.orElse,run]
  rfl

#print axioms load
end B1.V1.PreLoad
