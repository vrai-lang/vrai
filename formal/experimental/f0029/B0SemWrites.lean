import B0SemExpr

namespace F0029.B0
open Surface Rules
open SourceSem (Ctx Env Res Val mapM')
set_option Elab.async false

variable {fs : List Ident} {assign : Fields} {ctx : Ctx} {env : Env} {k : Nat}

def semWrite (k : Nat) (ctx : Ctx) (env : Env) (a : Ident × Option Expr) :
    Res (String × Val) := do
  let (x,e) := a
  match e with
  | some e => pure (x.text, ← SourceSem.eval k ctx env e)
  | none => pure (x.text, ← SourceSem.resolveName ctx env x.text)

/-- Execute in written order. Each lookup selects the same right-hand
    side as the independent tabulation, evaluated in the original environment. -/
theorem sem_writes (ok : ∀ a ∈ assign, ∃ e v, a.2 = some e ∧
    SourceSem.eval k ctx env e = .ok v) :
    ∃ vs, mapM' (semWrite k ctx env) assign = .ok vs ∧
      ∀ name key e v, assign.find? (fun a => a.1.text == name) = some (key,some e) →
        SourceSem.eval k ctx env e = .ok v → SourceSem.Ident.lookup name vs = some v := by
  induction assign with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a as ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨x,rhs⟩ := a
    obtain ⟨e,v,rfl,he⟩ := first
    obtain ⟨vs,run,lookup⟩ := ih rest
    refine ⟨(x.text,v) :: vs,?_,?_⟩
    · have one : semWrite k ctx env (x,some e) = .ok (x.text,v) := by
        simp only [semWrite,he,res_ok]; rfl
      rw [mapM',one,res_ok,run,res_ok]; rfl
    · intro name key raw w hit value
      rw [List.find?_cons] at hit
      rw [SourceSem.Ident.lookup]
      by_cases eq : x.text = name
      · simp only [eq,beq_self_eq_true,Option.some.injEq,Prod.mk.injEq] at hit
        obtain ⟨_,rfl⟩ := hit
        rw [ite_eq_left eq.symm,Res.ok.inj (he.symm.trans value)]
      · simp only [beq_eq_false_iff_ne.mpr eq] at hit
        rw [ite_eq_right (Ne.symm eq)]
        exact lookup name key raw w hit value

theorem Writes.evaluated {read xs} (h : Writes (α := α) fs assign read xs)
    (σ : State fs.length)
    (value : ∀ i e, (read e).Yields (xs i) → SourceSem.eval k ctx env e = .ok (.bool (σ i))) :
    ∃ vs, mapM' (semWrite k ctx env) assign = .ok vs ∧
      ∀ i, SourceSem.Ident.lookup (fs.get i).text vs = some (.bool (σ i)) := by
  have ok : ∀ a ∈ assign, ∃ e v, a.2 = some e ∧ SourceSem.eval k ctx env e = .ok v := by
    intro a mem
    obtain ⟨i,e,rhs,found⟩ := h.all a mem
    exact ⟨e,_,rhs,value i e found⟩
  obtain ⟨vs,run,lookup⟩ := sem_writes ok
  refine ⟨vs,run,?_⟩
  intro i
  obtain ⟨key,e,hit,r⟩ := h.field i
  exact lookup _ key e _ hit (value i e r)

theorem narrow_bool {t} (ty : namedType "Bool" t = true) (ctx : Ctx) (b : Bool) :
    SourceSem.narrow ctx t (.bool b) = .ok (.bool b) := by
  unfold namedType at ty
  split at ty <;> try contradiction
  rw [SourceSem.narrow,SourceSem.ofType,SourceSem.ofTypeAt,eq_of_beq ty]
  rfl

theorem assemble_bools {ds : List FieldDecl} {vs : List (String × Val)} {sp}
    (types : ∀ f ∈ ds, namedType "Bool" f.ty = true)
    (σ : State (ds.map FieldDecl.name).length)
    (hits : ∀ i, SourceSem.Ident.lookup ((ds.map FieldDecl.name).get i).text vs =
      some (.bool (σ i))) :
    SourceSem.assemble ctx ds vs none sp = .ok ((List.ofFn σ).map Val.bool) := by
  induction ds with
  | nil => rfl
  | cons f ds ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp types
    change State ((ds.map FieldDecl.name).length+1) at σ
    have hit : SourceSem.Ident.lookup f.name.text vs = some (.bool (σ 0)) := hits ⟨0,by simp⟩
    have run := ih tail (fun i => σ i.succ) (fun i => hits i.succ)
    unfold SourceSem.assemble at run ⊢
    rw [mapM',hit]
    simp only [narrow_bool head,res_ok,run]
    erw [List.ofFn_succ,List.map_cons]
    rfl

variable {s : Source} {f : FnItem} {recv : Bool} {e : Expr}

set_option maxHeartbeats 1200000 in
theorem source_action {read xs} (body : BodyInfo f .action recv s.record.name.text e)
    (assigns : (assignments (α := α) s.fs s.record.name.text read e).Yields xs)
    (state : ctx.frame.state = s.record)
    (types : ∀ f ∈ s.record.fields, namedType "Bool" f.ty = true)
    (σ : State s.fs.length) (self : Option Val)
    (value : ∀ i e, (read e).Yields (xs i) →
      SourceSem.eval 509 ctx ⟨[],self,[]⟩ e = .ok (.bool (σ i))) :
    SourceSem.runBody ctx self f = .done [recordValue s.fs s.record.name.text σ] false := by
  obtain ⟨id,p,fields,sp,rfl,owner,w⟩ := writes assigns
  obtain ⟨_,tail⟩ := body.tail
  obtain ⟨vs,run,hits⟩ := w.evaluated σ value
  have assembled := assemble_bools (ctx := ctx) (sp := sp) types σ hits
  have valid := w.valid_record (p := p) owner
  have record : SourceSem.eval 510 ctx ⟨[],self,[]⟩
      (.mk (.struct ⟨[id],p⟩ [] fields none) sp) =
      .ok (recordValue s.fs s.record.name.text σ) := by
    rw [SourceSem.eval]
    simp only [SourceSem.support,state,valid,Option.bind_none]
    unfold semWrite at run
    erw [run,res_ok]
    have skip : (pure none : Res (Option Val)) = .ok none := rfl
    rw [skip,res_ok,assembled,res_ok]
    simp only [recordValue,Source.fs,List.map_map,Function.comp_def]
    rfl
  rw [SourceSem.runBody,tail,SourceSem.budget,SourceSem.run]
  simp only [SourceSem.blockParts,SourceSem.runBlockWith]
  rw [SourceSem.run,record]
  rfl

run_cmd Induction.audit ``source_action
#print axioms source_action

end F0029.B0
