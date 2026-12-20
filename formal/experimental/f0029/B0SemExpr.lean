import B0SemFrame

namespace F0029.B0
open Surface Rules
open SourceSem (Res Val Vals Env Ctx)
set_option Elab.async false

variable {fs : List Ident} {e : Expr} {ctx : Ctx}

def recordValue (fs : List Ident) (owner : String) (σ : State fs.length) : Val :=
  .record owner (fs.map Ident.text) (.ofList ((List.ofFn σ).map Val.bool))

def receiverEnv (v : Val) : Env := ⟨[],some v,[]⟩

theorem toList_ofList (xs : List Val) : (Vals.ofList xs).toList = xs := by
  induction xs <;> simp_all [Vals.ofList,Vals.toList]

theorem source_field (fs : List Ident) (nd : (fs.map Ident.text).Nodup)
    (σ : State fs.length) (i : Fin fs.length) :
    SourceSem.field (fs.get i).text (fs.map Ident.text) ((List.ofFn σ).map Val.bool) =
      some (.bool (σ i)) := by
  induction fs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [List.ofFn_succ,List.map_cons,List.map_cons,SourceSem.field]
      exact ite_eq_left rfl
    · have ne : (xs.get j).text ≠ x.text := by
        intro eq
        apply absent
        rw [← eq]
        exact List.mem_map_of_mem (xs.get_mem j)
      erw [List.ofFn_succ,List.map_cons,List.map_cons,SourceSem.field,ite_eq_right ne]
      exact ih tail (fun i => σ i.succ) j

theorem field_present {f i} (fields : ctx.frame.state.fields.map FieldDecl.name = fs)
    (pos : position fs f = some i) : (SourceSem.stateField? ctx f).isSome = true := by
  have mem : fs.get i ∈ ctx.frame.state.fields.map FieldDecl.name := by
    rw [fields]; exact fs.get_mem i
  obtain ⟨d,hit,eq⟩ := List.mem_map.mp mem
  exact List.find?_isSome.mpr ⟨d,hit,decide_eq_true
    ((congrArg Ident.text eq).trans (position_name pos))⟩

set_option maxHeartbeats 1200000 in
theorem Reads.source_eval {w x n} (h : Reads fs w e x)
    (fields : ctx.frame.state.fields.map FieldDecl.name = fs)
    (nd : (fs.map Ident.text).Nodup) (σ : State fs.length) (owner : String)
    (fuel : x.depth 2 ≤ n) :
    SourceSem.eval n ctx (receiverEnv (recordValue fs owner σ)) e =
      .ok (.bool (eval σ x)) := by
  induction h generalizing n with
  | lit =>
    cases n with
    | zero => simp [Term.depth] at fuel
    | succ => rw [SourceSem.eval]; rfl
  | @field i _ _ _ f pos =>
    simp only [Term.depth] at fuel
    obtain ⟨_,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
    have read := source_field fs nd σ i
    rw [position_name pos] at read
    rw [SourceSem.eval]
    simp only [SourceSem.support,SourceSem.tyOf,field_present fields pos,ite_true]
    rw [SourceSem.eval]
    simp only [SourceSem.support,receiverEnv,recordValue,res_ok,toList_ofList,read]
    rfl
  | neg _ ih =>
    cases n with
    | zero => simp [Term.depth] at fuel
    | succ n =>
      simp only [Term.depth] at fuel
      rw [SourceSem.eval]
      simp only [SourceSem.support,ih (Nat.le_of_succ_le_succ fuel),SourceSem.boolOf,res_ok]
      rfl
  | @conj _ _ a b _ _ _ _ l r =>
    cases n with
    | zero => simp [Term.depth] at fuel
    | succ n =>
      simp only [Term.depth] at fuel
      obtain ⟨fl,fr⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ fuel)
      rw [SourceSem.eval]
      simp only [SourceSem.support,l fl,r fr,SourceSem.boolOf,res_ok,eval]
      cases eval σ a <;> rfl

variable {s : Source} {ps : List (Predicate s.fs.length)} {qs : List (Request ps.length)}
  {pairs : SemRequests}

theorem source_observations (links : Across (linksBody s.fs ps) qs pairs)
    (state : ctx.frame.state = s.record) (nd : (s.fs.map Ident.text).Nodup)
    (room : ∀ p ∈ ps, p.body.depth 2 ≤ 255) (σ : State s.fs.length) :
    (pairs.map fun (_, f) => SourceSem.predOf (SourceSem.evalBlock SourceSem.budget ctx
      (receiverEnv (recordValue s.fs s.record.name.text σ)) f.body)) =
      (qs.map fun r => eval σ (ps.get r.target).body).map
        fun b => SourceSem.predOf (.ok (.bool b)) := by
  induction links with
  | nil => rfl
  | @cons r a _ _ head _ ih =>
    obtain ⟨_,e,info,read⟩ := predicate_read head
    obtain ⟨sp,body⟩ := info.tail
    have fields : ctx.frame.state.fields.map FieldDecl.name = s.fs := by rw [state]; rfl
    have enough : (ps.get r.target).body.depth 2 ≤ 511 :=
      Nat.le_trans (room _ (ps.get_mem _)) (by decide)
    have run := read.source_eval fields nd σ s.record.name.text enough
    rw [List.map_cons,List.map_cons,List.map_cons,ih]
    change SourceSem.predOf (SourceSem.evalBlock 512 ctx _ a.2.body) :: _ = _
    rw [body,SourceSem.evalBlock,SourceSem.blockWith,run]

run_cmd Induction.audit ``Reads.source_eval
#print axioms Reads.source_eval

end F0029.B0
