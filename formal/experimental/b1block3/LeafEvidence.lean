import LeafActuals

namespace B1.V1.Leaf
open F0029 Strict
open Machine (Shape Context ValueIn ofScalar)

variable {p : Caller} {as : List Child} {Γ : Context} {Φ : Machine.Signatures}
  {body : Machine.Term} {t : Shape}

private def temps (as : List Child) := as.map fun a => (temp a.id.text,a.shape)

private theorem kept {x} (absent : x ∉ as.map (fun a => a.id.text)) :
    Machine.scope Γ (temps as) (temp x) = Γ (temp x) := by
  induction as generalizing Γ with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    exact (ih (Γ := Context.extend Γ (temp a.id.text) a.shape) absent.2).trans
      (by simp [Context.extend,temp_inj,absent.1])

private theorem slots (nd : (as.map (fun a => a.id.text)).Nodup) :
    ∀ a ∈ as, Machine.scope Γ (temps as) (temp a.id.text) = some a.shape := by
  induction as generalizing Γ with
  | nil => simp
  | cons a as ih =>
    obtain ⟨first,rest⟩ := List.nodup_cons.mp nd
    rw [List.forall_mem_cons]
    exact ⟨(kept (Γ := Context.extend Γ (temp a.id.text) a.shape) first).trans
      (by simp [Context.extend]), ih (Γ := Context.extend Γ (temp a.id.text) a.shape) rest⟩

private theorem ref {x r} (hit : Γ x = some (ofScalar r)) :
    Nonempty (ValueIn Φ Γ (.name x) (ofScalar r)) := by
  have tag : (ofScalar r).scalar? = some r := by cases r <;> rfl
  have lookup : Γ.raw x = some r := by simp [Context.raw,hit,tag]
  have other : Machine.other Γ (.inline (Raw.path ⟨x,default⟩ default default)) = none := by
    simp [Machine.other,Raw.path,hit,tag,guard]
  exact ⟨.piece (.raw other rfl
    (.localVar ⟨x,default⟩ r lookup (.inl rfl)))⟩

private theorem revealOK (args : ∀ a ∈ as, Argument p a)
    (hits : ∀ a ∈ as, Γ (temp a.id.text) = some a.shape)
    (ok : Nonempty (ValueIn Φ (Machine.scope Γ (as.map Child.formal)) body t)) :
    Nonempty (ValueIn Φ Γ (reveal (as.map Child.binding) body) t) := by
  induction as generalizing Γ with
  | nil => exact ok
  | cons a as ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp args
    obtain ⟨hit,rest⟩ := List.forall_mem_cons.mp hits
    have scalar : ∃ r, a.shape = ofScalar r := by
      have h := head.ready.expected
      generalize a.kind = k at h
      cases k
      · exact ⟨.bool,(Option.some.inj h).symm⟩
      · exact ⟨.int,(Option.some.inj h).symm⟩
      · contradiction
    obtain ⟨r,eq⟩ := scalar
    have name : Nonempty (ValueIn Φ Γ (.name (temp a.id.text)) a.shape) := by
      rw [eq] at hit ⊢
      exact ref hit
    obtain ⟨v⟩ := name
    obtain ⟨w⟩ := ih (Γ := Context.extend Γ a.id.text a.shape) tail
      (fun b mem => by simp [Context.extend,Ne.symm (fresh head.ready.legal b.id.text),rest b mem]) ok
    exact ⟨.bind _ v w⟩

private theorem hideOK (args : ∀ a ∈ as, Argument p a) (typed : p.Aligned)
    (align : InScope p.env.vars Γ)
    (ok : Nonempty (ValueIn Φ (Machine.scope Γ (temps as)) body t)) :
    Nonempty (ValueIn Φ Γ (hide (as.map Child.binding) body) t) := by
  induction as generalizing Γ with
  | nil => exact ok
  | cons a as ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp args
    obtain ⟨v⟩ := Flat.Evidence.get (Φ := Φ) head.evidence align head.ready.expected
    obtain ⟨w⟩ := ih tail (align.hidden typed [(a.id.text,a.shape)]) ok
    exact ⟨.bind _ (.ascribe _ v) w⟩

-- The callee sees all formals only after all actuals have been staged.
theorem evidence {f : Machine.Function} {us vs k}
    (args : ∀ a ∈ as, Argument p a) (typed : p.Aligned)
    (params : Parameters (as.map Child.param) us vs) (nd : (keys vs).Nodup)
    (names : vars vs = as.map Child.binder) (hints : formalHints (vars vs) = as.map Child.formal)
    (result : shapeOf k = some f.result) (proof : Flat.Evidence (vars vs) k f.body) :
    Flat.Evidence p.env.vars k (inlineCall (as.map Child.binding) f) := by
  intro Γ align Φ
  have unique : (as.map (fun a => a.id.text)).Nodup := by
    simpa [keys,names,List.map_map,Function.comp_def,Child.binder] using nd
  have callee := params.context nd (bs := []) (Γ := Machine.scope Γ (temps as))
    (by simp [InScope,Lex.lookup])
  rw [List.append_nil,hints] at callee
  obtain ⟨v⟩ := proof.get (Φ := Φ) callee result
  refine ⟨_,result,hideOK args typed align ?_⟩
  exact revealOK args (slots unique) ⟨.ascribe _ v⟩

end B1.V1.Leaf
