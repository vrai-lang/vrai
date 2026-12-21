import ReceiverArgs

namespace B1.V1.Receiver
open F0029 Strict
open Machine (Context ValueIn ofScalar)

variable {mode : Mode} {bs : Lex.Names} {ctx : SourceSem.Ctx} {l : Machine.Layout}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {d : Nat} {cost : Size}
  {Γ : Context} {Φ : Machine.Signatures} {as : List Child} {body : Machine.Term} {t : Machine.Shape}

private def Slots (as : List Child) (Γ : Context) :=
  ∀ a ∈ as, Γ (temp a.id.text) = some a.shape

-- The continuation gets every saved slot and the preservation of
-- pre-existing slots outside this suffix. No formal is visible yet.
private theorem store (args : ∀ a ∈ as, Argument mode bs ctx l s ρ d cost a)
    (typed : Typed bs s ρ l) (align : ContextOK mode bs Γ)
    (unique : (as.map (fun a => a.id.text)).Nodup)
    (next : ∀ Δ, Slots as Δ →
      (∀ x ∉ as.map (fun a => a.id.text), Δ (temp x) = Γ (temp x)) →
      Nonempty (ValueIn Φ Δ body t)) :
    Nonempty (ValueIn Φ Γ (hide (as.map Child.binding) body) t) := by
  induction as generalizing Γ with
  | nil => exact next Γ (by simp [Slots]) (by simp)
  | cons a as ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp args
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    obtain ⟨v⟩ := head.evidence align Φ
    suffices Nonempty (ValueIn Φ (Context.extend Γ (temp a.id.text) a.shape)
        (hide (as.map Child.binding) body) t) from
      this.elim fun w => ⟨.bind _ (.ascribe _ v) w⟩
    apply ih (Γ := Context.extend Γ (temp a.id.text) a.shape) tail (align.hidden typed [(a.id.text,a.shape)]) nd
    intro Δ ready kept
    apply next Δ
    · exact List.forall_mem_cons.mpr ⟨(kept _ fresh).trans (by simp [Context.extend]),ready⟩
    · intro x absent
      simp only [List.map_cons,List.mem_cons,not_or] at absent
      rw [kept x absent.2]
      simp [Context.extend,temp_inj,absent.1]

private theorem fetch {a : Child} {reader} (ready : Ready reader a)
    (slot : Γ (temp a.id.text) = some a.shape) :
    Nonempty (ValueIn Φ Γ (.name (temp a.id.text)) a.shape) := by
  have scalar : ∃ r, a.shape = ofScalar r := by
    have h := ready.expected
    generalize a.kind = k at h
    cases k
    · exact ⟨.bool,(Option.some.inj h).symm⟩
    · exact ⟨.int,(Option.some.inj h).symm⟩
    · contradiction
  obtain ⟨r,eq⟩ := scalar
  rw [eq] at slot ⊢
  have tag : (ofScalar r).scalar? = some r := by cases r <;> rfl
  let x : Surface.Ident := ⟨temp a.id.text,default⟩
  have other : Machine.other Γ (.inline (Raw.path x default default)) = none := by
    simp [Machine.other,Raw.path,x,slot,tag,guard]
  have read : Γ.raw x.text = some r := by simp [Context.raw,x,slot,tag]
  exact ⟨.piece (.raw other rfl (.localVar x r read (.inl rfl)))⟩

private theorem restore {reader} (ready : ∀ a ∈ as, Ready reader a) (slots : Slots as Γ)
    (ok : Nonempty (ValueIn Φ (Machine.scope Γ (as.map Child.formal)) body t)) :
    Nonempty (ValueIn Φ Γ (reveal (as.map Child.binding) body) t) := by
  induction as generalizing Γ with
  | nil => exact ok
  | cons a as ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ready
    obtain ⟨hit,rest⟩ := List.forall_mem_cons.mp slots
    obtain ⟨v⟩ := fetch (Φ := Φ) head hit
    obtain ⟨w⟩ := ih (Γ := Context.extend Γ a.id.text a.shape) tail
      (fun b mem => by simp [Context.extend,Ne.symm (fresh head.legal b.id.text),rest b mem]) ok
    exact ⟨.bind _ v w⟩

-- The free body's original proof only sees the formals, even though
-- the enclosing argument expressions need a receiver-bearing context.
theorem callEvidence {f : Machine.Function} {us vs k}
    (args : ∀ a ∈ as, Argument mode bs ctx l s ρ d cost a)
    (typed : Typed bs s ρ l) (params : Parameters (as.map Child.param) us vs)
    (nd : (keys vs).Nodup) (names : vars vs = as.map Child.binder)
    (hints : formalHints (vars vs) = as.map Child.formal)
    (result : shapeOf k = some f.result) (proof : Flat.Evidence (vars vs) k f.body)
    (align : ContextOK mode bs Γ) (Φ) :
    Nonempty (ValueIn Φ Γ (inlineCall (as.map Child.binding) f) f.result) := by
  have unique : (as.map (fun a => a.id.text)).Nodup := by
    simpa [keys,names,List.map_map,Function.comp_def,Child.binder] using nd
  apply store args typed align unique
  intro Δ slots _
  have callee := params.context nd (bs := []) (Γ := Δ) (by simp [InScope,Lex.lookup])
  rw [List.append_nil,hints] at callee
  obtain ⟨v⟩ := proof.get (Φ := Φ) callee result
  exact restore (fun a mem => (args a mem).ready) slots ⟨.ascribe _ v⟩

end B1.V1.Receiver
