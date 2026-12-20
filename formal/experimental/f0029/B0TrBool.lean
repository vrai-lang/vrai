import B0TrField

namespace F0029.B0
open Surface Surface.Check
set_option Elab.async false

open Pipeline.Surface Pipeline.Surface.Tr
open TypedTLA (TyEnv ValEnv Val evalM evalActionM)

variable {Γ : TyEnv} {n : Nat} {fs : List Ident} {cx : Cx} {d : Nat} {e : Surface.Expr}

variable {r : Bool}

def Evaluates (r : Bool) (x : Term n) (v : Tm .empty Γ .bool) : Prop :=
  ∀ (σ : State n) (ρ : ValEnv), (r = true → ρ "self" = some (encode σ)) →
    evalM elabCfg .empty ρ v.e = .ok (.bool (eval σ x))

theorem Evaluates.neg {x : Term n} {v : Tm .empty Γ .bool} (h : Evaluates r x v) :
    Evaluates r (.neg x) (Tm.not v) := by
  intro σ ρ env
  change evalM elabCfg .empty ρ (.not v.e) = _
  rw [evalM,h σ ρ env]; rfl

theorem Evaluates.conj {x y : Term n} {v u : Tm .empty Γ .bool}
    (h : Evaluates r x v) (j : Evaluates r y u) : Evaluates r (.conj x y) (Tm.and v u) := by
  intro σ ρ env
  change evalM elabCfg .empty ρ (.and v.e u.e) = _
  rw [evalM,h σ ρ env,j σ ρ env,eval]
  cases eval σ x <;> rfl

theorem Term.cost_bound (x : Term n) : x.cost ≤ 3 * x.depth 1 := by
  induction x <;> simp only [Term.cost,Term.depth] <;> omega

set_option maxHeartbeats 1500000 in
theorem Reads.translate {w x} (read : Reads fs w e x) (h : TranslationContext fs cx)
    (types : TypesAt cx (receivers e)) (has : r = true → HasInput Γ cx fs.length)
    (live : receivers e ≠ [] → r = true) (room : x.cost ≤ d) :
    ∃ v : Tm .empty Γ .bool, tr d .empty Γ cx e = .ok ⟨.bool,v⟩ ∧ Evaluates r x v := by
  induction read generalizing d with
  | @lit w v p =>
    cases d with
    | zero => simp [Term.cost] at room
    | succ d =>
      refine ⟨Tm.boolLit v,?_,fun _ _ _ => rfl⟩
      rw [tr]; simp only [h.wants]; rfl
  | @field i w p q f pos =>
    simp only [Term.cost] at room
    obtain ⟨d,rfl⟩ : ∃ j, d = j+3 := ⟨d-3,by omega⟩
    have on := live (by simp [receivers])
    obtain ⟨v,run,ev⟩ := field_tr h (has on) pos p q (types p (by simp [receivers])) d
    exact ⟨v,run,fun σ ρ env => ev σ ρ (env on)⟩
  | @neg a x w p _ ih =>
    simp only [Term.cost] at room
    obtain ⟨d,rfl⟩ : ∃ j, d = j+2 := ⟨d-2,by omega⟩
    rw [receivers] at types live
    obtain ⟨v,run,ev⟩ := ih (d := d) types live (by omega)
    refine ⟨Tm.not v,?_,ev.neg⟩
    rw [tr]
    simp only [h.wants,as_bool run]; rfl
  | @conj b a x y w p _ _ l j =>
    simp only [Term.cost] at room
    obtain ⟨d,rfl⟩ : ∃ i, d = i+3 := ⟨d-3,by omega⟩
    rw [receivers] at types
    simp only [receivers,ne_eq,List.append_eq_nil_iff] at live
    obtain ⟨u,ru,hu⟩ := l (d := d) (List.forall_mem_append.mp types).1
      (fun ne => live (fun eq => ne eq.1)) (by omega)
    obtain ⟨v,rv,hv⟩ := j (d := d) (List.forall_mem_append.mp types).2
      (fun ne => live (fun eq => ne eq.2)) (by omega)
    refine ⟨Tm.and u v,?_,hu.conj hv⟩
    rw [tr]
    simp only [h.wants]
    rw [trBinary]
    simp only [as_bool ru,as_bool rv]
    split <;> rfl

run_cmd Induction.audit ``Reads.translate
#print axioms Reads.translate

end F0029.B0
