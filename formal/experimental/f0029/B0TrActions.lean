import B0TrEntry

namespace F0029.B0
open Surface Surface.Check
set_option Elab.async false

open Pipeline.Surface Pipeline.Surface.Tr
open TypedTLA (TyEnv ValEnv Val evalM evalActionM)

variable {Γ : TyEnv} {n : Nat} {fs : List Ident} {cx : Cx} {d : Nat} {e : Surface.Expr}

variable {s : Source} {q : Reading} {st : Check.St}

def Available (s : Source) (st : Check.St) (r : Reference) : Prop :=
  ∀ f ∈ s.methods.items, f.name.text = r.member.text → Entry s st r f

theorem translate_action {r : Reference} {recv : Bool} (get : Available s st r)
    (h : (B0.action s r recv).Yields e) {read xs}
    (assign : (B0.assignments (α := α) s.fs s.record.name.text read e).Yields xs)
    (ys : Fin s.fs.length → Term s.fs.length)
    (has : recv = true → Γ "self" = some (boolTuple s.fs.length))
    (value : ∀ i raw, (read raw).Yields (xs i) → Reads s.fs .boolean raw (ys i) ∧
      (receivers raw ≠ [] → recv = true) ∧ (ys i).cost ≤ 994) :
    ∃ (f : Surface.FnItem) (a : Ta .empty Γ (boolTuple s.fs.length)),
      Linked st r f ∧ stepActOf st (boolTuple s.fs.length) (f,0,r.qualified) Γ recv = .ok a ∧
      ∀ (σ : State s.fs.length) (ρ : ValEnv), (recv = true → ρ "self" = some (encode σ)) →
        evalActionM elabCfg ρ a.a = ([encode (n := s.fs.length) (fun i => eval σ (ys i))],false) := by
  obtain ⟨f,found,info⟩ := action_info h
  have key := List.find?_some found
  have input := get f (List.mem_of_find?_eq_some found) (eq_of_beq key)
  obtain ⟨id,p,fields,sp,rfl,_,w⟩ := writes assign
  obtain ⟨outer,eq⟩ := info.tail
  have need := input.neededTypes recv
  rw [needed,eq] at need
  have self : recv = true → HasInput Γ (methodCx st r f recv) s.fs.length := by
    intro hr; exact ⟨has hr,by simp [methodCx,hr]⟩
  obtain ⟨v,run,ev⟩ := w.record_tr ys (input.context recv) self id p sp need value
  refine ⟨f,Ta.ret v,input.link,input.action info run,?_⟩
  intro σ ρ env
  change evalActionM elabCfg ρ (.ret v.e) = _
  rw [evalActionM,ev σ ρ env]

/-- Parts is total on Reference. The default is unreachable at every written occurrence. -/
def predicateAt (st : Check.St) (n : Nat) (r : Reference) :
    Tm .empty (Pipeline.Model.selfTy (boolTuple n)) .bool :=
  match statePred st (boolTuple n) r.ref.expr with
  | .ok t => t
  | .error _ => Tm.boolLit false

theorem translate_predicate {r : Reference} (get : Available s st r)
    {f : Surface.FnItem} (mem : f ∈ s.methods.items) {p : Predicate s.fs.length}
    (h : (B0.predicate s.fs f).Yields p) (name : p.decl.name.text = r.member.text)
    (depth : p.body.depth 1 ≤ 256) :
    statePred st (boolTuple s.fs.length) r.ref.expr = .ok (predicateAt st s.fs.length r) ∧
    ∀ σ : State s.fs.length, evalM elabCfg .empty (Pipeline.Model.env (encode σ))
      (predicateAt st s.fs.length r).e = .ok (.bool (eval σ p.body)) := by
  obtain ⟨same,e,body,read⟩ := predicate_read h
  have input := get f mem (by rw [same,name])
  obtain ⟨_,eq⟩ := body.tail
  have need := input.neededTypes true
  rw [(read.sites eq).2] at need
  have fuel : p.body.cost ≤ 998 := by have := p.body.cost_bound; omega
  obtain ⟨v,run,ev⟩ := read.translate (Γ := Pipeline.Model.selfTy (boolTuple s.fs.length))
    (r := true) (input.context true) need (fun _ => ⟨rfl,rfl⟩) (fun _ => rfl) fuel
  have ok := input.predicate body run
  simp only [predicateAt,ok]
  exact ⟨trivial,fun σ => ev σ _ (fun _ => rfl)⟩

end F0029.B0
