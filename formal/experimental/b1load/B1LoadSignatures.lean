import B1LoadInput

namespace B1.V1.LoadProof
open Surface F0029 SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {u : Frame.Input} {f : FnItem}

private theorem named {k t} (ok : B0.namedType k t = true) (safe : k ≠ "Nat") :
    SourceSem.isNat t = false := by
  unfold B0.namedType at ok
  split at ok <;> try contradiction
  exact decide_eq_false (fun eq => safe ((eq_of_beq ok).symm.trans eq))

private theorem scalar {t k} (hit : Lex.scalar t = some k) :
    SourceSem.isNat t = false := by
  unfold Lex.scalar at hit
  split at hit
  · exact named (by assumption : B0.namedType "Int" t = true) (by decide)
  split at hit <;> try contradiction
  exact named (by assumption : B0.namedType "Bool" t = true) (by decide)

def natSignature (k : FnItem) : Bool :=
  decide (SourceSem.isNat k.ret ∨ k.params.any fun | .mk _ t _ => SourceSem.isNat t)

private theorem method (s : Formed g c h q) (mem : f ∈ h.methods) : natSignature f = false := by
  obtain ⟨_,_,_,lex⟩ := PreLoad.methodRead s mem
  unfold Lex.method at lex
  obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp lex
  obtain ⟨_,check,_⟩ := Option.bind_eq_some_iff.mp rest
  have nil := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (guard_ok.mp first)).1).2
  have result : SourceSem.isNat f.ret = false := by
    have ret := guard_ok.mp check
    split at ret
    · have safe : h.state.name.text ≠ "Nat" := by
        intro eq
        have test := s.owner
        rw [names,eq] at test
        contradiction
      exact named (Bool.and_eq_true_iff.mp ret).2 safe
    · exact named (Bool.and_eq_true_iff.mp ret).2 (by decide)
  simp [natSignature,nil,result]

private theorem helper (s : Formed g c h q) (mem : f ∈ globals h.items) :
    natSignature f = false := by
  obtain ⟨xs,src⟩ := Pass.source s
  rw [← src.original] at mem
  obtain ⟨a,inside,rfl⟩ := List.mem_map.mp mem
  have recd := src.ordered.mem inside
  have params : (a.fn.params.any fun | .mk _ t _ => SourceSem.isNat t) = false := by
    apply List.any_eq_false.mpr
    rintro ⟨x,t,sp⟩ m
    obtain ⟨_,_,hit⟩ := PreLoad.mapped recd.params m
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,kind,_⟩ := Option.bind_eq_some_iff.mp rest
    change ¬SourceSem.isNat t = true
    simp [scalar kind]
  simp [natSignature,scalar recd.ret,params]

theorem signatures (s : Formed g c h q) :
    (h.methods ++ globals h.items).find? natSignature = none := by
  apply List.find?_eq_none.mpr
  intro f mem
  rcases List.mem_append.mp mem with m | m
  · simp [method s m]
  · simp [helper s m]

#print axioms signatures
end B1.V1.LoadProof
