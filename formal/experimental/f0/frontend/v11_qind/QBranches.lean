import QProof
import QTotal

namespace F0.V11.QInd
open Sym

/-- Forget a guard only after proving it returns a Boolean. If it is false
the branch has no outcomes. If true, check the body on the larger domain.
In particular no such approximation can witness that a step is enabled. -/
def branches (p : Prog) (c : Cube) (post : Sv → Sx Bool) : Nat → List Sv → Act → Sx Bool
  | 0, _, _ => .need .stuck
  | n+1, env, a =>
    match a with
    | .require e body =>
      match (sev p c n env e).bind (Sv.truth c) with
      | .ok false => .ok true
      | .ok true => branches p c post n env body
      | .need w =>
        if Typed.check p c n env .boolean e then branches p c post n env body
        else .need w
      | .fault => .fault
    | .any d body =>
      (sElements c (sev p c n env d)).bind fun ss =>
        every (fun s => branches p c post n (s :: env) body) ss
    | _ => after p ⟨n+1,env,a⟩ c post

theorem branches_sound {p c ρ} {post : Sv → Sx Bool} {Q : V → Prop} (sat : Cube.Sat c ρ)
    (landing : ∀ w, post w = .ok true → Q (Sv.inst ρ w)) :
    ∀ {n env a}, branches p c post n env a = .ok true → Good (run p n (insts ρ env) a) Q := by
  intro n
  induction n with
  | zero => intro env a h; cases h
  | succ n ih =>
    intro env a ok
    rw [branches.eq_def] at ok
    simp only at ok
    split at ok
    · rename_i e a
      simp only [run,interp,runStep,insts_map]
      split at ok
      · rename_i h
        rw [show (interp p n).ev _ _ = _ from bool_result sat h]
        exact good_none
      · rename_i h
        rw [show (interp p n).ev _ _ = _ from bool_result sat h, ← insts_map]
        exact ih ok
      · split at ok <;> try contradiction
        rename_i h
        obtain ⟨v,eq⟩ := Typed.bool_gives (Typed.sound sat h)
        rw [show (interp p n).ev _ _ = _ from eq, ← insts_map]
        cases v
        · exact good_none
        · exact ih ok
      · cases ok
    · rename_i d a
      cases r : sElements c (sev p c n env d) <;> rw [r] at ok <;> try cases ok
      rename_i ss
      have eq := elements_agrees sat (sev_agrees (p:=p) (n:=n) (env:=env) (e:=d) sat)
      rw [r] at eq
      simp only [run,interp,runStep,insts_map]
      rw [show elements ((interp p n).ev _ _) = _ from eq,Run.after,insts_map]
      apply good_runs
      intro v m
      obtain ⟨u,mem,rfl⟩ := List.mem_map.mp m
      rw [Sx.bind] at ok
      have h := ih (env := u :: env) (a := a) (every_mem ok u mem)
      rw [insts_map,List.map_cons] at h
      exact h
    · exact after_sound (j := ⟨n+1,env,a⟩) sat ok landing

end F0.V11.QInd
