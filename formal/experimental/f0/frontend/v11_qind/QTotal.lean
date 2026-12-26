import QOp

namespace F0.V11.QInd.Typed
open Sym
open SourceSem (Res)

/-- Try the input of a comprehension as an upper bound on its output.
The membership check below must establish the bound from scratch. -/
def candidates (p : Prog) (c : Cube) (env : List Sv) (n : Nat) (d : Core) : List Sv :=
  match sElements c (sev p c n env d) with
  | .ok ss => ss
  | _ =>
    let body := match d with
      | .call i _ => (nth p.funcs i).getD d
      | _ => d
    match body with
    | .op .toSet [.collect (.lit (.list vs)) _] => vs.map Sv.val
    | _ => []

def check (p : Prog) (c : Cube) : Nat → List Sv → Need → Core → Bool
  | 0, _, _, _ => false
  | n+1, env, t, a =>
    (match sev p c (n+1) env a with
      | .ok s => t.test c s
      | _ => false) ||
    match a with
    | .ite i x y =>
      check p c n env .boolean i && check p c n env t x && check p c n env t y
    | .op o args => ops (check p c n env) t o args
    | .list [x] => match t with
      | .list .lists => check p c n env (.list .any) x
      | _ => false
    | .all d b => match t with
      | .boolean =>
        let ss := candidates p c env n d
        check p c n env (.list (.among ss)) d && ss.all fun s => check p c n (s :: env) .boolean b
      | _ => false
    | .collect d b => match t with
      | .list e =>
        let ss := candidates p c env n d
        check p c n env (.list (.among ss)) d && ss.all fun s => check p c n (s :: env) (.list e) b
      | _ => false
    | .let_ x y => match sev p c n env x with
      | .ok s => check p c n (s :: env) t y
      | _ => false
    | .call i args => match sEvals (sev p c n env) args, nth p.funcs i with
      | .ok ss, some b => check p c n (sFrame ss []) t b
      | _, _ => false
    | _ => false

variable {ρ : Nat → V} {p : Prog} {c : Cube} {n : Nat}
abbrev ValidAt (p : Prog) (c : Cube) (n : Nat) (ρ : Nat → V) :=
  ∀ {env t a}, check p c n env t a = true → Gives ρ t (eval p n (env.map (Sv.inst ρ)) a)

theorem domain_sound (ih : ValidAt p c n ρ) {ss : List Sv} {env d b u}
    (ok : (check p c n env (.list (.among ss)) d &&
      ss.all fun s => check p c n (s :: env) u b) = true) :
    ∃ vs, elements (eval p n (env.map (Sv.inst ρ)) d) = .ok vs ∧
      ∀ v ∈ vs, Gives ρ u (eval p n (v :: env.map (Sv.inst ρ)) b) := by
  obtain ⟨dom, body⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨vs,eq,each⟩ := list_gives (ih dom)
  refine ⟨vs,by rw [eq]; rfl,?_⟩
  intro v m
  have mem : v ∈ insts ρ ss := each v m
  rw [insts_map] at mem
  obtain ⟨s,h,rfl⟩ := List.mem_map.mp mem
  exact ih (List.all_eq_true.mp body _ h)

theorem sound (sat : c.Sat ρ) : ValidAt p c n ρ := by
  induction n with
  | zero => intro env t a h; cases h
  | succ n ih =>
    intro env t a ok
    rw [check.eq_def] at ok
    rcases Bool.or_eq_true_iff.mp ok with leaf | h
    · split at leaf <;> try contradiction
      rename_i s eq
      exact ⟨_,sev_ok sat eq,type_sound sat leaf⟩
    split at h <;> try contradiction
    · obtain ⟨both,no⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨cond,yes⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨r,hr⟩ := bool_gives (ih cond)
      simp only [eval,interp,evalStep] at hr ⊢
      rw [hr]
      cases r
      · exact ih no
      · exact ih yes
    · exact ops_sound (ev := eval p n (env.map (Sv.inst ρ))) (fun h => ih h) h
    · split at h <;> try contradiction
      obtain ⟨vs,eq,_⟩ := list_gives (ih h)
      change Gives _ _ ((evals (eval p n _) _).bind _)
      rw [evals_cons,eq]
      refine ⟨_,rfl,[.list vs],rfl,?_⟩
      intro v m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨_,rfl⟩
    · rename_i d b
      split at h <;> try contradiction
      obtain ⟨vs,eq,each⟩ := domain_sound ih h
      change Gives _ _ ((elements (eval p n _ _)).bind _)
      rw [eq]
      obtain ⟨r,hr,_⟩ := quant_total (f := fun v => eval p n (v :: env.map (Sv.inst ρ)) b)
        (vs := vs) (want := none) (all := true) rfl fun v m => by
          obtain ⟨r,e⟩ := bool_gives (each v m)
          exact ⟨r,e,rfl⟩
      exact ⟨_,hr,r,rfl⟩
    · rename_i d b
      split at h <;> try contradiction
      obtain ⟨vs,eq,each⟩ := domain_sound ih h
      obtain ⟨ys,hg,mem⟩ := gathers (xs := vs) each
      change Gives _ _ (evCollect (eval p n) _ _ _)
      rw [evCollect,eq,Res.bind,hg]
      exact ⟨_,rfl,ys,rfl,mem⟩
    · split at h <;> try contradiction
      rename_i s eq
      change Gives _ _ ((eval p n _ _).bind _)
      rw [sev_ok sat eq]
      exact ih h
    · rename_i i args
      split at h <;> try contradiction
      rename_i ss b vals found
      have yes := evals_agrees (es := args) fun e =>
        sev_agrees (p := p) (n := n) (env := env) (e := e) sat
      rw [vals] at yes
      change Gives _ _ ((evals (eval p n _) _).bind _)
      rw [show evals _ _ = _ from yes,Res.bind,found]
      rw [show ([] : List V) = insts ρ [] from rfl, frame_insts, insts_map]
      exact ih h

end F0.V11.QInd.Typed
