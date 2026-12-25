import V11OrbitOps

/-!
# The evaluators agree at every renaming

`interp_ren`: where the evaluator of `V11OrbitEval` has an answer, the ordinary evaluator gives the
renamed answer in the renamed environment. The identity is one of the renamings, so this also says
that the answer is right as it stands. An action gives the renamed successors, in some order, and
faults in the same cases.
-/

namespace F0.V11
open SourceSem (Res Gap)

theorem ren_eq_bool {f s x b} (h : Shape.ren f s x = .bool b) : x = .bool b := by
  cases s <;> cases x <;> simp_all [Shape.ren]

theorem onBool_rel {σ α β} {P : α → β → Prop} {r : Res SV} {r' : Res V} {yes no fault gap}
    {yes' no' fault' gap'} (h : Sim (Ren σ) r r') (y : P (yes ()) (yes' ())) (n : P (no ()) (no' ()))
    (f : P fault fault') (g : ∀ w x, P (gap w) x) :
    P (onBool (bare_ r) yes no fault gap) (onBool r' yes' no' fault' gap') := by
  cases r with
  | ok p =>
    obtain ⟨v, rfl, e⟩ := h
    obtain ⟨s, x⟩ := p
    cases x with
    | bool b =>
      simp only [Ren, SV.ren, ren_bool] at e
      subst e
      cases b
      · exact n
      · exact y
    | _ => exact g _ _
  | fault => cases h; exact f
  | gap w => exact g _ _

theorem cond_ren {σ α β} {T : α → β → Prop} {r : Res SV} {r' : Res V} {y n y' n'}
    (h : Sim (Ren σ) r r') (a : Sim T y y') (b : Sim T n n') :
    Sim T (onBool (bare_ r) (fun _ => y) (fun _ => n) .fault .gap)
      (onBool r' (fun _ => y') (fun _ => n') .fault .gap) :=
  onBool_rel (P := Sim T) (yes := fun _ => y) (no := fun _ => n) (fault := .fault) (gap := .gap)
    (yes' := fun _ => y') (no' := fun _ => n') (fault' := .fault) (gap' := .gap) h a b rfl
    fun _ _ => trivial

/-! ## Patterns -/

def Envs (σ : List Nat) (o : Option (List SV)) (o' : Option (List V)) : Prop := o' = o.map (rens σ)

theorem fieldsO_ren {σ f g} (h : ∀ p v env, Sim (Envs σ) (f p v env) (.ok (g p (v.ren (act σ)) (rens σ env)))) :
    ∀ ps vs env, Sim (Envs σ) (fieldsO f ps vs env) (.ok (fields g ps (rens σ vs) (rens σ env)))
  | [], [], _ => ⟨_, rfl, rfl⟩
  | [], _ :: _, _ => ⟨_, rfl, rfl⟩
  | _ :: _, [], _ => ⟨_, rfl, rfl⟩
  | p :: ps, v :: vs, env => by
    have k := h p v env
    simp only [fieldsO, rens, List.map_cons, fields]
    cases e : f p v env with
    | ok o =>
      rw [e] at k
      obtain ⟨o', e', t⟩ := k
      cases e'
      rw [t]
      cases o with
      | none => exact ⟨_, rfl, rfl⟩
      | some env' => exact fieldsO_ren h ps vs env'
    | fault => rw [e] at k; cases k
    | gap g => trivial

theorem someO_ren {σ f} {g : Pat → Option (List V)} (h : ∀ p, Sim (Envs σ) (f p) (.ok (g p))) :
    ∀ ps, Sim (Envs σ) (someO f ps) (.ok (ps.findSome? g))
  | [] => ⟨_, rfl, rfl⟩
  | p :: ps => by
    have k := h p
    simp only [someO, List.findSome?_cons]
    cases e : f p with
    | ok o =>
      rw [e] at k
      obtain ⟨o', e', t⟩ := k
      cases e'
      rw [t]
      cases o with
      | none => exact someO_ren h ps
      | some env' => exact ⟨_, rfl, rfl⟩
    | fault => rw [e] at k; cases k
    | gap g => trivial

theorem matches_lit {n w x env} : matches_ (n + 1) (.lit w) x env = bif w.same x then some env else none := by
  show (if w.same x = true then some env else none) = _
  cases w.same x <;> rfl

theorem lit_ren {G σ} (i : In G σ) (n w v env) : Sim (Envs σ) (matchO G (n + 1) (.lit w) v env)
    (.ok (matches_ (n + 1) (.lit w) (v.ren (act σ)) (rens σ env))) := by
  have k := eqO_ren (G := G) (σ := σ) false i [(.plain, w), v]
  simp only [rens, List.map_cons, List.map_nil, opTwo, SV.ren, ren_plain, Bool.false_eq_true,
    ite_false] at k
  rw [matches_lit]
  unfold matchO
  dsimp only [SV.ren]
  generalize w.same (v.1.ren (act σ) v.2) = c at k ⊢
  cases e : eqO G false [(.plain, w), v] with
  | ok q =>
    rw [e] at k
    obtain ⟨b, e', r⟩ := k
    cases e'
    obtain ⟨s, x⟩ := q
    have := ren_eq_bool (Eq.symm r)
    subst this
    cases c <;> exact ⟨_, rfl, rfl⟩
  | fault => rw [e] at k; cases k
  | gap g => trivial

theorem matchO_ren {G σ} (i : In G σ) : ∀ n p v env,
    Sim (Envs σ) (matchO G n p v env) (.ok (matches_ n p (v.ren (act σ)) (rens σ env)))
  | 0, _, _, _ => trivial
  | n + 1, p, v, env => by
    cases p with
    | wild => exact ⟨_, rfl, rfl⟩
    | bind => exact ⟨_, rfl, rfl⟩
    | lit w => exact lit_ren i n w v env
    | con j ps =>
      obtain ⟨s, x⟩ := v
      unfold matchO matches_
      dsimp only
      split
      · rename_i l vs e
        cases e
        simp only [SV.ren, ren_plain]
        split
        · have := fieldsO_ren (fun p v env => matchO_ren i n p v env) ps (vs.map (.plain, ·)) env
          rwa [show rens σ (vs.map ((.plain, ·) : V → SV)) = vs from map_plain] at this
        · exact ⟨_, rfl, rfl⟩
      · rename_i rows l vs e
        cases e
        simp only [SV.ren, Shape.ren]
        split
        · have := fieldsO_ren (fun p v env => matchO_ren i n p v env) ps (shaped (rowOf rows l) vs) env
          rwa [show rens σ (shaped (rowOf rows l) vs) = _ from args_ren] at this
        · exact ⟨_, rfl, rfl⟩
      · trivial
    | or ps => exact someO_ren (fun p => matchO_ren i n p v env) ps

def Arms {β} (σ : List Nat) (o : Option (List SV × β)) (o' : Option (List V × β)) : Prop :=
  o' = o.map fun (env, b) => (rens σ env, b)

abbrev Evals (σ : List Nat) (f : List SV → Core → Res SV) (g : List V → Core → Res V) : Prop :=
  ∀ env e, Sim (Ren σ) (f env e) (g (rens σ env) e)

theorem selectO_ren {G σ β f g} (i : In G σ) (h : Evals σ f g) (v env) :
    ∀ arms : List (Pat × Option Core × β),
      Sim (Arms σ) (selectO G f v env arms) (select g (v.ren (act σ)) (rens σ env) arms)
  | [] => ⟨_, rfl, rfl⟩
  | (p, c, b) :: rest => by
    have k := matchO_ren i patDepth p v env
    unfold selectO select
    cases e : matchO G patDepth p v env with
    | ok o =>
      rw [e] at k
      obtain ⟨o', e', t⟩ := k
      cases e'
      rw [t]
      cases o with
      | none => exact selectO_ren i h v env rest
      | some env' =>
        cases c with
        | none => exact ⟨_, rfl, rfl⟩
        | some c =>
          have k := h env' c
          simp only [Option.map_some, Res.bind]
          cases a : f env' c with
          | ok q =>
            rw [a] at k
            obtain ⟨x, e', r⟩ := k
            obtain ⟨s, y⟩ := q
            rw [e']
            cases y with
            | bool d =>
              simp only [Ren, SV.ren, ren_bool] at r
              subst r
              cases d
              · exact selectO_ren i h v env rest
              · exact ⟨_, rfl, rfl⟩
            | _ => trivial
          | fault => rw [a] at k; rw [show g (rens σ env') c = .fault from k]; rfl
          | gap w => trivial
    | fault => rw [e] at k; cases k
    | gap g => trivial

theorem evalsO_ren {σ} {f : Core → Res SV} {g : Core → Res V} (h : ∀ e, Sim (Ren σ) (f e) (g e)) :
    ∀ es, Sim (fun ps vs => vs = rens σ ps) (evalsO f es) (evals g es)
  | [] => ⟨_, rfl, rfl⟩
  | e :: es => by
    have k := h e
    have ks := evalsO_ren h es
    unfold evalsO evals
    cases a : f e with
    | ok p =>
      rw [a] at k
      obtain ⟨v, e', r⟩ := k
      rw [e']
      dsimp only [Res.bind]
      cases b : evalsO f es with
      | ok ps =>
        rw [b] at ks
        obtain ⟨vs, e', r'⟩ := ks
        rw [e']
        exact ⟨_, rfl, by rw [r, r']; rfl⟩
      | fault => rw [b] at ks; rw [show evals g es = .fault from ks]; rfl
      | gap g => trivial
    | fault => rw [a] at k; rw [show g e = .fault from k]; rfl
    | gap g => trivial

/-! ## Domains -/

/-- The ordinary domain has the renamed elements, in the same order unless the domain is `free`. -/
def Covers (σ : List Nat) (d : Dom) (ys : List V) : Prop :=
  ys.Perm (rens σ d.items) ∧ (d.free = false → ys = rens σ d.items)

theorem domsO_ren {G σ} (i : In G σ) (p : SV) :
    ∀ d ∈ domsO G p, ∃ ys, p.ren (act σ) = .list ys ∧ Covers σ d ys := by
  intro d m
  have shape : ∀ (w : Shape) (xs : List V), rens σ (xs.map ((w, ·) : V → SV)) = xs.map (w.ren (act σ)) := fun w xs => by
    simp only [rens, List.map_map]; rfl
  unfold domsO at m
  split at m
  · rename_i xs
    have ordered : ∃ ys, SV.ren (act σ) (.plain, .list xs) = .list ys ∧
        Covers σ ⟨false, xs.map (.plain, ·)⟩ ys :=
      ⟨xs, ren_plain, .of_eq map_plain.symm, fun _ => map_plain.symm⟩
    dsimp only at m
    split at m
    · rename_i c
      rcases List.mem_cons.mp m with rfl | m
      · have := same_iff.mp c
        cases this
        refine ⟨_, ren_plain, ?_, nofun⟩
        rw [show rens σ _ = _ from shape .atom _]
        simp only [atomsOf, List.map_map]
        have : (Shape.ren (act σ) .atom ∘ fun i => V.con i []) = (fun i => V.con i []) ∘ act σ := rfl
        rw [this, ← List.map_map, act_range i.perm]
        exact (i.perm.map _).symm
      · rw [List.mem_singleton.mp m]; exact ordered
    · rw [List.mem_singleton.mp m]; exact ordered
  · rename_i w xs
    rw [List.mem_singleton.mp m]
    exact ⟨_, rfl, .of_eq (shape w xs).symm, fun _ => (shape w xs).symm⟩
  · rename_i w xs
    split at m
    · rename_i c
      rw [List.mem_singleton.mp m]
      obtain ⟨_, e, up, fx⟩ := fits_set.mp c
      cases e
      refine ⟨_, rfl, ?_, nofun⟩
      rw [show rens σ _ = _ from shape w xs]
      exact perm_toSet (nodup_ren i fx (ascending_nodup up))
    · cases m
  · cases m

theorem attempt_sim {α β} {T : α → β → Prop} {k : Dom → Res α} {r : Res β} :
    ∀ {ds}, (∀ d ∈ ds, Sim T (k d) r) → Sim T (attempt k ds) r
  | [], _ => trivial
  | d :: ds, h => by
    have a := h d (by simp)
    unfold attempt
    split
    · have b := attempt_sim fun d m => h d (List.mem_cons_of_mem _ m)
      split
      · trivial
      · exact b
    · exact a

/-- Every reading of the domain follows `l`, so the attempt does. -/
theorem over_domain {G σ α β} {T : α → β → Prop} {p : SV} {k : Dom → Res α} {l : List V → Res β}
    {keep : Dom → Bool} (i : In G σ) (h : ∀ d ys, keep d = true → Covers σ d ys → Sim T (k d) (l ys)) :
    Sim T (attempt k ((domsO G p).filter keep)) ((elements (.ok (p.ren (act σ)))).bind l) :=
  attempt_sim fun d m => by
    obtain ⟨m, c⟩ := List.mem_filter.mp m
    obtain ⟨ys, e, cover⟩ := domsO_ren i p d m
    rw [e]
    exact h d ys c cover

abbrev Body (σ : List Nat) (f : SV → Res SV) (g : V → Res V) : Prop :=
  ∀ p, Sim (Ren σ) (f p) (g (p.ren (act σ)))

/-! ## Conditions over a domain -/

theorem asks_total {f} : ∀ {ps}, asksO f ps ≠ .fault
  | [], h => by cases h
  | p :: ps, h => by
    unfold asksO at h
    split at h
    · cases e : asksO f ps with
      | fault => exact asks_total e
      | _ => rw [e] at h; cases h
    · cases h
    · cases e : asksO f ps with
      | fault => exact asks_total e
      | _ => rw [e] at h; cases h
    · cases h

/-- What an answer means for the ordinary evaluator. -/
def answerOf : Option Bool → Res V
  | some b => .ok (.bool b)
  | none => .fault

theorem asks_ren {σ f g} (h : Body σ f g) : ∀ {ps rs}, asksO f ps = .ok rs →
    rs.map (·.1) = ps ∧ ∀ r ∈ rs, g (r.1.ren (act σ)) = answerOf r.2
  | [], rs, e => by cases e; exact ⟨rfl, by simp⟩
  | p :: ps, rs, e => by
    have k := h p
    unfold asksO at e
    split at e
    · rename_i s b a
      rw [a] at k
      obtain ⟨v, k, r⟩ := k
      cases c : asksO f ps with
      | ok qs =>
        rw [c] at e
        cases e
        obtain ⟨l, all⟩ := asks_ren h c
        refine ⟨by simp [l], fun r m => ?_⟩
        rcases List.mem_cons.mp m with rfl | m
        · dsimp only
          rw [k, r]
          simp only [SV.ren, ren_bool, answerOf]
        · exact all r m
      | _ => rw [c] at e; cases e
    · cases e
    · rename_i a
      rw [a] at k
      cases c : asksO f ps with
      | ok qs =>
        rw [c] at e
        cases e
        obtain ⟨l, all⟩ := asks_ren h c
        refine ⟨by simp [l], fun r m => ?_⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact k
        · exact all r m
      | _ => rw [c] at e; cases e
    · cases e

theorem quant_all {a g} : ∀ {ys}, (∀ y ∈ ys, g y = .ok (.bool a)) → quant a g ys = .ok (.bool a)
  | [], _ => rfl
  | y :: ys, h => by
    simp only [quant, h y (by simp)]
    cases a <;> exact quant_all fun y m => h y (List.mem_cons_of_mem _ m)

theorem quant_some {a g} : ∀ {ys}, (∀ y ∈ ys, ∃ b, g y = .ok (.bool b)) →
    (∃ y ∈ ys, g y = .ok (.bool !a)) → quant a g ys = .ok (.bool !a)
  | [], _, h => by simp at h
  | y :: ys, h, ⟨z, m, e⟩ => by
    obtain ⟨b, k⟩ := h y (by simp)
    simp only [quant, k]
    by_cases eq : b = a
    · subst eq
      have : ∃ y ∈ ys, g y = .ok (.bool !b) := by
        rcases List.mem_cons.mp m with rfl | m
        · rw [k] at e; cases b <;> cases e
        · exact ⟨z, m, e⟩
      have := quant_some (fun y m => h y (List.mem_cons_of_mem _ m)) this
      cases b <;> exact this
    · cases a <;> cases b <;> first | rfl | exact absurd rfl eq

theorem quant_fault {a g} : ∀ {ys}, (∀ y ∈ ys, g y = .ok (.bool a) ∨ g y = .fault) →
    (∃ y ∈ ys, g y = .fault) → quant a g ys = .fault
  | [], _, h => by simp at h
  | y :: ys, h, ⟨z, m, e⟩ => by
    rcases h y (by simp) with k | k
    · have : ∃ y ∈ ys, g y = .fault := by
        rcases List.mem_cons.mp m with rfl | m
        · rw [k] at e; cases e
        · exact ⟨z, m, e⟩
      have := quant_fault (fun y m => h y (List.mem_cons_of_mem _ m)) this
      simp only [quant, k]
      cases a <;> exact this
    · simp only [quant, k]

theorem mem_rens {σ ps y} : y ∈ rens σ ps ↔ ∃ p ∈ ps, p.ren (act σ) = y := List.mem_map

theorem quant_go {σ a f g} (h : Body σ f g) : ∀ ps,
    Sim (Ren σ) (quantO.go a f ps) (quant a g (rens σ ps))
  | [] => ok_plain
  | p :: ps => by
    have k := h p
    have ks := quant_go (a := a) h ps
    unfold quantO.go
    simp only [rens, List.map_cons, quant]
    split
    · rename_i s b e
      rw [e] at k
      obtain ⟨v, k, r⟩ := k
      simp only [Ren, SV.ren, ren_bool] at r
      rw [show g (p.ren (act σ)) = _ from k, r]
      cases a <;> cases b <;> first | exact ks | exact ok_plain
    · trivial
    · rename_i e
      rw [e] at k
      rw [show g (p.ren (act σ)) = _ from k]
      rfl
    · trivial

theorem quantO_ren {σ a f g d ys} (h : Body σ f g) (c : Covers σ d ys) :
    Sim (Ren σ) (quantO a f d) (quant a g ys) := by
  unfold quantO
  split
  · cases e : asksO f d.items with
    | fault => exact absurd e asks_total
    | gap g => trivial
    | ok rs =>
      obtain ⟨l, all⟩ := asks_ren h e
      have mem : ∀ y, y ∈ ys ↔ ∃ r ∈ rs, r.1.ren (act σ) = y := fun y => by
        rw [c.1.mem_iff, mem_rens, ← l]
        simp only [List.mem_map]
        constructor
        · rintro ⟨_, ⟨r, m, rfl⟩, rfl⟩; exact ⟨r, m, rfl⟩
        · rintro ⟨r, m, rfl⟩; exact ⟨_, ⟨r, m, rfl⟩, rfl⟩
      have said : ∀ b, ∀ r : SV × Option Bool, says b r = true ↔ r.2 = some b := by
        rintro b ⟨p, _ | c⟩ <;> simp [says]
        exact eq_comm
      have failed : ∀ r : SV × Option Bool, fails r = true ↔ r.2 = none := by
        rintro ⟨p, _ | c⟩ <;> simp [fails]
      dsimp only [Res.bind]
      split
      · rename_i u
        rw [quant_all fun y at_ => ?_]
        · exact ok_plain
        · obtain ⟨r, m, rfl⟩ := (mem y).mp at_
          rw [all r m, (said a r).mp (List.all_eq_true.mp u r m)]; rfl
      · rename_i u
        split
        · rename_i w
          have w : ∀ r ∈ rs, ∃ b, r.2 = some b := fun r m => by
            cases e : r.2 with
            | some b => exact ⟨b, rfl⟩
            | none =>
              have : rs.any fails = true := List.any_eq_true.mpr ⟨r, m, (failed r).mpr e⟩
              rw [this] at w; cases w
          rw [quant_some]
          · exact ok_plain
          · intro y at_
            obtain ⟨r, m, rfl⟩ := (mem y).mp at_
            obtain ⟨b, e⟩ := w r m
            exact ⟨b, by rw [all r m, e]; rfl⟩
          · simp only [List.all_eq_true, Classical.not_forall] at u
            obtain ⟨r, m, u⟩ := u
            obtain ⟨b, e⟩ := w r m
            refine ⟨_, (mem _).mpr ⟨r, m, rfl⟩, ?_⟩
            have ne : b ≠ a := fun q => u ((said a r).mpr (q ▸ e))
            rw [all r m, e]
            cases a <;> cases b <;> first | rfl | exact absurd rfl ne
        · rename_i w
          split
          · rename_i z
            have z : ∀ r ∈ rs, r.2 = some a ∨ r.2 = none := fun r m => by
              cases e : r.2 with
              | none => exact .inr rfl
              | some b =>
                by_cases q : b = a
                · exact .inl (q ▸ rfl)
                · have : b = !a := by cases a <;> cases b <;> first | rfl | exact absurd rfl q
                  have : rs.any (says !a) = true :=
                    List.any_eq_true.mpr ⟨r, m, (said _ r).mpr (this ▸ e)⟩
                  rw [this] at z; cases z
            rw [quant_fault]
            · rfl
            · intro y at_
              obtain ⟨r, m, rfl⟩ := (mem y).mp at_
              rw [all r m]
              rcases z r m with e | e <;> rw [e]
              · exact .inl rfl
              · exact .inr rfl
            · have : rs.any fails = true := by cases q : rs.any fails <;> simp_all
              obtain ⟨r, m, e⟩ := List.any_eq_true.mp this
              exact ⟨_, (mem _).mpr ⟨r, m, rfl⟩, by rw [all r m, (failed r).mp e]; rfl⟩
          · trivial
  · rename_i free
    rw [c.2 (by simpa using free)]
    exact quant_go h _

theorem first_go {σ f g} (h : Body σ f g) : ∀ ps,
    Sim (Ren σ) (firstO.go f ps) (first g (rens σ ps))
  | [] => rfl
  | p :: ps => by
    have k := h p
    have ks := first_go h ps
    unfold firstO.go
    simp only [rens, List.map_cons, first]
    split
    · rename_i s e
      rw [e] at k
      obtain ⟨v, k, r⟩ := k
      simp only [Ren, SV.ren, ren_bool] at r
      rw [show g (p.ren (act σ)) = _ from k, r]
      exact ⟨_, rfl, rfl⟩
    · rename_i s e
      rw [e] at k
      obtain ⟨v, k, r⟩ := k
      simp only [Ren, SV.ren, ren_bool] at r
      rw [show g (p.ren (act σ)) = _ from k, r]
      exact ks
    · trivial
    · rename_i e
      rw [e] at k
      rw [show g (p.ren (act σ)) = _ from k]
      rfl
    · trivial

theorem first_none {g} : ∀ {ys}, (∀ y ∈ ys, g y = .ok (.bool false) ∨ g y = .fault) →
    first g ys = .fault
  | [], _ => rfl
  | y :: ys, h => by
    rcases h y (by simp) with k | k <;> simp only [first, k]
    exact first_none fun y m => h y (List.mem_cons_of_mem _ m)

/-- With one match and no fault the order does not matter. -/
theorem first_one {g z} : ∀ {ys}, (∀ y ∈ ys, g y = .ok (.bool true) ∧ y = z ∨ g y = .ok (.bool false)) →
    (∃ y ∈ ys, g y = .ok (.bool true)) → first g ys = .ok z
  | [], _, h => by simp at h
  | y :: ys, h, ⟨x, m, e⟩ => by
    rcases h y (by simp) with ⟨k, rfl⟩ | k
    · simp only [first, k]
    · simp only [first, k]
      refine first_one (fun y m => h y (List.mem_cons_of_mem _ m)) ?_
      rcases List.mem_cons.mp m with rfl | m
      · rw [k] at e; cases e
      · exact ⟨x, m, e⟩

theorem firstO_ren {σ f g d ys} (h : Body σ f g) (c : Covers σ d ys) :
    Sim (Ren σ) (firstO f d) (first g ys) := by
  unfold firstO
  split
  · cases e : asksO f d.items with
    | fault => exact absurd e asks_total
    | gap g => trivial
    | ok rs =>
      obtain ⟨l, all⟩ := asks_ren h e
      have mem : ∀ y, y ∈ ys → ∃ r ∈ rs, r.1.ren (act σ) = y := fun y at_ => by
        obtain ⟨p, m, rfl⟩ := mem_rens.mp (c.1.mem_iff.mp at_)
        rw [← l] at m
        obtain ⟨r, m', rfl⟩ := List.mem_map.mp m
        exact ⟨r, m', rfl⟩
      have back : ∀ r ∈ rs, r.1.ren (act σ) ∈ ys := fun r m =>
        c.1.mem_iff.mpr (mem_rens.mpr ⟨r.1, l ▸ List.mem_map.mpr ⟨r, m, rfl⟩, rfl⟩)
      dsimp only [Res.bind]
      split
      · rename_i u
        refine first_none fun y at_ => ?_
        obtain ⟨r, m, rfl⟩ := mem y at_
        rw [all r m]
        have := List.filter_eq_nil_iff.mp u r m
        obtain ⟨p, _ | _ | _⟩ := r
        · exact .inr rfl
        · exact .inl rfl
        · exact absurd rfl this
      · rename_i p o u
        split
        · trivial
        · rename_i w
          have only : ∀ r ∈ rs, says true r = true → r = (p, o) := fun r m s => by
            have : r ∈ rs.filter (says true) := List.mem_filter.mpr ⟨m, s⟩
            rw [u] at this
            exact List.mem_singleton.mp this
          have here : (p, o) ∈ rs ∧ says true (p, o) = true :=
            List.mem_filter.mp (u ▸ List.mem_singleton.mpr rfl)
          refine ⟨_, first_one (z := p.ren (act σ)) (fun y at_ => ?_) ⟨_, back _ here.1, ?_⟩, rfl⟩
          · obtain ⟨r, m, rfl⟩ := mem y at_
            have a := all r m
            have o := only r m
            obtain ⟨q, _ | _ | _⟩ := r
            · exact absurd (List.any_eq_true.mpr ⟨_, m, rfl⟩) w
            · exact .inr a
            · refine .inl ⟨a, ?_⟩
              rw [congrArg Prod.fst (o rfl)]
          · have a := all _ here.1
            have s := here.2
            obtain _ | _ | _ := o
            · cases s
            · cases s
            · exact a
      · trivial
  · rename_i free
    rw [c.2 (by simpa using free)]
    exact first_go h _

/-! ## Comprehensions -/

def listsOf (g : V → Res V) (y : V) : List V := match g y with | .ok (.list xs) => xs | _ => []

theorem gather_all {g} : ∀ {ys}, (∀ y ∈ ys, g y = .ok (.list (listsOf g y))) →
    gather g ys = .ok (ys.flatMap (listsOf g))
  | [], _ => rfl
  | y :: ys, h => by
    simp only [gather, h y (by simp), gather_all fun y m => h y (List.mem_cons_of_mem _ m),
      List.flatMap_cons]

theorem gathered_ren {σ f g} (h : Body σ f g) : ∀ {ps},
    Sim (fun qs ls => rens σ qs = ls.map V.list ∧
        (∀ y ∈ rens σ ps, g y = .ok (.list (listsOf g y))) ∧
        ls = (rens σ ps).map (listsOf g))
      (gathered f ps) ((gather g (rens σ ps)).bind fun _ => .ok ((rens σ ps).map (listsOf g)))
  | [] => ⟨_, rfl, rfl, by simp, rfl⟩
  | p :: ps => by
    have k := h p
    have ks := gathered_ren h (ps := ps)
    unfold gathered
    simp only [rens, List.map_cons, gather]
    split
    · rename_i s xs e
      rw [e] at k
      obtain ⟨v, k, r⟩ := k
      obtain ⟨zs, z⟩ := ren_list (f := act σ) (s := s) (xs := xs)
      have r : v = .list zs := r.trans z
      subst r
      have a : g (p.ren (act σ)) = .ok (.list (listsOf g (p.ren (act σ)))) := by
        simp only [listsOf, k]
      cases c : gathered f ps with
      | ok qs =>
        rw [c] at ks
        obtain ⟨ls, e', eq, all, rfl⟩ := ks
        rw [show gather g (rens σ ps) = _ from gather_all all, a]
        refine ⟨_, rfl, ?_, ?_, rfl⟩
        · simp only [List.map_cons, List.cons.injEq]
          refine ⟨?_, eq⟩
          have : listsOf g (p.ren (act σ)) = zs := by simp only [listsOf, k]
          rw [this]
          exact z
        · intro y m
          rcases List.mem_cons.mp m with rfl | m
          · exact a
          · exact all y m
      | fault =>
        rw [c] at ks
        rw [k]
        cases d : gather g (rens σ ps) with
        | fault => rfl
        | _ => rw [d] at ks; cases ks
      | gap g => trivial
    · trivial
    · rename_i e
      rw [e] at k
      rw [show g (p.ren (act σ)) = _ from k]
      rfl
    · trivial

theorem chain_ren {f} {w : Shape} : ∀ {qs : List SV} {xs : List V} {ls : List (List V)}, chain (qs.map (·.2)) = some xs →
    (∀ q ∈ qs, ∀ a, q.2 = .list a → q.ren f = .list (a.map (w.ren f))) →
    qs.map (SV.ren f) = ls.map V.list → ls.flatten = xs.map (w.ren f)
  | [], xs, ls, e, _, h => by
    cases e
    cases ls with
    | nil => rfl
    | cons => cases h
  | q :: qs, xs, ls, e, all, h => by
    cases ls with
    | nil => cases h
    | cons l ls =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨s, v⟩ := q
      cases v <;> simp only [List.map_cons, chain, reduceCtorEq] at e
      rename_i a
      obtain ⟨b, c, rfl⟩ := Option.map_eq_some_iff.mp e
      have := h.1.symm.trans (all _ (by simp) a rfl)
      cases this
      rw [List.flatten_cons, List.map_append,
        chain_ren c (fun q m => all q (List.mem_cons_of_mem _ m)) h.2]

/-- The elements of the ordinary list: the same up to order, and in the same order if `free` is false. -/
def Listed (σ : List Nat) (free : Bool) (b : Bag) (zs : List V) : Prop :=
  zs.Perm (b.2.map (b.1.ren (act σ))) ∧ (free = false → zs = b.2.map (b.1.ren (act σ)))

theorem concatAll_ren {G σ qs b} {ls : List (List V)} (i : In G σ) (h : concatAll G qs = .ok b)
    (e : rens σ qs = ls.map V.list) : ls.flatten = b.2.map (b.1.ren (act σ)) := by
  unfold concatAll at h
  split at h
  · rename_i xs u c
    cases h
    refine chain_ren c (fun q m a z => ?_) e
    rw [unite_ren i u q m, z]
    exact ren_seq (w := .plain)
  · rename_i w xs u c
    cases h
    refine chain_ren c (fun q m a z => ?_) e
    rw [unite_ren i u q m, z]
    rfl
  · cases h

theorem gatherO_ren {G σ f g d ys} (i : In G σ) (h : Body σ f g) (c : Covers σ d ys) :
    Sim (Listed σ d.free) (gatherO G f d) (gather g ys) := by
  have k := gathered_ren h (ps := d.items)
  unfold gatherO
  cases e : gathered f d.items with
  | gap g => trivial
  | fault =>
    dsimp only
    split
    · trivial
    · rename_i free
      rw [e] at k
      rw [c.2 (by simpa using free)]
      cases z : gather g (rens σ d.items) with
      | fault => rfl
      | _ => rw [z] at k; cases k
  | ok qs =>
    rw [e] at k
    obtain ⟨_, _, eq, all, rfl⟩ := k
    dsimp only
    cases z : concatAll G qs with
    | fault => unfold concatAll at z; split at z <;> cases z
    | gap g => trivial
    | ok b =>
      have flat := concatAll_ren i z eq
      rw [← List.flatMap_def] at flat
      refine ⟨_, gather_all fun y m => all y (c.1.mem_iff.mp m), ?_, fun free => ?_⟩
      · rw [← flat]; exact c.1.flatMap_right _
      · rw [← flat, c.2 free]

/-- A list whose order the reader does not use. -/
def Bagged (σ : List Nat) (b : Bag) (v : V) : Prop :=
  ∃ zs, v = .list zs ∧ zs.Perm (b.2.map (b.1.ren (act σ)))

theorem bagOf_ren {G σ p v} (i : In G σ) (r : Ren σ p v) : Sim (Bagged σ) (bagOf G p) (.ok v) := by
  subst r
  unfold bagOf
  split
  · rename_i xs
    exact ⟨_, rfl, xs, ren_plain, .of_eq (by rw [List.map_congr_left fun x _ => ren_plain, List.map_id'])⟩
  · exact ⟨_, rfl, _, rfl, .refl _⟩
  · rename_i w xs
    split
    · rename_i c
      obtain ⟨_, e, up, fx⟩ := fits_set.mp c
      cases e
      exact ⟨_, rfl, _, rfl, perm_toSet (nodup_ren i fx (ascending_nodup up))⟩
    · trivial
  · trivial

/-! ## Tables from entries -/

theorem length_insert_le {v : V} : ∀ {xs}, (insert v xs).length ≤ xs.length + 1
  | [] => Nat.le_refl _
  | w :: ws => by
    unfold insert
    split
    · exact Nat.le_refl _
    · simp
    · exact Nat.succ_le_succ (length_insert_le (xs := ws))

theorem length_toSet_le : ∀ {xs : List V}, (toSet xs).length ≤ xs.length
  | [] => Nat.le_refl _
  | _ :: xs => Nat.le_trans length_insert_le (Nat.succ_le_succ (length_toSet_le (xs := xs)))

theorem nodup_length : ∀ {xs : List V}, (toSet xs).length = xs.length → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    have ne : x ∉ xs := fun m => by
      have : toSet (x :: xs) = toSet xs := toSet_eq_iff.mpr fun v => by
        rw [List.mem_cons]; exact ⟨fun h => h.elim (· ▸ m) id, .inr⟩
      rw [this] at h
      have := length_toSet_le (xs := xs)
      simp only [List.length_cons] at h
      omega
    refine List.nodup_cons.mpr ⟨ne, nodup_length ?_⟩
    simp only [toSet, List.length_cons, length_insert fun m => ne (mem_toSet.mp m)] at h
    omega

theorem put_insert {k v : V} : ∀ {ps : List V}, (∀ p ∈ ps, ∃ a b, p = pairOf a b) → k ∉ keysOf ps →
    put k v ps = insert (pairOf k v) ps
  | [], _, _ => rfl
  | p :: ps, pairs, ne => by
    obtain ⟨c, d, rfl⟩ := pairs p (by simp)
    have rest : ∀ p ∈ ps, ∃ a b, p = pairOf a b := fun q l => pairs q (List.mem_cons_of_mem _ l)
    have ne : k ≠ c ∧ k ∉ keysOf ps := by
      have : k ∉ c :: keysOf ps := ne
      simpa using this
    rw [put_cons]
    unfold insert
    rw [cmp_pair]
    cases e : V.cmp k c with
    | lt => rfl
    | eq => exact absurd (cmp_eq.mp e) ne.1
    | gt =>
      show _ = pairOf c d :: insert (pairOf k v) ps
      rw [put_insert rest ne.2]

theorem find_absent {k : V} : ∀ {ps : List V}, (∀ p ∈ ps, ∃ a b, p = pairOf a b) → k ∉ keysOf ps →
    find k ps = none
  | [], _, _ => rfl
  | p :: ps, pairs, ne => by
    obtain ⟨c, d, rfl⟩ := pairs p (by simp)
    have rest : ∀ p ∈ ps, ∃ a b, p = pairOf a b := fun q l => pairs q (List.mem_cons_of_mem _ l)
    have ne : k ≠ c ∧ k ∉ keysOf ps := by
      have : k ∉ c :: keysOf ps := ne
      simpa using this
    rw [find_cons, ite_eq_right ne.1, find_absent rest ne.2]

theorem buildMap_set : ∀ {ps : List V}, (∀ p ∈ ps, ∃ a b, p = pairOf a b) → (keysOf ps).Nodup →
    buildMap ps = .ok (toSet ps)
  | [], _, _ => rfl
  | p :: ps, pairs, n => by
    obtain ⟨c, d, rfl⟩ := pairs p (by simp)
    have rest : ∀ p ∈ ps, ∃ a b, p = pairOf a b := fun q l => pairs q (List.mem_cons_of_mem _ l)
    have n : (c :: keysOf ps).Nodup := n
    obtain ⟨ne, n⟩ := List.nodup_cons.mp n
    have rest' : ∀ p ∈ toSet ps, ∃ a b, p = pairOf a b := fun p m => rest p (mem_toSet.mp m)
    have ne' : c ∉ keysOf (toSet ps) := fun m => by
      obtain ⟨b, m⟩ := (mem_keysOf rest').mp m
      exact ne ((mem_keysOf rest).mpr ⟨b, mem_toSet.mp m⟩)
    simp only [buildMap, pairOf, bind, buildMap_set rest n, Res.bind, find_absent rest' ne']
    show Res.ok (put c d (toSet ps)) = _
    rw [put_insert rest' ne']
    rfl

theorem entriesFit_iff {f g xs} (h : entriesFit f g xs = true) :
    (∀ p ∈ xs, ∃ a b, p = pairOf a b ∧ f a = true ∧ g b = true) ∧ (keysOf xs).Nodup := by
  simp only [entriesFit, Bool.and_eq_true, List.all_eq_true, entryFits_iff] at h
  exact ⟨h.1, nodup_length (Nat.eq_of_beq_eq_true h.2)⟩

theorem keysOf_entries {f g : V → V} : ∀ {ps : List V}, (∀ p ∈ ps, ∃ a b, p = pairOf a b) →
    keysOf (ps.map (entryWith f g)) = (keysOf ps).map f
  | [], _ => rfl
  | p :: ps, pairs => by
    obtain ⟨c, d, rfl⟩ := pairs p (by simp)
    have := keysOf_entries (f := f) (g := g) fun q l => pairs q (List.mem_cons_of_mem _ l)
    show f c :: keysOf (ps.map (entryWith f g)) = f c :: (keysOf ps).map f
    rw [this]

/-- `toMap` of a permutation of entries with different keys. -/
theorem toMap_perm {zs ps : List V} (e : zs.Perm ps) (pairs : ∀ p ∈ ps, ∃ a b, p = pairOf a b)
    (n : (keysOf ps).Nodup) : apply .toMap [.list zs] = .ok (.list (toSet ps)) := by
  have k : (keysOf zs).Perm (keysOf ps) := e.filterMap _
  show (buildMap zs).bind _ = _
  rw [buildMap_set (fun p m => pairs p (e.mem_iff.mp m)) (k.nodup_iff.mpr n)]
  exact congrArg (Res.ok ∘ V.list) (toSet_eq_iff.mpr fun _ => e.mem_iff)

theorem entriesO_ren {G σ b v} (i : In G σ) (h : Bagged σ b v) :
    Sim (Ren σ) (entriesO G b.1 b.2) (apply .toMap [v]) := by
  obtain ⟨w, xs⟩ := b
  obtain ⟨zs, rfl, e⟩ := h
  unfold entriesO
  split
  · rename_i w
    dsimp only at w
    subst w
    split
    · rename_i c
      obtain ⟨each, n⟩ := entriesFit_iff c
      have : xs.map (Shape.plain.ren (act σ)) = xs := by
        rw [List.map_congr_left fun x _ => ren_plain, List.map_id']
      rw [this] at e
      rw [toMap_perm e (fun p m => let ⟨a, b, q, _⟩ := each p m; ⟨a, b, q⟩) n]
      exact ok_plain
    · trivial
  · rename_i k v w
    dsimp only at w
    subst w
    split
    · rename_i c
      obtain ⟨each, n⟩ := entriesFit_iff c
      have pairs : ∀ p ∈ xs, ∃ a b, p = pairOf a b := fun p m => let ⟨a, b, q, _⟩ := each p m; ⟨a, b, q⟩
      have same : xs.map ((Shape.con [[k, v]]).ren (act σ)) =
          xs.map (entryWith (k.ren (act σ)) (v.ren (act σ))) :=
        List.map_congr_left fun p m => by obtain ⟨a, b, rfl⟩ := pairs p m; rfl
      rw [same] at e
      have keys : ∀ a ∈ keysOf xs, k.fits G.size a = true := fun a m => by
        obtain ⟨b, m⟩ := (mem_keysOf pairs).mp m
        obtain ⟨c, d, q, f, _⟩ := each _ m
        rw [(pair_inj.mp q).1]; exact f
      rw [toMap_perm e (entries_pairs pairs) (by rw [keysOf_entries pairs]; exact nodup_ren i keys n)]
      exact ⟨_, rfl, by simp only [Ren, SV.ren, Shape.ren, toSet_map_toSet]⟩
    · trivial
  · trivial

/-! ## Runs -/

/-- The same faults, and the renamed successors in some order. -/
def Runs (σ : List Nat) : RunO → Run → Prop
  | .done ps b, r => ∃ ws, r = .done ws b ∧ ∀ x, x ∈ ws ↔ x ∈ rens σ ps
  | .gap _, _ => True

theorem Runs.join {σ a b a' b'} (h : Runs σ a a') (k : Runs σ b b') : Runs σ (a.join b) (a'.join b') := by
  cases a with
  | gap g => trivial
  | done ps f => cases b with
    | gap g => trivial
    | done qs f' =>
      obtain ⟨ws, rfl, e⟩ := h
      obtain ⟨ws', rfl, e'⟩ := k
      exact ⟨_, rfl, fun x => by simp only [rens, List.map_append, List.mem_append, e, e']⟩

theorem runs_same {σ α} {f : α → RunO} {g : α → Run} (h : ∀ x, Runs σ (f x) (g x)) :
    ∀ xs, Runs σ (runsO f xs) (runs g xs)
  | [] => ⟨_, rfl, by simp⟩
  | x :: xs => (h x).join (runs_same h xs)

theorem runs_done {α} {g : α → Run} : ∀ {ys}, (∀ y ∈ ys, ∃ ws b, g y = .done ws b) →
    ∃ ws b, runs g ys = .done ws b ∧ (∀ x, x ∈ ws ↔ ∃ y ∈ ys, ∃ w c, g y = .done w c ∧ x ∈ w) ∧
      (b = true ↔ ∃ y ∈ ys, ∃ w, g y = .done w true)
  | [], _ => ⟨_, _, rfl, by simp, by simp⟩
  | y :: ys, h => by
    obtain ⟨w, c, e⟩ := h y (by simp)
    obtain ⟨ws, b, e', k, l⟩ := runs_done fun y m => h y (List.mem_cons_of_mem _ m)
    refine ⟨w ++ ws, c || b, by simp only [runs, e, e', Run.join], fun x => ?_, ?_⟩
    · rw [List.mem_append, k]
      constructor
      · rintro (m | ⟨y, m, r⟩)
        · exact ⟨y, by simp, w, c, e, m⟩
        · exact ⟨y, List.mem_cons_of_mem _ m, r⟩
      · rintro ⟨z, m, v, d, q, n⟩
        rcases List.mem_cons.mp m with rfl | m
        · rw [e] at q; cases q; exact .inl n
        · exact .inr ⟨z, m, v, d, q, n⟩
    · rw [Bool.or_eq_true, l]
      constructor
      · rintro (rfl | ⟨y, m, r⟩)
        · exact ⟨y, by simp, w, e⟩
        · exact ⟨y, List.mem_cons_of_mem _ m, r⟩
      · rintro ⟨z, m, v, q⟩
        rcases List.mem_cons.mp m with rfl | m
        · rw [e] at q; cases q; exact .inl rfl
        · exact .inr ⟨z, m, v, q⟩

theorem runsO_done {α} {f : α → RunO} : ∀ {ps qs b}, runsO f ps = .done qs b →
    (∀ p ∈ ps, ∃ w c, f p = .done w c) ∧ (∀ x, x ∈ qs ↔ ∃ p ∈ ps, ∃ w c, f p = .done w c ∧ x ∈ w) ∧
      (b = true ↔ ∃ p ∈ ps, ∃ w, f p = .done w true)
  | [], _, _, h => by cases h; exact ⟨by simp, by simp, by simp⟩
  | p :: ps, qs, b, h => by
    unfold runsO at h
    cases e : f p with
    | gap g => rw [e] at h; cases h
    | done w c =>
      cases e' : runsO f ps with
      | gap g => rw [e, e'] at h; cases h
      | done ws d =>
        rw [e, e'] at h
        cases h
        obtain ⟨all, k, l⟩ := runsO_done e'
        refine ⟨fun q m => ?_, fun x => ?_, ?_⟩
        · rcases List.mem_cons.mp m with rfl | m
          · exact ⟨w, c, e⟩
          · exact all q m
        · rw [List.mem_append, k]
          constructor
          · rintro (m | ⟨y, m, r⟩)
            · exact ⟨p, by simp, w, c, e, m⟩
            · exact ⟨y, List.mem_cons_of_mem _ m, r⟩
          · rintro ⟨z, m, v, d, q, n⟩
            rcases List.mem_cons.mp m with rfl | m
            · rw [e] at q; cases q; exact .inl n
            · exact .inr ⟨z, m, v, d, q, n⟩
        · rw [Bool.or_eq_true, l]
          constructor
          · rintro (rfl | ⟨y, m, r⟩)
            · exact ⟨p, by simp, w, e⟩
            · exact ⟨y, List.mem_cons_of_mem _ m, r⟩
          · rintro ⟨z, m, v, q⟩
            rcases List.mem_cons.mp m with rfl | m
            · rw [e] at q; cases q; exact .inl rfl
            · exact .inr ⟨z, m, v, q⟩

/-- One branch for each element: the order of the elements does not matter. -/
theorem runs_over {σ f g ps ys} (h : ∀ p, Runs σ (f p) (g (p.ren (act σ))))
    (e : ∀ y, y ∈ ys ↔ y ∈ rens σ ps) : Runs σ (runsO f ps) (runs g ys) := by
  cases r : runsO f ps with
  | gap g => trivial
  | done qs b =>
    obtain ⟨all, k, l⟩ := runsO_done r
    have pick : ∀ p ∈ ps, ∃ w c ws, f p = .done w c ∧ g (p.ren (act σ)) = .done ws c ∧
        ∀ x, x ∈ ws ↔ x ∈ rens σ w := fun p m => by
      obtain ⟨w, c, q⟩ := all p m
      have := h p
      rw [q] at this
      obtain ⟨ws, z, n⟩ := this
      exact ⟨w, c, ws, q, z, n⟩
    obtain ⟨ws, b', r', k', l'⟩ := runs_done (g := g) (ys := ys) fun y at_ => by
      obtain ⟨p, m, rfl⟩ := mem_rens.mp ((e y).mp at_)
      obtain ⟨_, c, ws, _, z, _⟩ := pick p m
      exact ⟨ws, c, z⟩
    have : b' = b := by
      rw [Bool.eq_iff_iff, l, l']
      constructor
      · rintro ⟨y, at_, w, q⟩
        obtain ⟨p, m, rfl⟩ := mem_rens.mp ((e y).mp at_)
        obtain ⟨v, c, _, z, z', _⟩ := pick p m
        rw [q] at z'; cases z'
        exact ⟨p, m, v, z⟩
      · rintro ⟨p, m, w, q⟩
        obtain ⟨v, c, ws, z, z', _⟩ := pick p m
        rw [q] at z; cases z
        exact ⟨_, (e _).mpr (mem_rens.mpr ⟨p, m, rfl⟩), ws, z'⟩
    subst this
    refine ⟨ws, r', fun x => ?_⟩
    rw [k', mem_rens]
    constructor
    · rintro ⟨y, at_, w, c, q, n0⟩
      obtain ⟨p, m, rfl⟩ := mem_rens.mp ((e y).mp at_)
      obtain ⟨v, c, _, z, z', t⟩ := pick p m
      rw [q] at z'; cases z'
      obtain ⟨u, n, rfl⟩ := mem_rens.mp ((t x).mp n0)
      exact ⟨u, (k u).mpr ⟨p, m, v, _, z, n⟩, rfl⟩
    · rintro ⟨u, n, rfl⟩
      obtain ⟨p, m, w, c, q, n⟩ := (k u).mp n
      obtain ⟨v, c, ws, z, z', t⟩ := pick p m
      rw [q] at z; cases z
      exact ⟨_, (e _).mpr (mem_rens.mpr ⟨p, m, rfl⟩), ws, _, z', (t _).mpr (mem_rens.mpr ⟨u, n, rfl⟩)⟩

theorem after_ren {σ α β} {T : α → β → Prop} {a : Res α} {b : Res β} {k : α → RunO} {l : β → Run}
    (h : Sim T a b) (c : ∀ x y, T x y → Runs σ (k x) (l y)) : Runs σ (.after a k) (.after b l) := by
  cases a with
  | ok x => obtain ⟨y, rfl, t⟩ := h; exact c x y t
  | fault => cases h; exact ⟨_, rfl, by simp⟩
  | gap g => trivial

theorem attemptR_ren {σ k r} : ∀ {ds}, (∀ d ∈ ds, Runs σ (k d) r) → Runs σ (attemptR k ds) r
  | [], _ => trivial
  | d :: ds, h => by
    have a := h d (by simp)
    unfold attemptR
    split
    · have b := attemptR_ren fun d m => h d (List.mem_cons_of_mem _ m)
      split
      · trivial
      · exact b
    · exact a

theorem cond_runs {σ} {r : Res SV} {r' : Res V} {y n y' n'} (h : Sim (Ren σ) r r')
    (a : Runs σ y y') (b : Runs σ n n') :
    Runs σ (onBool (bare_ r) (fun _ => y) (fun _ => n) (.done [] true) .gap)
      (onBool r' (fun _ => y') (fun _ => n') (.done [] true) .gap) :=
  onBool_rel (P := Runs σ) (yes := fun _ => y) (no := fun _ => n) (fault := .done [] true) (gap := .gap)
    (yes' := fun _ => y') (no' := fun _ => n') (fault' := .done [] true) (gap' := .gap) h a b
    ⟨_, rfl, by simp⟩ fun _ _ => trivial

/-! ## The evaluators -/

theorem storeO_ren {G σ defs t p} (i : In G σ) : Sim (Ren σ) (storeO G defs t p)
    ((natural defs typeDepth t (p.ren (act σ))).bind fun _ => .ok (p.ren (act σ))) := by
  unfold storeO
  split
  · rename_i h
    simp only [SV.ren, isPlain_eq h, ren_plain]
    cases natural defs typeDepth t p.2 with
    | ok b => exact ⟨_, rfl, by simp only [Ren, SV.ren, isPlain_eq h, ren_plain]⟩
    | fault => rfl
    | gap g => trivial
  · dsimp only
    have here := List.mem_map_of_mem (f := fun σ => natural defs typeDepth t (p.ren (act σ))) i.mem
    split
    · rename_i h
      have := List.all_eq_true.mp h _ here
      cases e : natural defs typeDepth t (p.ren (act σ)) with
      | ok b => exact ⟨_, rfl, rfl⟩
      | _ => rw [e] at this; cases this
    · split
      · rename_i h
        have := List.all_eq_true.mp h _ here
        cases e : natural defs typeDepth t (p.ren (act σ)) with
        | fault => rfl
        | _ => rw [e] at this; cases this
      · trivial

theorem frameO_ren {σ} : ∀ vs env, frame (rens σ vs) (rens σ env) = rens σ (frameO vs env)
  | [], _ => rfl
  | v :: vs, env => frameO_ren vs (v :: env)

theorem localO_ren {σ env j} : Sim (Ren σ) (localO env j) (evLocal (rens σ env) j) := by
  unfold localO evLocal
  rw [show nth (rens σ env) j = _ from nth_map _ env j]
  cases nth env j with
  | none => trivial
  | some v => exact ⟨_, rfl, rfl⟩

/-- What one fuel level must provide for the next. -/
structure Follow (σ : List Nat) (I : InterpO) (J : Interp) : Prop where
  ev : Evals σ I.ev J.ev
  bag : ∀ env e, Sim (Bagged σ) (I.bag env e) (J.ev (rens σ env) e)
  rn : ∀ env a, Runs σ (I.rn env a) (J.rn (rens σ env) a)

section
variable {G : Group} {σ : List Nat} (i : In G σ) (p : Prog) {I : InterpO} {J : Interp}
  (F : Follow σ I J)
include i F

theorem opO_ren (env o args) :
    Sim (Ren σ) (opO G I env o args) ((evals (J.ev (rens σ env)) args).bind (apply o)) := by
  have general : Sim (Ren σ) ((evalsO (I.ev env) args).bind (applyO G o))
      ((evals (J.ev (rens σ env)) args).bind (apply o)) :=
    (evalsO_ren (F.ev env) args).bind fun ps vs e => e ▸ applyO_ren o i ps
  have one : ∀ e, (evals (J.ev (rens σ env)) [e]).bind (apply o) =
      (J.ev (rens σ env) e).bind fun v => apply o [v] := fun e => by
    unfold evals evals
    cases J.ev (rens σ env) e <;> rfl
  unfold opO
  split
  · rename_i e
    rw [one]
    refine (F.bag env e).bind fun b v h => ?_
    obtain ⟨w, xs⟩ := b
    obtain ⟨zs, rfl, q⟩ := h
    refine ⟨_, rfl, ?_⟩
    simp only [Ren, SV.ren, ren_mkSet, V.list.injEq]
    exact toSet_eq_iff.mpr fun _ => q.mem_iff
  · rename_i e
    rw [one]
    exact (F.bag env e).bind fun b v h => entriesO_ren i h
  · exact general

omit i in
theorem body_ren (env b) : Body σ (fun v => I.ev (v :: env) b) (fun v => J.ev (v :: rens σ env) b) :=
  fun q => F.ev (q :: env) b

theorem domain_ren {α β} {T : α → β → Prop} {k : Dom → Res α} {l : List V → Res β}
    {keep : Dom → Bool} (env d) (h : ∀ d ys, keep d = true → Covers σ d ys → Sim T (k d) (l ys)) :
    Sim T ((I.ev env d).bind fun s => attempt k ((domsO G s).filter keep))
      ((elements (J.ev (rens σ env) d)).bind l) := by
  have k := F.ev env d
  cases e : I.ev env d with
  | ok s =>
    rw [e] at k
    obtain ⟨v, e', r⟩ := k
    rw [e', show v = _ from r]
    exact over_domain i h
  | fault => rw [e] at k; rw [show J.ev (rens σ env) d = .fault from k]; rfl
  | gap g => trivial

theorem domain_all {α β} {T : α → β → Prop} {k : Dom → Res α} {l : List V → Res β}
    (env d) (h : ∀ d ys, Covers σ d ys → Sim T (k d) (l ys)) :
    Sim T ((I.ev env d).bind fun s => attempt k (domsO G s))
      ((elements (J.ev (rens σ env) d)).bind l) := by
  have := domain_ren (keep := fun _ => true) i F env d fun d ys _ c => h d ys c
  have all : ∀ ds : List Dom, ds.filter (fun _ => true) = ds := fun ds =>
    List.filter_eq_self.mpr fun _ _ => rfl
  simpa only [all] using this

theorem evalStep_ren (env e) : Sim (Ren σ) (evalStepO G p I env e) (evalStep p J (rens σ env) e) := by
  cases e with
  | lit v => exact ok_plain
  | var j => exact localO_ren
  | op o args => exact opO_ren i F env o args
  | con j args => exact (evalsO_ren (F.ev env) args).map fun ps vs e => by rw [e]; exact conO_ren.symm
  | list args => exact (evalsO_ren (F.ev env) args).bind fun ps vs e => e ▸ listO_ren i
  | ite c t e => exact cond_ren (F.ev env c) (F.ev env t) (F.ev env e)
  | let_ a b => exact (F.ev env a).bind fun q v e => e ▸ F.ev (q :: env) b
  | call f args =>
    refine (evalsO_ren (F.ev env) args).bind fun ps vs e => ?_
    subst e
    cases nth p.funcs f with
    | none => trivial
    | some b => dsimp only; rw [show frame (rens σ ps) [] = _ from frameO_ren ps []]; exact F.ev _ b
  | all d b => exact domain_all i F env d fun d ys c => quantO_ren (body_ren F env b) c
  | exists_ d b => exact domain_all i F env d fun d ys c => quantO_ren (body_ren F env b) c
  | choose d b => exact domain_all i F env d fun d ys c => firstO_ren (body_ren F env b) c
  | collect d b =>
    have k := domain_ren (keep := orderedOnly) (T := Listed σ false) i F env d fun d ys o c => by
      have := gatherO_ren i (body_ren F env b) c
      rwa [show d.free = false by simpa [orderedOnly] using o] at this
    have := k.map (S := Ren σ) (k := fun (w, xs) => (mkSeq w, .list xs)) (l := V.list) fun b zs h => by
      simp only [Ren, SV.ren, ren_seq, h.2 rfl]
    simp only [evalStepO, evalStep, evCollect]
    cases a : I.ev env d <;> rw [a] at this <;>
      cases a' : elements (J.ev (rens σ env) d) <;> rw [a'] at this <;> exact this
  | match_ e arms =>
    refine (F.ev env e).bind fun q v r => ?_
    subst r
    refine (selectO_ren i F.ev q env arms).bind fun o o' r => ?_
    rw [r]
    cases o with
    | none => trivial
    | some a => exact F.ev a.1 a.2
  | store t e => exact (F.ev env e).bind fun q v r => r ▸ storeO_ren i
  | enabled a =>
    have k := F.rn env a
    simp only [evalStepO, evalStep]
    cases e : I.rn env a with
    | gap g => trivial
    | done ps b =>
      rw [e] at k
      obtain ⟨ws, r, m⟩ := k
      rw [r]
      cases b with
      | true => trivial
      | false =>
        have : ws.isEmpty = ps.isEmpty := isEmpty_congr (by
          simp only [List.eq_nil_iff_forall_not_mem, m, mem_rens]
          exact ⟨fun h p l => h _ ⟨p, l, rfl⟩, fun h _ ⟨p, l, _⟩ => h p l⟩)
        simp only [enabledO, evEnabled, this]
        exact ok_plain
  | unused => trivial

theorem bagStep_ren (env e) : Sim (Bagged σ) (bagStepO G p I env e) (evalStep p J (rens σ env) e) := by
  unfold bagStepO
  split
  · rename_i d b
    have k := domain_all (T := Bagged σ) (l := fun vs => (gather (fun v => J.ev (v :: rens σ env) b) vs).bind
      fun xs => .ok (.list xs)) i F env d fun d ys c => by
        have := gatherO_ren i (body_ren F env b) c
        have := this.map (S := Bagged σ) (k := id) (l := V.list) fun b zs h => ⟨zs, rfl, h.1⟩
        show Sim _ (gatherO G (fun v => I.ev (v :: env) b) d) _
        cases a : gatherO G (fun v => I.ev (v :: env) b) d <;> rw [a] at this <;> exact this
    exact k
  · have := (evalStep_ren i p F env e).bind (k := bagOf G) (l := .ok) fun q v r => bagOf_ren i r
    cases a : evalStep p J (rens σ env) e <;> rw [a] at this <;> exact this

theorem runStep_ren (env a) : Runs σ (runStepO G p I env a) (runStep p J (rens σ env) a) := by
  have stop : ∀ b, Runs σ (.done [] b) (.done [] b) := fun b => ⟨_, rfl, by simp⟩
  cases a with
  | ret e => exact after_ren (F.ev env e) fun q v r => ⟨_, rfl, by rw [r]; simp [rens]⟩
  | require c a => exact cond_runs (F.ev env c) (F.rn env a) (stop _)
  | let_ e a => exact after_ren (F.ev env e) fun q v r => r ▸ F.rn (q :: env) a
  | ite c t e => exact cond_runs (F.ev env c) (F.rn env t) (F.rn env e)
  | any d a =>
    have k := F.ev env d
    simp only [runStepO, runStep]
    cases e : I.ev env d with
    | gap g => trivial
    | fault => rw [e] at k; rw [show J.ev (rens σ env) d = .fault from k]; exact stop _
    | ok s =>
      rw [e] at k
      obtain ⟨v, e', r⟩ := k
      rw [e', show v = _ from r]
      refine attemptR_ren fun d m => ?_
      obtain ⟨ys, e, c⟩ := domsO_ren i s d m
      rw [e]
      exact runs_over (fun q => F.rn (q :: env) a) fun y => c.1.mem_iff
  | arms as => exact runs_same (F.rn env) as
  | call f args =>
    refine after_ren (evalsO_ren (F.ev env) args) fun ps vs e => ?_
    subst e
    cases nth p.acts f with
    | none => trivial
    | some b => dsimp only; rw [show frame (rens σ ps) [] = _ from frameO_ren ps []]; exact F.rn _ b
  | bind a b =>
    have k := F.rn env a
    simp only [runStepO, runStep]
    cases e : I.rn env a with
    | gap g => trivial
    | done ps f =>
      rw [e] at k
      obtain ⟨ws, r, m⟩ := k
      rw [r]
      exact (stop f).join (runs_over (fun q => F.rn (q :: env) b) m)
  | match_ part e arms =>
    refine after_ren (F.ev env e) fun q v r => ?_
    subst r
    refine after_ren (selectO_ren i F.ev q env arms) fun o o' r => ?_
    rw [r]
    cases o with
    | none => cases part <;> first | trivial | exact stop _
    | some a => exact F.rn a.1 a.2
  | unused => trivial

end

/-- **Transport.** At every fuel, for expressions, lists read without their order, and actions. -/
theorem interp_ren {G σ} (i : In G σ) (p : Prog) : ∀ n, Follow σ (interpO G p n) (interp p n)
  | 0 => ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
  | n + 1 =>
    have F := interp_ren i p n
    ⟨evalStep_ren i p F, bagStep_ren i p F, runStep_ren i p F⟩

end F0.V11
