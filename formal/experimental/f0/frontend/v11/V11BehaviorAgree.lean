import V11Behavior

/-!
# Where the two older readers have an answer, it is this one

- What `V11FairRefine` reads, `V11Behavior` reads as the same expansion, table and all (`reading_plain`). So a fair
  request that it judges holds there exactly if it holds here (`agreeF`).
- What `V11Temporal` reads is read here as the same clauses, on a longer table and with a few calls more around each
  action. The evaluator is monotone in its table and its fuel (`interp_below`), so both give the same as long as the
  action needs none of the last three of its steps (`Fairness.Settled`). With that at every reachable state, a
  property holds there exactly if it holds here, and fails there exactly if it fails here (`agreeT`).

No claim depends on this file.
-/

namespace F0.V11
open Surface SourceSem Frontend Loading
open F0.Canonical (Coverage)

/-! ## Clauses without a view -/

def Family.unviewed (f : Family) : Watched := ⟨f, none⟩

theorem watched_plain {env state} : ∀ {n d owner ls names ds e fs},
    families env state n d owner ls names ds e = .ok fs →
    watchedIn env state n d owner ls names ds e = .ok (fs.map Family.unviewed)
  | 0, _, _, _, _, _, _, _, h => by cases h
  | n + 1, d, owner, ls, names, ds, .mk k s, fs, h => by
    unfold families at h
    unfold watchedIn
    split at h
    · cases h
    rename_i few
    rw [ite_eq_right few]
    split at h
    · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
      split at h <;> try contradiction
      rename_i fss all
      cases h
      rw [mapM_map (h := List.map Family.unviewed) (fun x _ y e => watched_plain e) all]
      simp only [List.map_flatten]
    · simp only [Bind.bind, Except.bind] at h ⊢
      rename_i bs e s'
      cases doms : domainsOf { env with owner } ls bs with
      | error w => rw [doms] at h; cases h
      | ok r =>
        simp only [doms] at h ⊢
        exact watched_plain h
    · split at h <;> try contradiction
      rename_i o e at_
      simp only [at_]
      exact watched_plain h
    · rename_i p s' args
      dsimp only at h ⊢
      split at h
      · rename_i f a segs
        simp only [segs, clauseArgs, Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
        split at h
        · rename_i weak
          split at h <;> try contradiction
          rename_i b body
          cases h
          simp only [weak, ite_true]
          rfl
        · rename_i weak
          split at h
          · rename_i strong
            split at h <;> try contradiction
            rename_i b body
            cases h
            simp only [weak, strong, ite_true]
            rfl
          · cases h
      · split at h <;> try contradiction
        rename_i o e at_
        simp only [clauseArgs, at_]
        split <;> first | exact watched_plain h | simp_all
      · cases h
    · cases h

theorem closedFrom_plain : ∀ {fs : List Family} {g}, closedFrom g (fs.map Family.unviewed) = fs
  | [], _ => rfl
  | f :: fs, _ => congrArg (f :: ·) (closedFrom_plain (fs := fs))

theorem viewsOf_plain {fs : List Family} : viewsOf (fs.map Family.unviewed) = [] := by
  simp [viewsOf, Family.unviewed]

theorem roots_plain : ∀ {fs : List Family}, (fs.map Family.unviewed).flatMap Watched.roots = fs.flatMap Family.roots
  | [] => rfl
  | f :: fs => by
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, roots_plain (fs := fs)]
    simp [Watched.roots, Family.unviewed]

theorem watchingAt_plain {position} {fs : List Family} : watchingAt position (fs.map Family.unviewed) = [] := by
  unfold watchingAt
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  rintro ⟨w, i⟩ h
  have := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp h)
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp this
  simp [Family.unviewed]

/-- **The expansion of `V11FairRefine` is this one**, without a view. -/
theorem reading_plain {env defs state set x} (h : expansionOf env defs state set = .ok x) :
    readingOf env defs state set = .ok ⟨x, []⟩ := by
  unfold expansionOf at h
  unfold readingOf
  split at h
  · cases h
    rfl
  · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
    split at h <;> try contradiction
    rename_i fs read
    split at h <;> try contradiction
    rename_i t linked
    split at h <;> try contradiction
    rename_i is all
    cases h
    have table : viewTable t defs (fs.map Family.unviewed) = { t with defs } := by
      simp only [viewTable, viewsOf_plain, List.append_nil]
    simp only [watched_plain read, roots_plain, linked, table, closedFrom_plain, all, watchingAt_plain]

/-! ## Fair requests -/

theorem goalOf_plain {env defs owner q f} (h : fairOf env defs owner q = .ok f) :
    goalOf env defs owner q = .ok ⟨f, []⟩ := by
  unfold fairOf at h
  unfold goalOf
  split at h <;> try contradiction
  rename_i points
  split at h <;> try contradiction
  rename_i p linked
  split at h <;> try contradiction
  rename_i x goals
  cases h
  simp only [points, linked, reading_plain goals]

theorem FairContext.holds_congr {c d : FairContext} {f} (base : c.base = d.base) (model : c.model = d.model) :
    c.Holds f ↔ d.Holds f := by
  cases c
  cases d
  cases base
  cases model
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

theorem holds_model {b : BehaviorContext} {c : FairContext} {f} (base : b.refined = c.base)
    (model : b.model = ⟨c.model, []⟩) : b.fair.Holds f ↔ c.Holds f :=
  FairContext.holds_congr base (congrArg Reading.expansion model)

theorem readB_of {g m r b} (older : readR g m .finite = .ok r) (all : behaviors g m = .ok b) :
    readB g m = .ok ⟨r, b.model, b.answers.map (·.brief), b.answers.filterMap (·.judged), b.dues.map (·.brief),
      b.dues.filterMap (·.runs), b.dues.filterMap (·.goal)⟩ := by
  simp only [readB, older, all]

theorem behaviors_plain {g m plan fs qs x rs} (p : prepare g m = .ok (plan, fs)) (asks : queries plan = .ok qs)
    (all : rows g m = .ok (x, rs)) (some_ : ∃ r ∈ rs, r.fair.isSome) :
    ∃ b, behaviors g m = .ok b ∧ b.model = ⟨x, []⟩ ∧
        ∀ r ∈ rs, ∀ f, r.fair = some f → ∃ d ∈ b.dues, d.goal = some ⟨f, []⟩ := by
  have shutOff : ∀ {w : Owed} {xs : List (Obligation × Option Refined)}, rs = xs.map (rowWith (shut w)) → False := by
    rintro w xs rfl
    obtain ⟨r, hr, yes⟩ := some_
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr
    unfold rowWith at yes
    split at yes <;> cases yes
  unfold rows at all
  split at all <;> try contradiction
  rename_i xs placed
  split at all
  · cases all
    exact (shutOff rfl).elim
  rename_i needs
  rw [p] at all
  dsimp only at all
  split at all <;> try contradiction
  rename_i fair symmetry fairly symmetric
  split at all
  · cases all
    exact (shutOff rfl).elim
  rename_i free
  split at all
  · cases all
    exact (shutOff rfl).elim
  rename_i whole
  split at all <;> try contradiction
  rename_i env defs owner s
  split at all <;> try contradiction
  rename_i state place
  split at all
  · cases all
    exact (shutOff rfl).elim
  rename_i x' model
  cases all
  refine ⟨⟨⟨x, []⟩, qs.map (answerB plan m env defs state (expandQueries env defs state fair qs)), xs.map (dueWith (judgedDue env defs owner))⟩, ?_, rfl, ?_⟩
  · unfold behaviors
    simp only [placed, p, asks, fairly, symmetric, s, place, reading_plain model]
    rw [ite_eq_right (by simp only [needs]; simp), ite_eq_right free, ite_eq_right whole]
  · intro r hr f e
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    refine ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
    unfold rowWith at e
    unfold dueWith
    split at e
    · rename_i fair
      rw [ite_eq_left fair]
      unfold judgedRow at e
      unfold judgedDue
      split at e
      · cases e
      · rename_i f' runs
        simp only [goalOf_plain runs]
        split at e
        · rename_i full
          cases e
          rw [ite_eq_left full]
        · cases e
    · cases e

/-- **Agreement with `V11FairRefine`.** A fair request that is judged there is judged here, under the same expansion
of the model, and holds there exactly if it holds here. One that fails here fails there. -/
theorem agreeF {g m c plan fs qs} (p : prepare g m = .ok (plan, fs)) (asks : queries plan = .ok qs)
    (h : readF g m = .ok c) (some_ : c.judged ≠ []) :
    ∃ b, readB g m = .ok b ∧ b.refined = c.base ∧ b.model = ⟨c.model, []⟩ ∧
      (∀ f ∈ c.judged, Goal.mk f [] ∈ b.goals) ∧ ∀ scope,
        ∀ ks, (∀ k ∈ ks, k ∈ c.selected) → (SafeB g m scope [] ks ↔ SafeF g m scope ks) := by
  obtain ⟨base, rs, all, _, _, judged⟩ := readF_parts h
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ some_
  obtain ⟨r, hr, fair⟩ := List.mem_filterMap.mp (judged ▸ hf)
  obtain ⟨b, read, model, dues⟩ := behaviors_plain p asks all ⟨r, hr, by rw [fair]; rfl⟩
  have whole := readB_of base read
  have goals : ∀ f ∈ c.judged, Goal.mk f [] ∈ b.dues.filterMap (·.goal) := by
    intro f hf
    obtain ⟨r, hr, fair⟩ := List.mem_filterMap.mp (judged ▸ hf)
    obtain ⟨d, hd, e⟩ := dues r hr f fair
    exact List.mem_filterMap.mpr ⟨d, hd, e⟩
  refine ⟨_, whole, rfl, model, goals, fun scope ks sel => ⟨?_, ?_⟩⟩
  · rintro ⟨d, hd, safe, _, holds⟩
    cases Except.ok.inj (whole.symm.trans hd.1)
    refine ⟨c, ⟨h, hd.2⟩, safe, fun k hk => ?_⟩
    obtain ⟨_, _, _, _, picked, _⟩ := attachedF p h
    obtain ⟨f, hf, place⟩ := List.mem_map.mp (picked ▸ sel k hk)
    obtain ⟨e, he, place', h'⟩ := holds k hk
    cases (uniqueB whole).2 e he _ (goals f hf) (place'.trans place.symm)
    exact ⟨f, hf, place, (holds_model rfl model).mp h'⟩
  · rintro ⟨d, hd, safe, holds⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    refine ⟨_, ⟨whole, hd.2⟩, safe, by simp, fun k hk => ?_⟩
    obtain ⟨f, hf, place, h'⟩ := holds k hk
    exact ⟨_, goals f hf, place, (holds_model rfl model).mpr h'⟩

/-! ## The evaluator is monotone

A gap is below everything, and everything else only below itself. More fuel and a longer table never change an
answer that is there. -/

def BelowR {α} (a b : Res α) : Prop := (∃ g, a = .gap g) ∨ a = b
def BelowN (a b : Run) : Prop := (∃ g, a = .gap g) ∨ a = b

theorem BelowR.refl {α} {a : Res α} : BelowR a a := .inr rfl
theorem BelowN.refl {a : Run} : BelowN a a := .inr rfl

theorem BelowR.bind {α β} {a b : Res α} {f g : α → Res β} (h : BelowR a b) (k : ∀ v, BelowR (f v) (g v)) :
    BelowR (a.bind f) (b.bind g) := by
  rcases h with ⟨e, rfl⟩ | rfl
  · exact .inl ⟨e, rfl⟩
  · cases a with
    | ok v => exact k v
    | fault => exact .refl
    | gap e => exact .refl

theorem BelowR.after {α} {a b : Res α} {f g : α → Run} (h : BelowR a b) (k : ∀ v, BelowN (f v) (g v)) :
    BelowN (Run.after a f) (Run.after b g) := by
  rcases h with ⟨e, rfl⟩ | rfl
  · exact .inl ⟨e, rfl⟩
  · cases a with
    | ok v => exact k v
    | fault => exact .refl
    | gap e => exact .refl

theorem evals_below {f g : Core → Res V} (h : ∀ e, BelowR (f e) (g e)) : ∀ es, BelowR (evals f es) (evals g es)
  | [] => .refl
  | e :: es => by
    unfold evals
    rcases h e with ⟨x, one⟩ | one
    · rw [one]; exact .inl ⟨x, rfl⟩
    rw [one]
    cases g e <;> try exact .refl
    rcases evals_below h es with ⟨x, more⟩ | more
    · rw [more]; exact .inl ⟨x, rfl⟩
    · rw [more]; exact .refl

theorem quant_below {all} {f g : V → Res V} (h : ∀ e, BelowR (f e) (g e)) :
    ∀ es, BelowR (quant all f es) (quant all g es)
  | [] => .refl
  | e :: es => by
    unfold quant
    rcases h e with ⟨x, one⟩ | one
    · rw [one]; exact .inl ⟨x, rfl⟩
    rw [one]
    have more := quant_below (all := all) h es
    split <;> try exact .refl
    split <;> first | exact more | exact .refl

theorem first_below {f g : V → Res V} (h : ∀ e, BelowR (f e) (g e)) : ∀ es, BelowR (first f es) (first g es)
  | [] => .refl
  | e :: es => by
    unfold first
    rcases h e with ⟨x, one⟩ | one
    · rw [one]; exact .inl ⟨x, rfl⟩
    rw [one]
    have more := first_below h es
    split <;> first | exact more | exact .refl

theorem gather_below {f g : V → Res V} (h : ∀ e, BelowR (f e) (g e)) : ∀ es, BelowR (gather f es) (gather g es)
  | [] => .refl
  | e :: es => by
    unfold gather
    rcases h e with ⟨x, one⟩ | one
    · rw [one]; exact .inl ⟨x, rfl⟩
    rw [one]
    split <;> try exact .refl
    rcases gather_below h es with ⟨x, more⟩ | more
    · rw [more]; exact .inl ⟨x, rfl⟩
    · rw [more]; exact .refl

theorem select_below {β} {f g : List V → Core → Res V} (h : ∀ env e, BelowR (f env e) (g env e)) {v env} :
    ∀ arms : List (Pat × Option Core × β), BelowR (select f v env arms) (select g v env arms)
  | [] => .refl
  | (p, c, b) :: rest => by
    unfold select
    have more := select_below h (v := v) (env := env) rest
    split
    · exact more
    · rename_i env' _
      split
      · exact .refl
      · rename_i c
        rcases h env' c with ⟨x, one⟩ | one
        · rw [one]; exact .inl ⟨x, rfl⟩
        rw [one]
        split <;> first | exact more | exact .refl

theorem elements_below {a b : Res V} (h : BelowR a b) : BelowR (elements a) (elements b) := by
  rcases h with ⟨e, rfl⟩ | rfl
  · exact .inl ⟨e, rfl⟩
  · exact .refl

theorem join_below {a b c d : Run} (h : BelowN a b) (k : BelowN c d) : BelowN (a.join c) (b.join d) := by
  rcases h with ⟨e, rfl⟩ | rfl
  · exact .inl ⟨e, rfl⟩
  rcases k with ⟨e, rfl⟩ | rfl
  · cases a <;> exact .inl ⟨_, rfl⟩
  · exact .refl

theorem runs_below {α} {f g : α → Run} (h : ∀ e, BelowN (f e) (g e)) : ∀ es, BelowN (runs f es) (runs g es)
  | [] => .refl
  | e :: es => join_below (h e) (runs_below h es)

theorem onBool_below {r s : Res V} {y y' n n' : Unit → Run} (h : BelowR r s) (yes : BelowN (y ()) (y' ()))
    (no : BelowN (n ()) (n' ())) :
    BelowN (onBool r y n (.done [] true) .gap) (onBool s y' n' (.done [] true) .gap) := by
  rcases h with ⟨e, rfl⟩ | rfl
  · exact .inl ⟨e, rfl⟩
  · unfold onBool
    split <;> first | exact yes | exact no | exact .refl

theorem onBool_belowR {r s : Res V} {y y' n n' : Unit → Res V} (h : BelowR r s) (yes : BelowR (y ()) (y' ()))
    (no : BelowR (n ()) (n' ())) : BelowR (onBool r y n .fault .gap) (onBool s y' n' .fault .gap) := by
  rcases h with ⟨e, rfl⟩ | rfl
  · exact .inl ⟨e, rfl⟩
  · unfold onBool
    split <;> first | exact yes | exact no | exact .refl

/-- `q` has the functions and the actions of `p` at the same places, and maybe more. -/
structure Prog.Longer (p q : Prog) : Prop where
  funcs : ∀ {i b}, nth p.funcs i = some b → nth q.funcs i = some b
  acts : ∀ {i b}, nth p.acts i = some b → nth q.acts i = some b
  defs : p.defs = q.defs

structure Interp.Below (I J : Interp) : Prop where
  ev : ∀ env e, BelowR (I.ev env e) (J.ev env e)
  rn : ∀ env a, BelowN (I.rn env a) (J.rn env a)

theorem evalStep_below {p q : Prog} {I J : Interp} (l : p.Longer q) (h : I.Below J) (env) :
    ∀ e, BelowR (evalStep p I env e) (evalStep q J env e)
  | .lit _ | .var _ | .unused => .refl
  | .op _ args | .con _ args | .list args => (evals_below (h.ev env) args).bind fun _ => .refl
  | .ite c t e => onBool_belowR (y := fun _ => I.ev env t) (y' := fun _ => J.ev env t) (n := fun _ => I.ev env e)
    (n' := fun _ => J.ev env e) (h.ev env c) (h.ev env t) (h.ev env e)
  | .let_ a b => (h.ev env a).bind fun v => h.ev _ b
  | .call f args => (evals_below (h.ev env) args).bind fun vs => by
    cases at_ : nth p.funcs f with
    | none => exact .inl ⟨_, rfl⟩
    | some b => simp only [l.funcs at_]; exact h.ev _ b
  | .all d b | .exists_ d b => (elements_below (h.ev env d)).bind fun vs => quant_below (fun v => h.ev _ b) vs
  | .choose d b => (elements_below (h.ev env d)).bind fun vs => first_below (fun v => h.ev _ b) vs
  | .collect d b => (elements_below (h.ev env d)).bind fun vs =>
    (gather_below (fun v => h.ev _ b) vs).bind fun _ => .refl
  | .match_ e arms => (h.ev env e).bind fun v => (select_below h.ev arms).bind fun
    | some (env', b) => h.ev env' b
    | none => .refl
  | .store t e => (h.ev env e).bind fun v => by rw [l.defs]; exact .refl
  | .enabled a => by
    show BelowR (evEnabled (I.rn env a)) (evEnabled (J.rn env a))
    rcases h.rn env a with ⟨e, one⟩ | one
    · rw [one]; exact .inl ⟨e, rfl⟩
    · rw [one]; exact .refl

theorem runStep_below {p q : Prog} {I J : Interp} (l : p.Longer q) (h : I.Below J) (env) :
    ∀ a, BelowN (runStep p I env a) (runStep q J env a)
  | .unused => .refl
  | .ret e => (h.ev env e).after fun _ => .refl
  | .require c a => onBool_below (y := fun _ => I.rn env a) (y' := fun _ => J.rn env a) (n := fun _ => .done [] false)
    (n' := fun _ => .done [] false) (h.ev env c) (h.rn env a) .refl
  | .let_ e a => (h.ev env e).after fun _ => h.rn _ a
  | .ite c t e => onBool_below (y := fun _ => I.rn env t) (y' := fun _ => J.rn env t) (n := fun _ => I.rn env e)
    (n' := fun _ => J.rn env e) (h.ev env c) (h.rn env t) (h.rn env e)
  | .any d a => (elements_below (h.ev env d)).after fun vs => runs_below (fun _ => h.rn _ a) vs
  | .arms as => runs_below (h.rn env) as
  | .call f args => (evals_below (h.ev env) args).after fun vs => by
    cases at_ : nth p.acts f with
    | none => exact .inl ⟨_, rfl⟩
    | some b => simp only [l.acts at_]; exact h.rn _ b
  | .bind a b => by
    show BelowN (rnBind I.rn env b (I.rn env a)) (rnBind J.rn env b (J.rn env a))
    rcases h.rn env a with ⟨e, one⟩ | one
    · rw [one]; exact .inl ⟨e, rfl⟩
    rw [one]
    cases J.rn env a with
    | gap e => exact .refl
    | done ws f => exact join_below .refl (runs_below (fun _ => h.rn _ b) ws)
  | .match_ part e arms => (h.ev env e).after fun v => (select_below h.ev arms).after fun
    | some (env', b) => h.rn env' b
    | none => .refl

/-- **More fuel and a longer table change no answer.** -/
theorem interp_below {p q : Prog} (l : p.Longer q) : ∀ {n m}, n ≤ m → (interp p n).Below (interp q m)
  | 0, _, _ => ⟨fun _ _ => .inl ⟨_, rfl⟩, fun _ _ => .inl ⟨_, rfl⟩⟩
  | _ + 1, _ + 1, le =>
    have ih := interp_below l (Nat.le_of_succ_le_succ le)
    ⟨fun env e => evalStep_below l ih env e, fun env a => runStep_below l ih env a⟩

/-! ## Properties -/

/-- What an action gives with three steps less than the older reader has. -/
def Fairness.early (f : Fairness) (k : Clause) (v : V) : Res (List V) := match nth f.table.acts k.act with
  | some b => (run f.table (budget - 3) [v] b).whole
  | .none => .gap (.frame "action")

/-- Every action of the fairness has its answer at `v` three steps before the budget ends. -/
def Fairness.Settled (f : Fairness) (v : V) : Prop := ∀ k ∈ f.clauses, ∀ g, f.early k v ≠ .gap g

def Fairness.settled (f : Fairness) (v : V) : Bool :=
  f.clauses.all fun k => match f.early k v with | .gap _ => false | _ => true

theorem Fairness.settled_iff {f : Fairness} {v} : f.settled v = true ↔ f.Settled v := by
  simp only [Fairness.settled, List.all_eq_true, Fairness.Settled]
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  cases f.early k v <;> simp

/-- The two say the same of every state where the older one is settled, clause for clause. -/
structure SameFair (x f : Fairness) : Prop where
  size : x.clauses.length = f.clauses.length
  each : ∀ {i : Nat} {a b}, x.clauses[i]? = some a → f.clauses[i]? = some b → a.strong = b.strong ∧
    ∀ v, f.Settled v → x.changes a v = f.changes b v

theorem SameFair.answers {x f : Fairness} (h : SameFair x f) {v} (s : f.Settled v) : x.Answers v ↔ f.Answers v := by
  constructor
  · intro a k hk
    obtain ⟨i, at_⟩ := List.getElem?_of_mem hk
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp at_
    have at' := List.getElem?_eq_getElem (h.size ▸ lt : i < x.clauses.length)
    rw [← (h.each at' at_).2 v s]
    exact a _ (List.mem_of_getElem? at')
  · intro a k hk
    obtain ⟨i, at_⟩ := List.getElem?_of_mem hk
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp at_
    have at' := List.getElem?_eq_getElem (h.size ▸ lt : i < f.clauses.length)
    rw [(h.each at_ at').2 v s]
    exact a _ (List.mem_of_getElem? at')

theorem keepsBy_congr {strong} {a b : V → Res (List V)} {σ : Nat → V} (h : ∀ n, a (σ n) = b (σ n)) :
    KeepsBy strong a σ ↔ KeepsBy strong b σ := by
  unfold KeepsBy
  simp only [h]

theorem SameFair.fair {x f : Fairness} (h : SameFair x f) {σ : Nat → V} (s : ∀ n, f.Settled (σ n)) :
    x.Fair σ ↔ f.Fair σ := by
  constructor
  · intro a k hk
    obtain ⟨i, at_⟩ := List.getElem?_of_mem hk
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp at_
    have at' := List.getElem?_eq_getElem (h.size ▸ lt : i < x.clauses.length)
    obtain ⟨strong, same⟩ := h.each at' at_
    have := Fairness.keeps_by.mp (a _ (List.mem_of_getElem? at'))
    rw [strong] at this
    exact Fairness.keeps_by.mpr ((keepsBy_congr fun n => same _ (s n)).mp this)
  · intro a k hk
    obtain ⟨i, at_⟩ := List.getElem?_of_mem hk
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp at_
    have at' := List.getElem?_eq_getElem (h.size ▸ lt : i < f.clauses.length)
    obtain ⟨strong, same⟩ := h.each at_ at'
    have := Fairness.keeps_by.mp (a _ (List.mem_of_getElem? at'))
    refine Fairness.keeps_by.mpr ?_
    rw [strong]
    exact (keepsBy_congr fun n => same _ (s n)).mpr this

def plainFrom (position : Nat) : Nat → List Clause → List Instance
  | _, [] => []
  | i, k :: ks => ⟨⟨position, i⟩, k.strong, [], []⟩ :: plainFrom position (i + 1) ks

theorem instancesFrom_plain {t position} : ∀ {ks : List Clause} {i},
    instancesFrom t position i (ks.map Clause.family) = .ok (plainFrom position i ks)
  | [], _ => rfl
  | k :: ks, i => by
    unfold instancesFrom
    rw [List.map_cons]
    dsimp only
    rw [show expand t (Clause.family k).domains [] = .ok [[]] from rfl]
    dsimp only
    rw [instancesFrom_plain (ks := ks)]
    rfl

theorem plainFrom_at {position} : ∀ {ks : List Clause} {i j : Nat} {x}, (plainFrom position i ks)[j]? = some x →
    ∃ k, ks[j]? = some k ∧ x = ⟨⟨position, i + j⟩, k.strong, [], []⟩
  | [], _, _, _, h => by simp [plainFrom] at h
  | k :: ks, i, 0, x, h => by cases h; exact ⟨k, rfl, rfl⟩
  | k :: ks, i, j + 1, x, h => by
    obtain ⟨k', at_, e⟩ := plainFrom_at (ks := ks) (i := i + 1) (j := j) h
    exact ⟨k', at_, by rw [e, Nat.add_assoc, Nat.add_comm 1 j]⟩

theorem clausesFrom_at : ∀ {is : List Instance} {n j : Nat} {k}, (clausesFrom n is)[j]? = some k →
    ∃ i, is[j]? = some i ∧ k = ⟨i.strong, n + j⟩
  | [], _, _, _, h => by simp [clausesFrom] at h
  | i :: is, n, 0, k, h => by cases h; exact ⟨i, rfl, rfl⟩
  | i :: is, n, j + 1, k, h => by
    obtain ⟨i', at_, e⟩ := clausesFrom_at (is := is) (n := n + 1) (j := j) h
    exact ⟨i', at_, by rw [e, Nat.add_assoc, Nat.add_comm 1 j]⟩

theorem plainFrom_length {position} : ∀ {ks : List Clause} {i}, (plainFrom position i ks).length = ks.length
  | [], _ => rfl
  | _ :: ks, _ => congrArg (· + 1) (plainFrom_length (ks := ks))

theorem roots_clauses : ∀ {ks : List Clause}, (ks.map Clause.family).flatMap Family.roots = ks.map (true, ·.act)
  | [] => rfl
  | k :: ks => by
    rw [List.map_cons, List.flatMap_cons, roots_clauses (ks := ks)]
    rfl

theorem call_var {p : Prog} {n a b v} (at_ : nth p.acts a = some b) :
    run p (n + 2) [v] (.call a [.var 0]) = run p (n + 1) [v] b := by
  show rnCall p (interp p (n + 1)) [v] a [.var 0] = _
  unfold rnCall
  rw [show evals ((interp p (n + 1)).ev [v]) [.var 0] = .ok [v] from rfl]
  simp only [Run.after, at_]
  rfl

theorem call_lit {p : Prog} {n a b v} (at_ : nth p.acts a = some b) :
    run p (n + 2) [] (.call a [.lit v]) = run p (n + 1) [v] b := by
  show rnCall p (interp p (n + 1)) [] a [.lit v] = _
  unfold rnCall
  rw [show evals ((interp p (n + 1)).ev []) [.lit v] = .ok [v] from rfl]
  simp only [Run.after, at_]
  rfl

theorem expansionOn_longer {t : Prog} {position fs is} : t.Longer (expansionOn t position fs is).table where
  funcs h := h
  defs := rfl
  acts {i b} h := by
    rw [nth_get] at h
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
    simp only [expansionOn, nth_get, List.append_assoc]
    rwa [List.getElem?_append_left lt]

/-- An answer that is there three steps early is the one of both readers. -/
theorem changes_settled {f : Fairness} {k v position fs is} (s : ∀ g, f.early k v ≠ .gap g) :
    k.family.changes (expansionOn f.table position fs is).table [] v = f.changes k v := by
  have longer := expansionOn_longer (t := f.table) (position := position) (fs := fs) (is := is)
  generalize (expansionOn f.table position fs is).table = X at longer
  unfold Fairness.early at s
  split at s
  · rename_i b at_
    have one := (interp_below longer (Nat.le_refl (budget - 3))).rn [v] b
    have two := (interp_below (p := f.table) (q := f.table) ⟨id, id, rfl⟩
        (show budget - 3 ≤ budget - 1 by decide)).rn [v] b
    unfold Family.changes Fairness.changes
    rw [show run X (budget - 2) [v] k.family.body = run X (budget - 3) [v] b from
        call_var (n := budget - 4) (longer.acts at_),
      show run f.table budget [] (.call k.act [.lit v]) = run f.table (budget - 1) [v] b from call_lit (n := budget - 2) at_]
    have there : ∀ g, run f.table (budget - 3) [v] b ≠ .gap g := fun g e => s g (by rw [e]; rfl)
    have one : run f.table (budget - 3) [v] b = run X (budget - 3) [v] b := one.resolve_left fun ⟨g, e⟩ => there g e
    have two : run f.table (budget - 3) [v] b = run f.table (budget - 1) [v] b :=
      two.resolve_left fun ⟨g, e⟩ => there g e
    rw [← one, ← two]
    cases (run f.table (budget - 3) [v] b).whole <;> rfl
  · exact absurd rfl (s _)

/-- **The clauses of `V11Temporal` are read here as they are there.** -/
theorem reading_older {env defs state set f} (h : fairnessOf env defs state set = .ok f) :
    ∃ x, readingOf env defs state set = .ok ⟨x, []⟩ ∧ x.vacant = [] ∧ SameFair x.fairness f := by
  unfold fairnessOf at h
  split at h
  · cases h
    exact ⟨.none, rfl, rfl, rfl, fun h => by simp [Expansion.fairness, Expansion.none, clausesFrom] at h⟩
  rename_i position e
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h <;> try contradiction
  rename_i ks read
  split at h <;> try contradiction
  rename_i t linked
  cases h
  have expanded : expansionOf env defs state (some (position, e)) =
      .ok (expansionOn { t with defs } position (ks.map Clause.family) (plainFrom position 0 ks)) := by
    simp only [expansionOf, Bind.bind, Except.bind, Pure.pure, Except.pure, families_plain read, roots_clauses, linked,
      instancesFrom_plain]
  refine ⟨_, reading_plain expanded, ?_, ?_, ?_⟩
  · unfold Expansion.vacant
    rw [List.filter_eq_nil_iff]
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
    have lt : i < ks.length := by simpa using hi
    have there : i < (plainFrom position 0 ks).length := by rw [plainFrom_length]; exact lt
    have at_ := List.getElem?_eq_getElem there
    obtain ⟨k, _, same⟩ := plainFrom_at at_
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, decide_eq_true_eq]
    exact ⟨_, List.mem_of_getElem? at_, by rw [same, Nat.zero_add]⟩
  · simp only [Expansion.fairness, clausesFrom_length, expansionOn, plainFrom_length]
  · intro i a b ha hb
    obtain ⟨x, at_, rfl⟩ := clausesFrom_at ha
    obtain ⟨k, clause, rfl⟩ := plainFrom_at at_
    have same : b = k := Option.some.inj (hb.symm.trans clause)
    subst same
    refine ⟨rfl, fun v settled => ?_⟩
    have early := settled b (List.mem_of_getElem? hb)
    have family : (ks.map Clause.family)[0 + i]? = some b.family := by simp [clause]
    exact (expansionOn_changes (v := v) (f := b.family) at_ family).trans
      (changes_settled (f := ⟨{ t with defs }, ks⟩) early)

theorem Reached.runs {p : Program} {σ : Nat → V} (r : Reached p (σ 0)) (runs : p.Runs σ) : ∀ n, Reached p (σ n)
  | 0 => r
  | n + 1 => by
    have ih := Reached.runs r runs n
    rcases runs n with stays | goes
    · rw [stays]; exact ih
    · exact .step ih goes

/-- Under two fairnesses that say the same wherever the model comes, the same properties hold and fail. -/
theorem TemporalContext.same {c d : TemporalContext} (base : c.refined = d.refined)
    (fair : SameFair c.fairness d.fairness) (settled : ∀ v, Reached d.base v → d.fairness.Settled v) {j} :
    (c.Holds j ↔ d.Holds j) ∧ ∀ σ, c.Refutes j σ ↔ d.Refutes j σ := by
  obtain ⟨r, x, cs, cj⟩ := c
  obtain ⟨r', f, ds, dj⟩ := d
  cases base
  have answers : ∀ v, Reached r.steps.context.base v → (TemporalContext.Answers ⟨r, x, cs, cj⟩ j v ↔
      TemporalContext.Answers ⟨r, f, ds, dj⟩ j v) := fun v h =>
    ⟨fun a => ⟨a.atoms, (fair.answers (settled v h)).mp a.actions⟩,
      fun a => ⟨a.atoms, (fair.answers (settled v h)).mpr a.actions⟩⟩
  have behaves : ∀ σ, r.steps.context.base.Behaves σ → (x.Fair σ ↔ f.Fair σ) := fun σ b =>
    fair.fair fun n => settled _ (b.reached n)
  have goes : ∀ v, Reached r.steps.context.base v → (TemporalContext.Continues ⟨r, x, cs, cj⟩ v ↔
      TemporalContext.Continues ⟨r, f, ds, dj⟩ v) := fun v h => by
    constructor <;> rintro ⟨σ, start, runs, fairly⟩ <;> refine ⟨σ, start, runs, ?_⟩
    · exact (fair.fair fun n => settled _ (Reached.runs (start ▸ h) runs n)).mp fairly
    · exact (fair.fair fun n => settled _ (Reached.runs (start ▸ h) runs n)).mpr fairly
  refine ⟨⟨fun h => ⟨fun v r => (answers v r).mp (h.answers v r), fun v r => (goes v r).mp (h.closed v r),
      fun σ b f => h.sat σ b ((behaves σ b).mpr f)⟩,
    fun h => ⟨fun v r => (answers v r).mpr (h.answers v r), fun v r => (goes v r).mpr (h.closed v r),
      fun σ b f => h.sat σ b ((behaves σ b).mp f)⟩⟩, fun σ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact ⟨h.behaves, h.clean, h.opens, h.quiet, h.refines, fun n => (answers _ (h.behaves.reached n)).mp (h.answers n),
      (behaves σ h.behaves).mp h.fair, h.fails⟩
  · exact ⟨h.behaves, h.clean, h.opens, h.quiet, h.refines, fun n =>
      (answers _ (h.behaves.reached n)).mpr (h.answers n),
      (behaves σ h.behaves).mpr h.fair, h.fails⟩

theorem behaviors_older {g m plan fs xs f as} (p : prepare g m = .ok (plan, fs)) (placed : placed g m .finite = .ok xs)
    (all : answers g m = .ok (f, as)) (some_ : ∃ a ∈ as, a.judged.isSome) :
    ∃ x bs dues, behaviors g m = .ok ⟨⟨x, []⟩, bs, dues⟩ ∧ x.vacant = [] ∧ SameFair x.fairness f ∧
      bs.map (·.query) = as.map (·.query) ∧ ∀ a ∈ as, a.judged.isSome → a ∈ bs := by
  have shutOff : ∀ {w : AskedT} {qs : List Query}, as = qs.map (Answer.mk · w .none) → False := by
    rintro w qs rfl
    obtain ⟨a, ha, yes⟩ := some_
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    cases yes
  unfold answers at all
  rw [p] at all
  dsimp only at all
  split at all <;> try contradiction
  · cases all
    obtain ⟨_, h, _⟩ := some_
    cases h
  rename_i qs fair symmetry nonempty asks fairly symmetric
  split at all
  · cases all
    exact (shutOff rfl).elim
  rename_i free
  split at all
  · cases all
    exact (shutOff rfl).elim
  rename_i whole
  split at all <;> try contradiction
  rename_i env defs owner s
  split at all <;> try contradiction
  rename_i state place
  split at all
  · cases all
    exact (shutOff rfl).elim
  rename_i f' model
  cases all
  obtain ⟨x, reads, full, same⟩ := reading_older model
  refine ⟨x, qs.map (answerB plan m env defs state (expandQueries env defs state fair qs)), xs.map (dueWith (judgedDue env defs owner)), ?_, full, same, ?_, ?_⟩
  · unfold behaviors
    simp only [placed, p, asks, fairly, symmetric, s, place, reads]
    have needs : qs.isEmpty = false := by
      cases qs with
      | nil => exact (nonempty rfl).elim
      | cons => rfl
    rw [ite_eq_right (by simp [needs]), ite_eq_right free, ite_eq_right whole]
  · have older : ∀ q, (answerTo env defs state q).query = q := by
      intro q
      unfold answerTo
      split <;> rfl
    simp [Function.comp_def, answerB_query, older]
  · intro a ha yes
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    refine List.mem_map.mpr ⟨q, hq, ?_⟩
    unfold answerTo at yes ⊢
    unfold answerB
    cases hq' : judgedOfT env defs state q <;> simp [hq'] at yes ⊢

/-- **Agreement with `V11Temporal`.** Both readers see every position in order. Each property the older
reader judges is identical here, and at those positions truth and refutation agree in both directions.
The newer reader can additionally judge a quantified neighbor. -/
theorem agreeT {g m c} (h : readT g m = .ok c) (some_ : c.judged ≠ [])
    (settled : ∀ v, Reached c.base v → c.fairness.Settled v) :
    ∃ b, readB g m = .ok b ∧ b.refined = c.refined ∧ b.asks.map (·.1) = c.standings.map (·.1) ∧
      c.judged ⊆ b.judged ∧ b.model.views = [] ∧ b.model.expansion.vacant = [] ∧ ∀ scope,
        (∀ ks, ks ⊆ c.judged.map (·.at_) → (SafeB g m scope ks [] ↔ SafeT g m scope ks)) ∧
        ∀ k l, k ∈ c.judged.map (·.at_) → (ViolationB g m scope k l ↔ ViolationT g m scope k l) := by
  obtain ⟨base, as, all, standings, judged⟩ := readT_parts h
  obtain ⟨_, xs, placed, _⟩ := readR_parts base
  have prepared : ∃ x, prepare g m = .ok x := by
    unfold answers at all
    split at all <;> try contradiction
    exact ⟨_, by assumption⟩
  obtain ⟨⟨plan, fs⟩, p⟩ := prepared
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ some_
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp (judged ▸ hj)
  obtain ⟨x, bs, dues, read, full, same, order, keep⟩ :=
    behaviors_older p placed all ⟨a, ha, by rw [e]; rfl⟩
  have whole := readB_of base read
  generalize made : BehaviorContext.mk _ _ _ _ _ _ _ = b at whole
  have refined : b.refined = c.refined := by rw [← made]
  have model : b.model = ⟨x, []⟩ := by rw [← made]
  have positions : b.asks.map (·.1) = c.standings.map (·.1) := by
    rw [← made, standings]
    simpa [Function.comp_def, Answer.brief] using congrArg (List.map Query.at_) order
  have props : c.judged ⊆ b.judged := by
    rw [← made, judged]
    intro j hj
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp hj
    exact List.mem_filterMap.mpr ⟨a, keep a ha (by rw [e]; rfl), e⟩
  have back : ∀ {j k}, j ∈ b.judged → j.at_ = k → k ∈ c.judged.map (·.at_) → j ∈ c.judged := by
    intro j k hj place hk
    obtain ⟨i, hi, at_⟩ := List.mem_map.mp hk
    exact (uniqueB whole).1 i (props hi) j hj (at_.trans place.symm) ▸ hi
  have fair : SameFair b.temporal.fairness c.fairness := by
    show SameFair b.model.expansion.fairness _
    rw [model]
    exact same
  have each : ∀ {j}, _ := fun {j} => TemporalContext.same (c := b.temporal) (d := c) (j := j) refined fair settled
  have bounds : ∀ {scope}, BoundB g m scope b ↔ BoundT g m scope c := by
    intro scope
    unfold BoundB BoundT
    rw [show b.program = c.base from congrArg (·.steps.context.base) refined]
    simp only [whole, h]
  refine ⟨b, whole, refined, positions, props, by rw [model], by rw [model]; exact full,
    fun scope => ⟨fun ks known => ⟨?_, ?_⟩, fun k l known => ⟨?_, ?_⟩⟩⟩
  · rintro ⟨d, hd, safe, holds, _⟩
    cases Except.ok.inj (whole.symm.trans hd.1)
    refine ⟨c, bounds.mp hd, refined ▸ safe, fun k hk => ?_⟩
    obtain ⟨j, hj, place, h'⟩ := holds k hk
    exact ⟨j, back hj place (known hk), place, each.1.mp h'⟩
  · rintro ⟨d, hd, safe, holds⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    refine ⟨b, bounds.mpr hd, refined ▸ safe, fun k hk => ?_, by simp⟩
    obtain ⟨j, hj, place, h'⟩ := holds k hk
    exact ⟨j, props hj, place, each.1.mpr h'⟩
  · rintro ⟨d, hd, _, j, hj, place, bad⟩
    cases Except.ok.inj (whole.symm.trans hd.1)
    exact ⟨c, bounds.mp hd, j, back hj place known, place, (each.2 _).mp bad⟩
  · rintro ⟨d, hd, j, hj, place, bad⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    exact ⟨b, bounds.mpr hd, fun views => absurd (by rw [model]) views, j, props hj, place, (each.2 _).mpr bad⟩

/-! ## Weak fairness as a requested property -/

private theorem filter_moves (p : Prog) (v : V) (xs ws : List V) :
    runs (fun w => run p (budget - 5) (w :: v :: xs)
      (.require (.op .ne [.var 1, .var 0]) (.ret (.var 0)))) ws =
      .done (ws.filter (!v.same ·)) false := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [runs, ih, List.filter_cons]
    have test : run p (budget - 5) (w :: v :: xs)
        (.require (.op .ne [.var 1, .var 0]) (.ret (.var 0))) =
        if !v.same w then .done [w] false else .done [] false := by
      change onBool (.ok (.bool (!v.same w))) (fun _ => Run.done [w] false)
        (fun _ => .done [] false) (.done [] true) Run.gap = _
      cases v.same w <;> rfl
    rw [test]
    cases v.same w <;> rfl

private theorem changingResults_ok {f : Fairness} {k : Clause} {v xs ws}
    (ok : run f.table (budget - 4) (v :: xs) (changingResults k.act) = .done ws false) :
    f.changes k v = .ok ws := by
  change rnBind (run f.table (budget - 5)) (v :: xs)
    (.require (.op .ne [.var 1, .var 0]) (.ret (.var 0)))
    (run f.table (budget - 5) [] (.call k.act [.lit v])) = _ at ok
  have monotone : BelowN (run f.table (budget - 5) [] (.call k.act [.lit v]))
      (run f.table budget [] (.call k.act [.lit v])) :=
    (interp_below (p := f.table) (q := f.table) ⟨id, id, rfl⟩
      (show budget - 5 ≤ budget by decide)).rn _ _
  cases first : run f.table (budget - 5) [] (.call k.act [.lit v]) with
  | gap => rw [first] at ok; cases ok
  | done vs fault =>
    rw [first, rnBind, filter_moves, Run.join] at ok
    rw [first] at monotone
    have same := monotone.resolve_left fun ⟨_, h⟩ => by cases h
    unfold Fairness.changes
    rw [← same]
    cases fault <;> cases ok <;> rfl

private theorem all_empty {f : V → Run} {ws} (h : runs f ws = .done [] false) :
    ∀ w ∈ ws, f w = .done [] false := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [runs] at h
    cases one : f w <;> cases more : runs f ws <;> simp [one, more, Run.join] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
    exact List.forall_mem_cons.mpr ⟨one, ih more⟩

/-- If the guard returns a Boolean, it reports exactly whether the clause is disabled, and
every changing result disables the same instance. The second evaluation can have extra locals. -/
private theorem weakAtom_ok {j : JudgedT} {i : Nat} {k : Clause} {v b}
    (entry : nth j.table.funcs i = some (weakAtom k.act)) (ok : j.truth i v = .ok b) :
    ∃ ws, (Fairness.mk j.table [k]).changes k v = .ok ws ∧ b = ws.isEmpty ∧
      ∀ w ∈ ws, (Fairness.mk j.table [k]).Disabled k w := by
  have call : eval j.table budget [] (.call i [.lit v]) =
      eval j.table (budget - 1) [v] (weakAtom k.act) := by
    change evCall j.table (interp j.table (budget - 1)).ev [] i [.lit v] = _
    unfold evCall
    rw [show evals ((interp j.table (budget - 1)).ev []) [.lit v] = .ok [v] from rfl]
    simp only [Res.bind, entry]
    rfl
  unfold JudgedT.truth at ok
  rw [call] at ok
  let again := fun w => run j.table (budget - 4) [w, v] (changingResults k.act)
  have guard_eq : eval j.table (budget - 1) [v] (weakAtom k.act) =
      let once := run j.table (budget - 4) [v] (changingResults k.act)
      let twice := rnBind (run j.table (budget - 4)) [v] (changingResults k.act) once
      onBool (evEnabled twice) (fun _ => bad "unused function")
        (fun _ => onBool (evEnabled once) (fun _ => .ok (.bool false))
          (fun _ => .ok (.bool true)) .fault .gap) .fault .gap := by rfl
  rw [guard_eq] at ok
  cases once : run j.table (budget - 4) [v] (changingResults k.act) with
  | gap => rw [once] at ok; cases ok
  | done ws fault =>
    have twice : runs (fun w => run j.table (budget - 4) [w, v] (changingResults k.act)) ws =
        runs again ws := rfl
    rw [once] at ok
    dsimp only [rnBind] at ok
    rw [twice] at ok
    cases second : runs again ws with
    | gap => rw [second] at ok; cases ok
    | done ts fault' =>
      cases fault <;> cases fault' <;> cases ts <;> rw [second] at ok <;>
        try cases ok
      refine ⟨ws, changingResults_ok once, ?_, fun w hw => ?_⟩
      · cases ws <;> cases ok <;> rfl
      · exact changingResults_ok (xs := [v]) (all_empty second w hw)

/-- Under the same totality requirement as a proof or a lasso, the guarded recurrence
has exactly the weak fairness meaning. A taken step at m gives a disabled state at m+1. -/
theorem weakAtom_keeps {j : JudgedT} {i : Nat} {k : Clause} {σ : Nat → V}
    (weak : k.strong = false) (entry : nth j.table.funcs i = some (weakAtom k.act))
    (total : ∀ n, ∃ b, j.truth i (σ n) = .ok b) :
    (Form.always (.eventually (.atom i))).Sat (fun a v => j.truth a v = .ok true) σ 0 ↔
      (Fairness.mk j.table [k]).Keeps σ k := by
  let f : Fairness := ⟨j.table, [k]⟩
  have disabled (n) : j.truth i (σ n) = .ok true ↔ f.Disabled k (σ n) := by
    obtain ⟨b, ok⟩ := total n
    obtain ⟨ws, hs, rfl, _⟩ := weakAtom_ok entry ok
    unfold Fairness.Disabled
    dsimp only [f]
    rw [ok, hs]
    cases ws <;> simp
  simp only [Form.Sat, Fairness.Keeps, weak, Nat.zero_le, forall_const, disabled]
  refine ⟨Or.inl, ?_⟩
  rintro (often | taken)
  · exact often
  · intro n
    obtain ⟨m, le, ws, at_m, hw⟩ := taken n
    obtain ⟨b, ok⟩ := total m
    obtain ⟨vs, hs, _, after⟩ := weakAtom_ok entry ok
    cases Res.ok.inj (hs.symm.trans at_m)
    exact ⟨m + 1, Nat.le.step le, after _ hw⟩

/-! ## Fairness formulas for finishing actions -/

private theorem finishingAtom_ok {j : JudgedT} {i step : Nat} {k : Clause} {v b}
    (entry : nth j.table.funcs i = some (finishingAtom k.act step)) (ok : j.truth i v = .ok b) :
    ∃ ws, (Fairness.mk j.table [k]).changes k v = .ok ws ∧ b = ws.isEmpty ∧
      ∀ w ∈ ws, (Fairness.mk j.table [k]).Disabled ⟨false, step⟩ w := by
  have call : eval j.table budget [] (.call i [.lit v]) =
      eval j.table (budget - 1) [v] (finishingAtom k.act step) := by
    change evCall j.table (interp j.table (budget - 1)).ev [] i [.lit v] = _
    unfold evCall
    rw [show evals ((interp j.table (budget - 1)).ev []) [.lit v] = .ok [v] from rfl]
    simp only [Res.bind, entry]
    rfl
  unfold JudgedT.truth at ok
  rw [call] at ok
  let again := fun w => run j.table (budget - 4) [w, v] (changingResults step)
  have guard_eq : eval j.table (budget - 1) [v] (finishingAtom k.act step) =
      let once := run j.table (budget - 4) [v] (changingResults k.act)
      let twice := rnBind (run j.table (budget - 4)) [v] (changingResults step) once
      onBool (evEnabled twice) (fun _ => bad "unused function")
        (fun _ => onBool (evEnabled once) (fun _ => .ok (.bool false))
          (fun _ => .ok (.bool true)) .fault .gap) .fault .gap := by rfl
  rw [guard_eq] at ok
  cases once : run j.table (budget - 4) [v] (changingResults k.act) with
  | gap => rw [once] at ok; cases ok
  | done ws fault =>
    have twice : runs (fun w => run j.table (budget - 4) [w, v] (changingResults step)) ws =
        runs again ws := rfl
    rw [once] at ok
    dsimp only [rnBind] at ok
    rw [twice] at ok
    cases second : runs again ws with
    | gap => rw [second] at ok; cases ok
    | done ts fault' =>
      cases fault <;> cases fault' <;> cases ts <;> rw [second] at ok <;>
        try cases ok
      refine ⟨ws, changingResults_ok once, ?_, fun w hw => ?_⟩
      · cases ws <;> cases ok <;> rfl
      · exact changingResults_ok (xs := [v]) (all_empty second w hw)

/-- A nonstuttering model step takes next whenever its evaluation has an answer. -/
private theorem next_move {p : Program} {f : Fairness} {v w ws}
    (longer : p.prog.Longer f.table) (ok : f.changes ⟨false, p.next⟩ v = .ok ws)
    (move : p.Moves v w) : w = v ∨ w ∈ ws := by
  rcases move with rfl | edge
  · exact Or.inl rfl
  have more : BelowN (p.transition v) (run f.table budget [] (.call p.next [.lit v])) :=
    (interp_below longer (Nat.le_refl budget)).rn _ _
  unfold Program.edges at edge
  split at edge <;> try contradiction
  rename_i vs failure look
  unfold Program.look at look
  split at look
  · cases look
  rename_i ws fault step
  have mem : w ∈ ws := by
    dsimp only at look
    have eq : ws = vs := by
      repeat' first | contradiction | (cases look; rfl) | split at look
    exact eq.symm ▸ mem_dedup.mp edge
  rw [step] at more
  unfold Fairness.changes at ok
  rw [← more.resolve_left (by rintro ⟨_, h⟩; cases h)] at ok
  cases fault
  case true => cases ok
  cases ok
  by_cases same : w = v
  · exact Or.inl same
  · refine Or.inr (List.mem_filter.mpr ⟨mem, ?_⟩)
    rw [Bool.not_eq_true', ← Bool.not_eq_true, same_iff]
    exact Ne.symm same

/-- A checked absence of changing results for the loaded next action forces
every model move here to stutter, including explicit self transitions. -/
private theorem stopped_moves {p : Program} {f : Fairness} {v w}
    (longer : p.prog.Longer f.table) (stop : f.Disabled ⟨false, p.next⟩ v)
    (move : p.Moves v w) : w = v := by
  exact (next_move longer stop move).resolve_right List.not_mem_nil

/-- The source action may stay put. Only a change counts as taking it. -/
private theorem takes_changes {f : Fairness} {k : Clause} {v w} (t : f.Takes k v w) : w ≠ v := by
  obtain ⟨ws, ok, mem⟩ := t
  unfold Fairness.changes at ok
  split at ok <;> try contradiction
  cases ok
  rintro rfl
  have ne := (List.mem_filter.mp mem).2
  simp [same_refl] at ne

/-- Whenever the state labels have Boolean values as required by both the positive
certificate and the counterexample, the state formula has exactly the requested
fairness meaning. After the first changing take every later move must stutter. -/
theorem finishingAtom_keeps {p : Program} {j : JudgedT} {i : Nat} {k : Clause} {σ : Nat → V}
    (longer : p.prog.Longer j.table) (run : p.Runs σ)
    (entry : nth j.table.funcs i = some (finishingAtom k.act p.next))
    (total : ∀ n, ∃ b, j.truth i (σ n) = .ok b) :
    (if k.strong then Form.eventually (.always (.atom i)) else .always (.eventually (.atom i))).Sat
      (fun a v => j.truth a v = .ok true) σ 0 ↔ (Fairness.mk j.table [k]).Keeps σ k := by
  let f : Fairness := ⟨j.table, [k]⟩
  have disabled (n) : j.truth i (σ n) = .ok true ↔ f.Disabled k (σ n) := by
    obtain ⟨b, ok⟩ := total n
    obtain ⟨ws, hs, rfl, _⟩ := finishingAtom_ok entry ok
    unfold Fairness.Disabled
    dsimp only [f]
    rw [ok, hs]
    cases ws <;> simp
  have finite : ¬ ∀ n, ∃ m, n ≤ m ∧ f.Takes k (σ m) (σ (m + 1)) := by
    intro often
    obtain ⟨n, _, ws, at_n, hw⟩ := often 0
    obtain ⟨b, ok⟩ := total n
    obtain ⟨vs, hs, _, after⟩ := finishingAtom_ok entry ok
    cases Res.ok.inj (hs.symm.trans at_n)
    have still : ∀ m, n + 1 ≤ m → f.Disabled ⟨false, p.next⟩ (σ m) := by
      intro m le
      induction le with
      | refl => exact after _ hw
      | step _ ih => rwa [stopped_moves longer ih (run _)]
    obtain ⟨m, le, taken⟩ := often (n + 1)
    exact takes_changes taken (stopped_moves longer (still m le) (run m))
  change _ ↔ f.Keeps σ k
  rw [Fairness.Keeps, or_iff_left finite]
  cases strength : k.strong <;> simp [Form.Sat, disabled]

/-- The reader fixes the program, action, strength, guard and label. Totality
is the ordinary requirement on every label used by a proof or refutation. -/
theorem finishingFormula_keeps {plan m env state e p k} {j : JudgedT} {σ : Nat → V}
    (loaded : load plan m = .ok p) (requested : requestedClause env state elabFuel 0 e = some k)
    (read : finishingFormula plan m env state e = some (j.table, j.form))
    (run : p.Runs σ) (total : ∀ i ∈ j.form.atoms, ∀ n, ∃ b, j.truth i (σ n) = .ok b) :
    j.Sat σ ↔ (Fairness.mk j.table [k]).Keeps σ k := by
  unfold finishingFormula at read
  simp only [requested, Bind.bind, Option.bind, loaded, Pure.pure] at read
  split at read <;> try contradiction
  split at read <;> try contradiction
  obtain ⟨table, form⟩ := Prod.mk.inj (Option.some.inj read)
  have longer : p.prog.Longer j.table := by
    rw [← table]
    refine ⟨?_, fun h => h, rfl⟩
    intro i b h
    rw [nth_get] at h
    rw [nth_get, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
    exact h
  have entry : nth j.table.funcs p.prog.funcs.length = some (finishingAtom k.act p.next) := by
    simp [← table, nth_get]
  have label : p.prog.funcs.length ∈ j.form.atoms := by
    rw [← form]
    split <;> simp [Form.atoms]
  unfold JudgedT.Sat
  rw [← form]
  exact finishingAtom_keeps longer run entry (total _ label)

/-! ## Recurring returns under requested weak fairness of next -/

private theorem returns_keeps {p : Program} {v : V} {σ : Nat → V}
    (start : σ 0 = v) (run : p.Runs σ) (returns : returnsToStart p v = true) :
    ((∀ n, ∃ m, n ≤ m ∧ σ m = v) ∧ (∀ n, ∃ m, n ≤ m ∧ σ m ≠ v)) ↔
      (Fairness.mk p.prog [⟨false, p.next⟩]).Keeps σ ⟨false, p.next⟩ := by
  let k : Clause := ⟨false, p.next⟩
  let f : Fairness := ⟨p.prog, [k]⟩
  unfold returnsToStart at returns
  cases out : f.changes k v with
  | gap | fault => simp [f, k] at out; simp [out] at returns
  | ok ws =>
    have out' := out
    dsimp [f, k] at out'
    simp only [out', Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at returns
    have back (w) (hw : w ∈ ws) : ∃ vs, f.changes k w = .ok vs ∧ vs.isEmpty = false ∧
        ∀ u ∈ vs, u = v := by
      have yes := returns.2 w hw
      split at yes <;> try contradiction
      rename_i vs eq
      exact ⟨vs, eq, by simpa [List.all_eq_true, same_iff] using yes⟩
    have longer : p.prog.Longer f.table := ⟨id, id, rfl⟩
    have reach (n) : σ n = v ∨ σ n ∈ ws := by
      induction n with
      | zero => exact .inl start
      | succ n ih =>
        rcases ih with h | h
        · have at_n : f.changes k (σ n) = .ok ws := h.symm ▸ out
          exact (next_move longer at_n (run n)).imp_left (·.trans h)
        · obtain ⟨_, eq, _, all⟩ := back _ h
          rcases next_move longer eq (run n) with e | e
          · exact .inr (e.symm ▸ h)
          · exact .inl (all _ e)
    have enabled (n) : ∃ vs, f.changes k (σ n) = .ok vs ∧ vs.isEmpty = false := by
      rcases reach n with eq | h
      · exact ⟨ws, by rw [eq, out], returns.1⟩
      · obtain ⟨vs, eq, yes, _⟩ := back _ h
        exact ⟨vs, eq, yes⟩
    have never : ¬ ∀ n, ∃ m, n ≤ m ∧ f.Disabled k (σ m) := by
      intro often
      obtain ⟨m, _, empty⟩ := often 0
      obtain ⟨vs, eq, yes⟩ := enabled m
      cases Res.ok.inj (eq.symm.trans empty)
      contradiction
    change _ ↔ f.Keeps σ k
    rw [Fairness.Keeps, or_iff_right never]
    constructor
    · rintro ⟨inside, outside⟩ n
      apply Classical.byContradiction
      intro no
      have still (m) (le : n ≤ m) : σ m = σ n := by
        induction le with
        | refl => rfl
        | step h ih =>
          obtain ⟨_, eq, _⟩ := enabled _
          rcases next_move longer eq (run _) with e | mem
          · exact e.trans ih
          · exact False.elim (no ⟨_, h, _, eq, mem⟩)
      obtain ⟨i, hi, a⟩ := inside n
      obtain ⟨j, hj, b⟩ := outside n
      exact b ((still j hj).trans ((still i hi).symm.trans a))
    · intro often
      have both (n) : (∃ m, n ≤ m ∧ σ m = v) ∧ (∃ m, n ≤ m ∧ σ m ≠ v) := by
        obtain ⟨m, le, take⟩ := often n
        have ne := takes_changes take
        by_cases eq : σ m = v
        · exact ⟨⟨m, le, eq⟩, m + 1, Nat.le.step le, fun h => ne (h.trans eq.symm)⟩
        obtain ⟨vs, e, _, all⟩ := back _ ((reach m).resolve_left eq)
        obtain ⟨_, h, mem⟩ := take
        cases Res.ok.inj (e.symm.trans h)
        exact ⟨⟨m + 1, Nat.le.step le, all _ mem⟩, m, le, eq⟩
      exact ⟨fun n => (both n).1, fun n => (both n).2⟩

/-- Both directions hold on every behavior, independently of which fairness
assumptions the source model makes. The property names the loaded next action. -/
theorem returningFormula_keeps {plan m env state e p a} {j : JudgedT} {σ : Nat → V}
    (loaded : load plan m = .ok p) (request : clauses env state elabFuel 0 e = .ok [⟨false, a⟩])
    (read : returningFormula plan m env state e = some (j.table, j.form))
    (run : p.Behaves σ) :
    j.Sat σ ↔ (Fairness.mk p.prog [⟨false, a⟩]).Keeps σ ⟨false, a⟩ := by
  unfold returningFormula at read
  simp only [request, loaded] at read
  split at read <;> try contradiction
  rename_i v starts
  by_cases gate : a = p.next ∧ returnsToStart p v = true
  case neg => simp [guard, gate, failure] at read
  simp [guard, gate] at read
  obtain ⟨rfl, returns⟩ := gate
  obtain ⟨table, form⟩ := read
  have start : σ 0 = v := by simpa [starts] using run.1
  have entry : nth j.table.funcs p.prog.funcs.length = some (.op .eq [.var 0, .lit v]) := by
    simp [← table, nth_get]
  have truth (w) : j.truth p.prog.funcs.length w = .ok true ↔ w = v := by
    have call : eval j.table budget [] (.call p.prog.funcs.length [.lit w]) = .ok (.bool (w.same v)) := by
      change evCall j.table (interp j.table (budget - 1)).ev [] p.prog.funcs.length [.lit w] = _
      unfold evCall
      rw [show evals ((interp j.table (budget - 1)).ev []) [.lit w] = .ok [w] from rfl]
      simp only [Res.bind, entry]
      rfl
    unfold JudgedT.truth
    rw [call]
    simp [same_iff]
  unfold JudgedT.Sat
  rw [← form]
  simp only [Form.Sat, Nat.zero_le, forall_const, truth]
  exact returns_keeps start run.2 returns

/-- Temporal part of the recurring step reduction. The two local premises are
the tests in recurringStepAtom: a marked state has a changing exit, and
all changing exits agree with the mark. The step test itself is false on
stutters, even when the predicate's body would return true there. -/
theorem recurringStep_iff {σ : Nat → V} {f : Fairness} {k : Clause}
    {marked : V → Prop} {test : V → V → Prop}
    (fair : f.Keeps σ k)
    (enabled : ∀ n, marked (σ n) → ¬ f.Disabled k (σ n))
    (agrees : ∀ n, σ (n + 1) ≠ σ n → (marked (σ n) ↔ test (σ n) (σ (n + 1)))) :
    (∀ n, ∃ m, n ≤ m ∧ marked (σ m)) ↔
      ∀ n, ∃ m, n ≤ m ∧ σ (m + 1) ≠ σ m ∧ test (σ m) (σ (m + 1)) := by
  constructor
  · intro often n
    obtain ⟨i, hi, mark⟩ := often n
    apply Classical.byContradiction
    intro never
    have stays (m) (le : i ≤ m) : σ m = σ i := by
      induction le with
      | refl => rfl
      | @step j le ih =>
        by_cases same : σ (j + 1) = σ j
        · exact same.trans ih
        · exact False.elim (never ⟨j, Nat.le_trans hi le, same, (agrees j same).mp (ih.symm ▸ mark)⟩)
    have active (m) (le : i ≤ m) : ¬ f.Disabled k (σ m) :=
      enabled m ((stays m le).symm ▸ mark)
    rcases fair with disabled | takes
    · split at disabled
      · obtain ⟨m, le, off⟩ := disabled i
        exact active m le off
      · obtain ⟨j, off⟩ := disabled
        exact active (max i j) (Nat.le_max_left _ _) (off _ (Nat.le_max_right _ _))
    · obtain ⟨m, le, taken⟩ := takes i
      exact takes_changes taken ((stays _ (Nat.le.step le)).trans (stays _ le).symm)
  · intro often n
    obtain ⟨m, le, changes, yes⟩ := often n
    exact ⟨m, le, (agrees m changes).mpr yes⟩

/-- The two local tests of badDeparture suffice on the actual changing
steps. With no change, always accepts the step regardless of the body. -/
theorem stayOnSide_iff {σ : Nat → V} {P : Nat → V → Prop} {bad side : Nat} {test : V → V → Prop}
    (agrees : ∀ n, σ (n + 1) ≠ σ n → (P bad (σ n) ↔ ¬ test (σ n) (σ (n + 1))))
    (crosses : ∀ n, σ (n + 1) ≠ σ n → P bad (σ n) → ¬ (P side (σ n) ↔ P side (σ (n + 1)))) :
    (stayOnSide bad side).Sat P σ 0 ↔ ∀ n, σ (n + 1) ≠ σ n → test (σ n) (σ (n + 1)) := by
  simp only [stayOnSide, Form.Sat, Nat.zero_le, forall_const]
  constructor
  · intro safe n change
    apply Classical.byContradiction
    intro fails
    have mark := (agrees n change).mpr fails
    obtain ⟨inside, outside⟩ := safe n mark
    apply crosses n change mark
    exact ⟨fun h => inside h _ (Nat.le_succ n), fun h =>
      Classical.byContradiction fun no => outside no _ (Nat.le_succ n) h⟩
  · intro safe n mark
    have stays (m) (le : n ≤ m) : σ m = σ n := by
      induction le with
      | refl => rfl
      | @step j le ih =>
        by_cases same : σ (j + 1) = σ j
        · exact same.trans ih
        · exact False.elim ((agrees j same).mp (ih.symm ▸ mark) (safe j same))
    exact ⟨fun h m le => (stays m le).symm ▸ h, fun h m le => (stays m le).symm ▸ h⟩

end F0.V11
