import V11Assume

/-!
# Evidence for assumptions

The evidence for a result lists the entries that were evaluated, in list order: where each one is, its name and
what it came to. The kernel checks every line against the source and the evaluator, so evidence that is in
another order, leaves an entry out, or calls an undefined one false is not evidence.

A quantifier over many values can be proved in pieces (`Every`, `Never`), each in a file of its own. The values are
those that its domain evaluates to under the same budget, and none may be left out. This makes no set larger
than the evaluator allows.

No statement depends on this file. `V11Assume` has what the results mean.
-/

namespace F0.V11
open Surface (Graph)
open SourceSem (Gap Pred Res Verdict)

/-! ## Evidence -/

structure Line where
  at_ : Occurrence
  name : String
  verdict : Verdict
  deriving DecidableEq

/-- Does the line say what the assumption is and what it comes to? -/
def AssumeContext.agrees (c : AssumeContext) (a : Assumption) (l : Line) : Bool :=
  decide (a.at_ = l.at_) && decide (a.name = l.name) && match c.answer a with
    | .verdict v => decide (v = l.verdict)
    | .gap _ => false

/-- Do the lines, for the entries from place `k` on, show the result? Only the last may say other than true, and
without such a line none may be missing. -/
def AssumeContext.shows (c : AssumeContext) (out : AssumeOutcome) : Nat → List Assumption → List Line → Bool
  | _, [], [] => decide (out = .assumptionsChecked)
  | k, a :: as, l :: ls => c.agrees a l && match l.verdict with
    | .holds => c.shows out (k + 1) as ls
    | .fails => ls.isEmpty && decide (out = .assumptionFalse k)
    | .faults => ls.isEmpty && decide (out = .assumptionFault k)
  | _, _, _ => false

/-- The check of a whole result. -/
def AssumeContext.supports (c : AssumeContext) (ev : List Line) (out : AssumeOutcome) : Bool :=
  !c.assumptions.isEmpty && c.shows out 0 c.assumptions ev

theorem AssumeContext.agrees_iff {c : AssumeContext} {a l} : c.agrees a l = true ↔
    a.at_ = l.at_ ∧ a.name = l.name ∧ c.answer a = .verdict l.verdict := by
  unfold AssumeContext.agrees
  split
  · rename_i v e
    simp [e, and_assoc]
  · rename_i g e
    simp [e]

theorem AssumeContext.shows_sound {c : AssumeContext} {out} : ∀ {as ls done k}, c.assumptions = done ++ as →
    done.length = k → c.assumptions ≠ [] → c.Before k → c.shows out k as ls = true → c.Gives out
  | [], [], done, k, all, len, any, before, h => by
    cases of_decide_eq_true h
    rw [List.append_nil] at all
    exact ⟨any, show c.Before c.assumptions.length by rw [all, len]; exact before⟩
  | [], _ :: _, _, _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, _, _, _, h => by cases h
  | a :: as, l :: ls, done, k, all, len, any, before, h => by
    have here : c.assumptions[k]? = some a := by
      rw [all, ← len]
      simp
    simp only [AssumeContext.shows, Bool.and_eq_true] at h
    obtain ⟨line, h⟩ := h
    have answer := (agrees_iff.mp line).2.2
    split at h
    · rename_i e
      refine shows_sound (done := done ++ [a]) (by simp [all]) (by simp [len]) any (fun j hj => ?_) h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact before j hj
      · exact ⟨a, here, e ▸ answer⟩
    · rename_i e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      cases h.2
      exact ⟨before, a, here, e ▸ answer⟩
    · rename_i e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      cases h.2
      exact ⟨before, a, here, e ▸ answer⟩

theorem AssumeContext.supports_sound {c : AssumeContext} {ev out} (h : c.supports ev out = true) :
    c.Gives out := by
  simp only [AssumeContext.supports, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  exact shows_sound (done := []) rfl rfl h.1 (fun j hj => absurd hj (Nat.not_lt_zero j)) h.2

/-- The lines are the first entries of the list, each at its place. -/
theorem AssumeContext.shows_places {c : AssumeContext} {out} : ∀ {as ls k}, c.shows out k as ls = true →
    ls.map (fun l => (l.at_, l.name)) = (as.take ls.length).map fun a => (a.at_, a.name)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | a :: as, l :: ls, k, h => by
    simp only [AssumeContext.shows, Bool.and_eq_true] at h
    obtain ⟨line, h⟩ := h
    obtain ⟨place, name, _⟩ := agrees_iff.mp line
    simp only [List.map_cons, List.length_cons, List.take_succ_cons, place, name]
    split at h
    · rw [shows_places h]
    all_goals
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      simp [h.1]

theorem AssumeContext.supports_places {c : AssumeContext} {ev out} (h : c.supports ev out = true) :
    ev.map (fun l => (l.at_, l.name)) = (c.assumptions.take ev.length).map fun a => (a.at_, a.name) := by
  simp only [AssumeContext.supports, Bool.and_eq_true] at h
  exact shows_places h.2

theorem assumeA {g m c ev out} (read : readA g m = .ok c) (h : c.supports ev out = true) : AssumeA g m out :=
  ⟨c, read, AssumeContext.supports_sound h⟩

/-! ## Results from proofs of single entries -/

theorem AssumeContext.Before.none {c : AssumeContext} : c.Before 0 := fun j hj => absurd hj (Nat.not_lt_zero j)

theorem AssumeContext.Before.next {c : AssumeContext} {i} (h : c.Before i) (at_ : c.At i .holds) :
    c.Before (i + 1) := fun j hj => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · exact h j hj
  · exact at_

/-- Entry `i` calls function `f`, which comes to `v`. -/
theorem AssumeContext.at_of {c : AssumeContext} {i k x f r v} (here : c.assumptions[i]? = some ⟨k, x, f⟩)
    (runs : eval c.prog budget [] (.call f []) = r) (is : predOf r = .verdict v) : c.At i v :=
  ⟨_, here, by rw [AssumeContext.answer, runs, is]⟩

theorem checkedA {g m c n} (read : readA g m = .ok c) (len : c.assumptions.length = n + 1)
    (all : c.Before (n + 1)) : AssumeA g m .assumptionsChecked :=
  ⟨c, read, fun none => by simp [none] at len, len ▸ all⟩

/-! ## No result -/

/-- No outcome holds of the model. -/
def SilentA (g : Graph) (m : String) : Prop := ∀ out, ¬ AssumeA g m out

/-- The first entry without a verdict, after entries that are all true, and why it has none. -/
def AssumeContext.blocked (c : AssumeContext) (i : Nat) (why : String) : Bool :=
  match c.assumptions[i]? with
  | none => false
  | some a => (c.assumptions.take i).all (fun b => c.answer b == .verdict .holds) && match c.answer a with
    | .gap (.frame w) | .gap (.construct w _) | .gap (.name w) => w == why
    | _ => false

/-- A set past its budget, or anything else without a meaning here, leaves the model without a result. -/
theorem silent_of_blocked {g m c i why} (read : readA g m = .ok c) (h : c.blocked i why = true) :
    SilentA g m := by
  rintro out ⟨d, r, gives⟩
  cases Except.ok.inj (read.symm.trans r)
  unfold AssumeContext.blocked at h
  split at h
  · cases h
  rename_i a here
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have before : c.Before i := by
    intro j hj
    have inside := Nat.lt_trans hj (List.getElem?_eq_some_iff.mp here).1
    refine ⟨c.assumptions[j], List.getElem?_eq_getElem inside, eq_of_beq (h.1 _ ?_)⟩
    exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hj, inside⟩, by simp⟩
  cases e : c.answer a with
  | verdict => rw [e] at h; cases h.2
  | gap g => exact AssumeContext.unverified before here e out gives

/-- For the refusals whose text the kernel cannot evaluate: `Integrated` prints them by `repr`. -/
theorem silent_of_unreadA {g m} (h : (readA g m).toOption.isNone = true) : SilentA g m := by
  rintro out ⟨c, r, _⟩
  rw [r] at h
  cases h

/-- The source is refused for the reason that a control expects. -/
def refusedForA (g : Graph) (m : String) (why : String) : Bool :=
  match readA g m with
  | .error (.gap (.construct w _)) | .error (.gap (.frame w)) | .error (.gap (.name w))
  | .error (.admission w) => w == why
  | .error (.stop (.binding x _)) => x == why
  | _ => false

theorem silent_of_refusedA {g m why} (h : refusedForA g m why = true) : SilentA g m := by
  rintro out ⟨c, r, _⟩
  simp [refusedForA, r] at h

/-! ## A quantifier in pieces -/

/-- `b` is true at every value of `xs`, each bound as the newest local. -/
def Every (p : Prog) (n : Nat) (env : List V) (b : Core) (xs : List V) : Prop :=
  quant true (fun v => eval p n (v :: env) b) xs = .ok (.bool true)

/-- `b` is false at every value of `xs`. -/
def Never (p : Prog) (n : Nat) (env : List V) (b : Core) (xs : List V) : Prop :=
  quant false (fun v => eval p n (v :: env) b) xs = .ok (.bool false)

theorem quant_append {all f} : ∀ {xs ys}, quant all f xs = .ok (.bool all) →
    quant all f (xs ++ ys) = quant all f ys
  | [], _, _ => rfl
  | x :: xs, ys, h => by
    simp only [quant, List.cons_append] at h ⊢
    cases e : f x with
    | fault => simp [e] at h
    | gap => simp [e] at h
    | ok v =>
      cases v with
      | bool b => cases all <;> cases b <;> simp only [e] at h ⊢ <;> first
          | exact quant_append h
          | cases h
      | _ => simp [e, bad] at h

/-! The kernel evaluates one piece at a time. -/

theorem Every.of {p n env b xs} (h : quant true (fun v => eval p n (v :: env) b) xs = .ok (.bool true)) :
    Every p n env b xs := h

theorem Never.of {p n env b xs} (h : quant false (fun v => eval p n (v :: env) b) xs = .ok (.bool false)) :
    Never p n env b xs := h

theorem Every.nil {p n env b} : Every p n env b [] := rfl
theorem Never.nil {p n env b} : Never p n env b [] := rfl

/-- Two proved pieces of a domain are a proved piece. -/
theorem Every.append {p n env b xs ys} (h : Every p n env b xs) (k : Every p n env b ys) :
    Every p n env b (xs ++ ys) := (quant_append h).trans k

theorem Never.append {p n env b xs ys} (h : Never p n env b xs) (k : Never p n env b ys) :
    Never p n env b (xs ++ ys) := (quant_append h).trans k

theorem Every.cons {p n env b x xs} (h : eval p n (x :: env) b = .ok (.bool true)) (k : Every p n env b xs) :
    Every p n env b (x :: xs) := by
  simp only [Every, quant, h] at k ⊢
  exact k

/-- The body of a function without parameters. -/
theorem eval_nullary {p n env f b} (body : nth p.funcs f = some b) :
    eval p (n + 1) env (.call f []) = eval p n [] b := by
  change evCall p _ env f [] = _
  simp only [evCall, evals, Res.bind, body, frame]
  rfl

/-- `all` over the values `xs` of its domain. -/
theorem eval_all {p n env d b xs} (dom : eval p n env d = .ok (.list xs)) (each : Every p n env b xs) :
    eval p (n + 1) env (.all d b) = .ok (.bool true) := by
  change (elements (eval p n env d)).bind _ = _
  rw [dom]
  exact each

/-- `exists` finds `x` after the values `xs`, at which the body is false and has a value. -/
theorem eval_exists {p n env d b xs x ys} (dom : eval p n env d = .ok (.list (xs ++ x :: ys)))
    (before : Never p n env b xs) (found : eval p n (x :: env) b = .ok (.bool true)) :
    eval p (n + 1) env (.exists_ d b) = .ok (.bool true) := by
  change (elements (eval p n env d)).bind _ = _
  rw [dom]
  change quant false (fun v => eval p n (v :: env) b) (xs ++ x :: ys) = _
  rw [quant_append before]
  simp only [quant]
  change (match eval p n (x :: env) b with | _ => _) = _
  rw [found]

end F0.V11
