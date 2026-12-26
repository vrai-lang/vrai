import V11Core

/-!
# Ranges and tables without a limit

`V11Core.eval` has a gap at more than `mostMaps` maps, which is where the engine stops. But a gap only says that the
evaluator gave up, and what a range or `maps` means does not depend on how many elements it has. `evalU` says what
they mean:

- `a..b` and `a..=b` are the whole numbers between their ends, ascending (`mem_rangeAll`);
- `maps(ks, vs)` is every table from `ks` to `vs`, in the order of `opMaps`.

Everything else is `evalStep` as it stands, with its fuel and its other gaps. The subsets of a set
past `mostSubsetsOf` are still a gap.

**`evalU_eval`: wherever `eval` has a value or a fault, `evalU` has the same one.** So `evalU` can only fill gaps, and
it can make no false assumption true and no fault a value.

`evalU` is a meaning and not a way to compute. `V11AssumeRules` has rules that prove what a quantifier over a range
or a comprehension over tables comes to, and none of them lists the set.
-/

namespace F0.V11
open SourceSem (Res Gap)

/-! ## The meaning -/

/-- All numbers of a range, ascending. -/
def rangeAll (a b : Int) (inclusive : Bool) : List V :=
  (List.range ((if inclusive then b + 1 else b) - a).toNat).map fun k => .int (a + Int.ofNat k)

/-- All tables from the keys to the values, in the order of `opMaps`. -/
def mapsAll (ks vs : List V) : List V := (product (ks.map fun k => vs.map (pairOf k ·))).map V.list

/-- `apply`, but a range and `maps` have no budget. -/
def applyU : Op → List V → Res V
  | .range inc => opInts fun a b => .ok (.list (rangeAll a b inc))
  | .maps => opLists fun ks vs => .ok (.list (mapsAll ks vs))
  | o => apply o

def evalStepU (p : Prog) (I : Interp) (env : List V) : Core → Res V
  | .op o args => (evals (I.ev env) args).bind (applyU o)
  | e => evalStep p I env e

def interpU (p : Prog) : Nat → Interp
  | 0 => ⟨fun _ _ => .gap .fuel, fun _ _ => .gap .fuel⟩
  | n + 1 => ⟨evalStepU p (interpU p n), runStep p (interpU p n)⟩

/-- `interpU` for compiled code, as `interpLazy`. -/
def interpULazy (p : Prog) : Nat → Interp
  | 0 => ⟨fun _ _ => .gap .fuel, fun _ _ => .gap .fuel⟩
  | n + 1 => ⟨fun env e => evalStepU p (interpULazy p n) env e, fun env a => runStep p (interpULazy p n) env a⟩

@[csimp] theorem interpU_lazy : @interpU = @interpULazy := by
  funext p n
  induction n with
  | zero => rfl
  | succ n ih => rw [interpU, interpULazy, ih]

def evalU (p : Prog) (n : Nat) : List V → Core → Res V := (interpU p n).ev

theorem mem_rangeAll {a b : Int} {v : V} : v ∈ rangeAll a b true ↔ ∃ k, a ≤ k ∧ k ≤ b ∧ v = .int k := by
  simp only [rangeAll, List.mem_map, List.mem_range, ite_true]
  constructor
  · rintro ⟨k, h, rfl⟩
    exact ⟨a + Int.ofNat k, by simp only [Int.ofNat_eq_natCast]; omega, by simp only [Int.ofNat_eq_natCast]; omega, rfl⟩
  · rintro ⟨k, h, h', rfl⟩
    exact ⟨(k - a).toNat, by omega, by simp only [Int.ofNat_eq_natCast]; congr 1; omega⟩

/-! ## Agreement -/

/-- `s` has the value or the fault of `r`, if `r` has one. -/
def Under {α} (r s : Res α) : Prop := (∃ g, r = .gap g) ∨ r = s

def Run.Under (r s : Run) : Prop := (∃ g, r = .gap g) ∨ r = s

theorem Under.rfl {α} {r : Res α} : Under r r := .inr (.refl _)

theorem Under.gap {α} {g} {s : Res α} : Under (.gap g) s := .inl ⟨g, .refl _⟩

theorem Run.Under.rfl {r : Run} : r.Under r := .inr (.refl _)

theorem Run.Under.gap {g} {s : Run} : Run.Under (.gap g) s := .inl ⟨g, .refl _⟩

theorem Under.bind {α β} {r s : Res α} {f g : α → Res β} (h : Under r s) (k : ∀ v, Under (f v) (g v)) :
    Under (r.bind f) (s.bind g) := by
  rcases h with ⟨_, rfl⟩ | rfl
  · exact .gap
  · cases r with
    | ok v => exact k v
    | fault => exact .rfl
    | gap => exact .rfl

theorem apply_under {o vs} : Under (apply o vs) (applyU o vs) := by
  cases o with
  | range inc =>
    simp only [apply, applyU]
    unfold opInts
    split
    · exact .rfl
    · exact .rfl
  | maps =>
    simp only [apply, applyU]
    unfold opLists
    split
    · unfold opMaps
      split
      · exact .rfl
      · exact .gap
    · exact .rfl
  | _ => exact .rfl

theorem evals_under {f g : Core → Res V} (h : ∀ e, Under (f e) (g e)) : ∀ es, Under (evals f es) (evals g es)
  | [] => .rfl
  | e :: es => by
    unfold evals
    rcases h e with ⟨_, k⟩ | k
    · rw [k]; exact .gap
    · rw [← k]
      split
      · rcases evals_under h es with ⟨_, k⟩ | k
        · rw [k]; exact .gap
        · rw [← k]; exact .rfl
      · exact .rfl
      · exact .gap

theorem quant_under {all} {f g : V → Res V} (h : ∀ v, Under (f v) (g v)) :
    ∀ vs, Under (quant all f vs) (quant all g vs)
  | [] => .rfl
  | v :: vs => by
    unfold quant
    rcases h v with ⟨_, k⟩ | k
    · rw [k]; exact .gap
    · rw [← k]
      split
      · split
        · exact quant_under h vs
        · exact quant_under h vs
        · exact .rfl
      · exact .rfl
      · exact .rfl
      · exact .gap

theorem first_under {f g : V → Res V} (h : ∀ v, Under (f v) (g v)) : ∀ vs, Under (first f vs) (first g vs)
  | [] => .rfl
  | v :: vs => by
    unfold first
    rcases h v with ⟨_, k⟩ | k
    · rw [k]; exact .gap
    · rw [← k]
      split
      · exact .rfl
      · exact first_under h vs
      · exact .rfl
      · exact .rfl
      · exact .gap

theorem gather_under {f g : V → Res V} (h : ∀ v, Under (f v) (g v)) : ∀ vs, Under (gather f vs) (gather g vs)
  | [] => .rfl
  | v :: vs => by
    unfold gather
    rcases h v with ⟨_, k⟩ | k
    · rw [k]; exact .gap
    · rw [← k]
      split
      · rcases gather_under h vs with ⟨_, k⟩ | k
        · rw [k]; exact .gap
        · rw [← k]; exact .rfl
      · exact .rfl
      · exact .rfl
      · exact .gap

theorem select_under {β} {f g : List V → Core → Res V} (h : ∀ env e, Under (f env e) (g env e)) {v env} :
    ∀ arms : List (Pat × Option Core × β), Under (select f v env arms) (select g v env arms)
  | [] => .rfl
  | (p, c, b) :: rest => by
    unfold select
    split
    · exact select_under h rest
    · rename_i env' _
      split
      · exact .rfl
      · rename_i c
        rcases h env' c with ⟨_, k⟩ | k
        · rw [k]; exact .gap
        · rw [← k]
          split
          · exact .rfl
          · exact select_under h rest
          · exact .rfl
          · exact .rfl
          · exact .gap

theorem elements_under {r s : Res V} (h : Under r s) : Under (elements r) (elements s) := by
  rcases h with ⟨_, rfl⟩ | rfl
  · exact .gap
  · exact .rfl

theorem Run.Under.join {a b c d : Run} (h : a.Under b) (k : c.Under d) : (a.join c).Under (b.join d) := by
  rcases h with ⟨_, rfl⟩ | rfl
  · exact .gap
  · cases a with
    | gap => exact .rfl
    | done =>
      rcases k with ⟨_, rfl⟩ | rfl
      · exact .gap
      · exact .rfl

theorem runs_under {α} {f g : α → Run} (h : ∀ v, (f v).Under (g v)) : ∀ vs, (runs f vs).Under (runs g vs)
  | [] => .rfl
  | v :: vs => (h v).join (runs_under h vs)

theorem Run.Under.after {α} {r s : Res α} {f g : α → Run} (h : F0.V11.Under r s) (k : ∀ v, (f v).Under (g v)) :
    (Run.after r f).Under (Run.after s g) := by
  rcases h with ⟨_, rfl⟩ | rfl
  · exact .gap
  · cases r with
    | ok v => exact k v
    | fault => exact .rfl
    | gap => exact .rfl

/-- Every value and fault of `I` is one of `J`. -/
structure Interp.Under (I J : Interp) : Prop where
  ev : ∀ env e, F0.V11.Under (I.ev env e) (J.ev env e)
  rn : ∀ env a, (I.rn env a).Under (J.rn env a)

theorem evalStep_under {p I J} (h : Interp.Under I J) (env e) :
    Under (evalStep p I env e) (evalStepU p J env e) := by
  have args := fun es => evals_under (h.ev env) es
  cases e with
  | op o as => exact (args as).bind fun _ => apply_under
  | con i as => exact (args as).bind fun _ => .rfl
  | list as => exact (args as).bind fun _ => .rfl
  | ite c t e =>
    simp only [evalStep, evalStepU]
    rcases h.ev env c with ⟨_, k⟩ | k
    · rw [k]; exact .gap
    · rw [← k]
      unfold onBool
      split
      · exact h.ev env t
      · exact h.ev env e
      · exact .gap
      · exact .rfl
      · exact .gap
  | let_ a b => exact (h.ev env a).bind fun v => h.ev (v :: env) b
  | call f as =>
    refine (args as).bind fun vs => ?_
    split
    · exact h.ev _ _
    · exact .rfl
  | all d b => exact (elements_under (h.ev env d)).bind fun vs => quant_under (fun v => h.ev (v :: env) b) vs
  | exists_ d b => exact (elements_under (h.ev env d)).bind fun vs => quant_under (fun v => h.ev (v :: env) b) vs
  | choose d b => exact (elements_under (h.ev env d)).bind fun vs => first_under (fun v => h.ev (v :: env) b) vs
  | collect d b =>
    exact (elements_under (h.ev env d)).bind fun vs =>
      (gather_under (fun v => h.ev (v :: env) b) vs).bind fun _ => .rfl
  | match_ e arms =>
    refine (h.ev env e).bind fun v => (select_under h.ev arms).bind fun x => ?_
    split
    · exact h.ev _ _
    · exact .rfl
  | store t e => exact (h.ev env e).bind fun _ => .rfl
  | enabled a =>
    simp only [evalStep, evalStepU]
    rcases h.rn env a with ⟨_, k⟩ | k
    · rw [k]; exact .gap
    · rw [← k]; exact .rfl
  | lit | var | unused => exact .rfl

theorem runStep_under {p I J} (h : Interp.Under I J) (env a) : (runStep p I env a).Under (runStep p J env a) := by
  have args := fun es => evals_under (h.ev env) es
  have test : ∀ {c} {t t' e e' : Unit → Run}, (t ()).Under (t' ()) → (e ()).Under (e' ()) →
      (onBool (I.ev env c) t e (.done [] true) .gap).Under (onBool (J.ev env c) t' e' (.done [] true) .gap) := by
    intro c t t' e e' yes no
    rcases h.ev env c with ⟨_, k⟩ | k
    · rw [k]; exact .gap
    · rw [← k]
      unfold onBool
      split
      · exact yes
      · exact no
      · exact .gap
      · exact .rfl
      · exact .gap
  cases a with
  | ret e => exact .after (h.ev env e) fun _ => .rfl
  | require c a =>
    exact test (t := fun _ => I.rn env a) (t' := fun _ => J.rn env a) (e := fun _ => .done [] false)
      (e' := fun _ => .done [] false) (h.rn env a) .rfl
  | let_ e a => exact .after (h.ev env e) fun v => h.rn (v :: env) a
  | ite c t e =>
    exact test (t := fun _ => I.rn env t) (t' := fun _ => J.rn env t) (e := fun _ => I.rn env e)
      (e' := fun _ => J.rn env e) (h.rn env t) (h.rn env e)
  | any d a => exact .after (elements_under (h.ev env d)) (runs_under fun v => h.rn (v :: env) a)
  | arms as => exact runs_under (h.rn env) as
  | call f as =>
    refine .after (args as) fun vs => ?_
    split
    · exact h.rn _ _
    · exact .rfl
  | bind a b =>
    simp only [runStep]
    rcases h.rn env a with ⟨_, k⟩ | k
    · rw [k]; exact .gap
    · rw [← k]
      unfold rnBind
      split
      · exact .gap
      · exact Run.Under.rfl.join (runs_under (fun w => h.rn (w :: env) b) _)
  | match_ part e arms =>
    refine .after (h.ev env e) fun v => .after (select_under h.ev arms) fun x => ?_
    split
    · exact h.rn _ _
    · exact .rfl
  | unused => exact .rfl

theorem interp_under {p} : ∀ n, Interp.Under (interp p n) (interpU p n)
  | 0 => ⟨fun _ _ => .rfl, fun _ _ => .rfl⟩
  | n + 1 => ⟨evalStep_under (interp_under n), runStep_under (interp_under n)⟩

theorem eval_under {p n env e} : Under (eval p n env e) (evalU p n env e) := (interp_under n).ev env e

/-- **Agreement**: a value or a fault of the evaluator is what the source means here. Only a gap may differ. -/
theorem evalU_eval {p n env e r} (h : eval p n env e = r) (known : ∀ g, r ≠ .gap g) : evalU p n env e = r := by
  rcases eval_under (p := p) (n := n) (env := env) (e := e) with ⟨g, k⟩ | k
  · exact absurd (h.symm.trans k) (known g)
  · exact k.symm.trans h

end F0.V11
