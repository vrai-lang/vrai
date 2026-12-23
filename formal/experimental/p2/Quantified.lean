import Lean.Elab.Command
import SpockIR.Den
import Lean.Util.CollectAxioms

/-! Ordered terminal expansion for guarded leaf actions. No search or set quotient. -/
namespace F0029.Quantified
open SpockIR Composed
set_option Elab.async false

structure Arm where
  guard : Expr
  value : Expr

def Arm.step (b : Arm) : Step := .ite b.guard (.yield b.value) .stop

def test (S : Sem) (ρ : Env) (b : Arm) : M Bool := do
  (← S.eval ρ b.guard).asBool

abbrev Event := Option (Out Val Err Unit)

def finish : M Val → Event
  | .ok v => some (.ok () v)
  | .error e => some (.err e default)

def events (S : Sem) (ρ : Env) (b : Arm) : Outs :=
  match test S ρ b with
  | .error e => [some (.err e default)]
  | .ok false => []
  | .ok true => [finish (S.eval ρ b.value)]

theorem arm_outs (S : Sem) (ρ : Env) (b : Arm) :
    outs (stepD S ρ b.step) = events S ρ b := by
  rw [Arm.step, stepD]
  change outs (Prog.lift (test S ρ b) _) = _
  unfold events
  cases test S ρ b with
  | error => rfl
  | ok v =>
    cases v
    · simp only [Prog.lift, Bool.false_eq_true, ↓reduceIte, stepD]; rfl
    · simp only [Prog.lift, ↓reduceIte, stepD]
      cases S.eval ρ b.value <;> rfl

theorem choice (S : Sem) (ρ : Env) (bs : List Step) :
    outs (stepD S ρ (.any bs)) = bs.flatMap fun b => outs (stepD S ρ b) := by
  rw [stepD]
  induction bs with
  | nil => rw [anyD]; rfl
  | cons b bs ih =>
    rw [anyD, Prog.or, outs, Prog.eval_oneOf]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
    rw [← ih]
    rfl

theorem local_read (n : Nat) (c : Ctx) (fuel : Nat) (ρ : Env) (l : LocalId) (ty : TyId)
    (hl : l < ρ.size) (v : Val) :
    (semAt (n+1) c fuel).eval (ρ.put l v) (.mk (.local_ l) ty) = .ok v := by
  simp [semAt, evalF, Env.put, Array.set!, hl]
  rfl

/-- Recover the exact body, including the single-guard case without an outer choice. -/
def body : List Arm → Step
  | [b] => b.step
  | bs => .any (bs.map Arm.step)

theorem body_outs (S : Sem) (ρ : Env) (bs : List Arm) :
    outs (stepD S ρ (body bs)) = bs.flatMap (events S ρ) := by
  unfold body
  split
  · simp [arm_outs]
  · rw [choice, List.flatMap_map]
    simp [arm_outs]

structure Site where
  target : ActionId
  call : Nat × Nat × Nat
  receiver : Nat × Nat × Nat
  argument : Nat × Nat × Nat
  deriving DecidableEq

structure Leaf where
  site : Site
  result : LocalId
  ty : TyId
  args : List Expr
  arms : List Arm

def Leaf.source (a : Leaf) : Step :=
  .bind a.result a.site.target a.args (.yield (.mk (.local_ a.result) a.ty))

def resume (S : Sem) (ρ : Env) (a : Leaf) : Event → Outs
  | some (.ok () v) =>
    outs (stepD S (ρ.put a.result v) (.yield (.mk (.local_ a.result) a.ty)))
  | some (.err e _) => [some (.err e default)]
  | none => [some (.err unlistedErr default)]

theorem resume_events (S T : Sem) (ρ σ : Env) (a : Leaf) (b : Arm)
    (h : ∀ v, S.eval (ρ.put a.result v) (.mk (.local_ a.result) a.ty) = .ok v) :
    (events T σ b).flatMap (resume S ρ a) = events T σ b := by
  unfold events
  cases test T σ b with
  | error => rfl
  | ok x =>
    cases x
    · rfl
    · cases T.eval σ b.value with
      | error => rfl
      | ok v =>
        simp only [finish, List.flatMap_cons, List.flatMap_nil, List.append_nil, resume, stepD, h]
        rfl

/-- Discharge the actual call and continuation, including the extra level of nesting. -/
theorem original (n : Nat) (c : Ctx) (fuel : Nat) (ρ : Env) (a : Leaf) (vs : List Val)
    (act : Action) (ha : c.prog.actions[a.site.target]? = some act)
    (hp : vs.length = act.params) (hs : act.params ≤ act.locals.length)
    (hb : act.body = body a.arms) (hl : a.result < ρ.size)
    (hv : (semAt (n+1) c fuel).evals ρ a.args = .ok vs) :
    outs (stepD (semAt (n+1) c fuel) ρ a.source) =
      a.arms.flatMap (events (semAt n c fuel) (Env.ofArgs vs act.locals.length)) := by
  rw [outs, Leaf.source, eval_stepD_bind hv]
  change (outsF (n+1) c fuel a.site.target vs).flatMap (resume (semAt (n+1) c fuel) ρ a) = _
  rw [outsF_succ, actionD, ha]
  simp [hp, Nat.not_lt.mpr hs, hb]
  rw [body_outs, List.flatMap_assoc]
  congr 1
  funext b
  exact resume_events _ _ _ _ _ b (local_read n c fuel ρ _ _ hl)

/-- Disjunct number counts *syntax*, including disabled arms. It is not the
    position in the list of successful outputs. -/
abbrev Named := Site × Val × Nat × Event

def named (site : Site) (key : Val) (S : Sem) (ρ : Env) (bs : List Arm) : List Named :=
  bs.zipIdx.flatMap fun (b,i) => (events S ρ b).map fun o => (site,key,i,o)

def erase (es : List Named) : Outs := es.map (·.2.2.2)

theorem projection (site : Site) (key : Val) (S : Sem) (ρ : Env) (bs : List Arm) :
    erase (named site key S ρ bs) = bs.flatMap (events S ρ) := by
  simp [erase, named, List.map_flatMap, List.map_map, Function.comp_def]
  simpa using (List.flatMap_map (f := Prod.fst) (g := events S ρ) (l := bs.zipIdx)).symm

private theorem flat_eq {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

/-- Only primitive guard and enabled expression reads must agree between
    the callee and expanded frames. No premise on calls, yields or ordering. -/
def Reads (S T : Sem) (ρ σ : Env) (b : Arm) : Prop :=
  S.eval ρ b.guard = T.eval σ b.guard ∧
  (test S ρ b = .ok true → S.eval ρ b.value = T.eval σ b.value)

theorem preserves_names (site kept : Site) (key : Val) (S T : Sem) (ρ σ : Env)
    (bs : List Arm) (hs : kept = site)
    (hr : ∀ b ∈ bs, Reads S T ρ σ b) :
    named site key S ρ bs = named kept key T σ bs := by
  subst kept
  unfold named
  apply flat_eq
  rintro ⟨b,i⟩ h
  have ⟨hg,hv⟩ := hr b (List.fst_mem_of_mem_zipIdx h)
  have ht : test S ρ b = test T σ b := by simp [test,hg]
  simp only [events]
  rw [← ht]
  cases he : test S ρ b with
  | error => rfl
  | ok x =>
    cases x
    · rfl
    · rw [hv he]

theorem both_enabled (site : Site) (key : Val) (S : Sem) (ρ : Env) (a b : Arm)
    (ha : test S ρ a = .ok true) (hb : test S ρ b = .ok true) :
    named site key S ρ [a,b] =
      [(site,key,0,finish (S.eval ρ a.value)), (site,key,1,finish (S.eval ρ b.value))] := by
  simp [named, events, ha, hb, List.zipIdx_cons]

theorem quantified (S T : Sem) (ρ σ : Env) (l : LocalId) (d : Domain)
    (src dst : List Step) (keys : List Val) (hd : S.domain ρ d = .ok keys)
    (he : T.domain σ d = .ok keys) (hlen : src.length = dst.length)
    (h : ∀ k ∈ keys, ∀ (i : Nat) (hi : i < src.length),
      outs (stepD S (ρ.put l k) src[i]) =
      outs (stepD T (σ.put l k) (dst[i]'(by omega)))) :
    outs (stepD S ρ (.oneOf l d (.any src))) =
    outs (stepD T σ (.oneOf l d (.any dst))) := by
  conv => lhs; rw [stepD]
  conv => rhs; rw [stepD]
  simp only [hd, he, Prog.lift, outs, Prog.eval_oneOf]
  apply flat_eq
  intro k hk
  change outs (stepD _ _ (.any src)) = outs (stepD _ _ (.any dst))
  rw [choice, choice, List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simpa using hlen
  · intro i hi hj
    simp only [List.getElem_map]
    apply h k hk

/-- Both raw IR executions project from the same occurrence-sensitive list.
    The caller frame may be larger and the two IR programs need not be identical. -/
theorem transfer (n : Nat) (c : Ctx) (fuel : Nat) (ρ : Env) (a : Leaf)
    (state key : Val) (act : Action) (ha : c.prog.actions[a.site.target]? = some act)
    (hp : act.params = 2) (hs : act.locals.length = 2)
    (hb : act.body = body a.arms) (hl : a.result < ρ.size)
    (hv : (semAt (n+1) c fuel).evals ρ a.args = .ok [state,key])
    (T : Sem) (σ : Env) (kept : Site) (hk : kept = a.site)
    (hr : ∀ b ∈ a.arms, Reads (semAt n c fuel) T (Env.ofArgs [state,key] 2) σ b) :
    let src := named a.site key (semAt n c fuel) (Env.ofArgs [state,key] 2) a.arms
    let dst := named kept key T σ a.arms
    src = dst ∧ outs (stepD (semAt (n+1) c fuel) ρ a.source) = erase src ∧
    outs (stepD T σ (body a.arms)) = erase dst ∧
    outs (stepD (semAt (n+1) c fuel) ρ a.source) = outs (stepD T σ (body a.arms)) := by
  have eq := preserves_names _ _ key _ _ _ _ _ hk hr
  have left := original n c fuel ρ a _ act ha (by simp [hp]) (by omega) hb hl hv
  rw [hs, ← projection a.site key] at left
  have right := body_outs T σ a.arms
  rw [← projection kept key] at right
  exact ⟨eq,left,right,left.trans ((congrArg erase eq).trans right.symm)⟩

/-- The two live branches may return equal values, distinct values or
    faults in either position. The expanded arm keeps its source occurrence. -/
theorem pair_exact (n : Nat) (c : Ctx) (fuel : Nat) (ρ : Env) (a : Leaf)
    (state key : Val) (act : Action) (ha : c.prog.actions[a.site.target]? = some act)
    (hp : act.params = 2) (hs : act.locals.length = 2)
    (hb : act.body = body a.arms) (hl : a.result < ρ.size)
    (hv : (semAt (n+1) c fuel).evals ρ a.args = .ok [state,key])
    (T : Sem) (σ : Env) (kept : Site) (hk : kept = a.site)
    (hr : ∀ b ∈ a.arms, Reads (semAt n c fuel) T (Env.ofArgs [state,key] 2) σ b)
    (x y : Arm) (hh : a.arms = [x,y])
    (hx : test (semAt n c fuel) (Env.ofArgs [state,key] 2) x = .ok true)
    (hy : test (semAt n c fuel) (Env.ofArgs [state,key] 2) y = .ok true) :
    let result := fun b : Arm => finish ((semAt n c fuel).eval (Env.ofArgs [state,key] 2) b.value)
    named kept key T σ a.arms = [(a.site,key,0,result x),(a.site,key,1,result y)] ∧
    outs (stepD (semAt (n+1) c fuel) ρ a.source) = [result x,result y] ∧
    outs (stepD T σ (body a.arms)) = [result x,result y] := by
  obtain ⟨same,left,right,_⟩ := transfer n c fuel ρ a state key act ha hp hs hb hl hv T σ kept hk hr
  rw [← same] at right ⊢
  rw [hh, both_enabled _ _ _ _ _ _ hx hy] at left right ⊢
  exact ⟨rfl,left,right⟩

/-- Equal values still have two different occurrences. Moving a fault across
    a success changes the raw observation even if collect reports the same error. -/
theorem controls (s t : Site) (k v : Val) (e : Err) (hne : s ≠ t) :
    let x : Named := (s,k,0,finish (.ok v))
    let y : Named := (s,k,1,finish (.ok v))
    let f := finish (.error e)
    [x,y] ≠ [y,x] ∧ erase [x,y] ≠ erase [x] ∧
    [x,y] ≠ [(t,k,0,finish (.ok v)),y] ∧
    [finish (.ok v),f] ≠ [f,finish (.ok v)] := by
  simp [erase,finish,hne]

#print axioms pair_exact
#print axioms transfer
#print axioms both_enabled
#print axioms quantified
#print axioms controls
run_cmd do
  for root in [``pair_exact, ``transfer, ``both_enabled, ``quantified, ``controls] do
    let axs ← Lean.collectAxioms root
    unless axs.all (fun a => [``propext, ``Quot.sound, ``Classical.choice].contains a) do
      throwError "unexpected axiom for {root}"

end F0029.Quantified
