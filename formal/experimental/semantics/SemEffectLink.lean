import SemEffectControls
import Composed.EffectSubst
import Composed.EffectKeyed

/-!
# Effects pilot: the write-then-read source model meets handler substitution

`fixtures/write_read.spock` is written against the `Log` interface and bound three ways. This
module states it as a Composed `EModel` with one `Log` instance per key (`Handler.keyed`), binds
the three handlers, and connects the two developments:

* `mem_agrees`: the source start is the encoded initial world, and on every state of the
  source closure of `mem` the source successors are exactly the encoded outcomes of the
  Composed actions bound to `Mem`, computed by `Act.eval` and certified complete by
  `eval_exact`. The source semantics and the Composed model take the same steps.
  `tail_zero_agree` checks `Tail` and `Zero` against their source models the same way.
* `step_frame`: under any handler, a step at one key leaves every other key's instance as it
  was (`keyed_frame_prog`).
* `mem_reads_back`: every behaviour of `M[Mem]` reads back what it wrote. The proof is an
  inductive invariant whose states are those of the source closure, decoded.
* `tail_sim`, `tail_reads_back`: `Tail` simulates `Mem` (`HSim`), so `obs_subst_safety` carries
  the same proof to every behaviour of `M[Tail]`, with no new proof about the protocol.
* `zero_no_sim`: `Zero` violates the property on a two-state behaviour of `M[Zero]`, so no
  relation makes it simulate `Mem` from the initial instances. The substitution theorem is not
  vacuous here.

The Composed model is written by hand from the source, as `Examples/TokenRing.lean` is; what is
checked is `mem_agrees`, not the transcription.
-/

namespace SourceSem.EffectLink

open Composed SourceSem SourceSem.Fixtures SourceSem.EffectControls

/-- The `Log` interface. `new` is the initial instance; `append` returns only the next
instance, so it is an operation with no result. -/
inductive LogOp : Type → Type where
  | append (x : Int) : LogOp Unit
  | last : LogOp Int

abbrev Node := Fin 2

abbrev Ops := Keyed Node LogOp

/-- The workload's own state: everything but the instances. -/
structure Work where
  round : Int
  got : Int
  want : Int
  deriving DecidableEq

/-- `write_read(self, k)`: write `round + 1` at `k`, read `k` back. -/
def model : EModel Ops Work Unit Node where
  init w := w = ⟨0, 0, 0⟩
  labels := [0, 1]
  acts k :=
    .bind (.act Act.get) fun w =>
    .bind (.act (Act.assume (w.round < 3))) fun _ =>
    .bind (.op (k, .append (w.round + 1))) fun _ =>
    .bind (.op (k, .last)) fun x =>
    .act (Act.set ⟨w.round + 1, x, w.round + 1⟩)

/-- `Mem`: every entry, the last one read. -/
def mem : Handler LogOp (List Int) Unit := fun _ c => match c with
  | .append x => Act.modify (· ++ [x])
  | .last => Act.det fun s => .ok (s.getLast?.getD 0) s

/-- `Tail`: only the last entry. -/
def tail : Handler LogOp Int Unit := fun _ c => match c with
  | .append x => Act.set x
  | .last => Act.get

/-- `Zero`: counts writes and reads 0. -/
def zero : Handler LogOp Int Unit := fun _ c => match c with
  | .append _ => Act.modify (· + 1)
  | .last => Act.pure 0

abbrev W (τ : Type) := Work × (Node → τ)

/-! ## The source states, decoded -/

def memV (l : List Int) : Val := .record "Mem" ["entries"] (.ofList [.seq (.ofList (l.map .int))])

def intV (t : String) (f : String) (z : Int) : Val := .record t [f] (.ofList [.int z])

/-- A world as a source state, its instances encoded by `logV`. -/
def enc {τ : Type} (logV : τ → Val) (w : W τ) : Val :=
  .record "State" ["round", "got", "want", "logs"]
    (.ofList [.int w.1.round, .int w.1.got, .int w.1.want,
      .map (.ofList [node 0, node 1]) (.ofList [logV (w.2 0), logV (w.2 1)])])

def encMem := enc memV

def ints : List Val → Option (List Int)
  | [] => some []
  | .int z :: vs => (ints vs).map (z :: ·)
  | _ => none

def decLog : Val → Option (List Int)
  | .record "Mem" ["entries"] vs => match vs.toList with
    | [.seq xs] => ints xs.toList
    | _ => none
  | _ => none

def decInt (t f : String) : Val → Option Int
  | .record t' [f'] vs => if t' = t ∧ f' = f then
      match vs.toList with | [.int z] => some z | _ => none
    else none
  | _ => none

/-- A source state as a world, its instances decoded by `decLog`. -/
def dec {τ : Type} (decLog : Val → Option τ) : Val → Option (W τ)
  | .record "State" ["round", "got", "want", "logs"] vs => match vs.toList with
    | [.int r, .int g, .int x, .map ks ls] =>
      if ks.toList = [node 0, node 1] then
        match ls.toList with
        | [a, b] => do
          let la ← decLog a
          let lb ← decLog b
          pure (⟨r, g, x⟩, fun i => if i = 0 then la else lb)
        | _ => none
      else none
    | _ => none
  | _ => none

def decMem := dec decLog

/-- Two keyed worlds agree, compared at both keys. -/
def weq {τ : Type} [DecidableEq τ] (a b : W τ) : Bool :=
  decide (a.1 = b.1) && decide (a.2 0 = b.2 0) && decide (a.2 1 = b.2 1)

theorem weq_eq {τ : Type} [DecidableEq τ] {a b : W τ} (h : weq a b = true) : a = b := by
  simp only [weq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine Prod.ext h1 (funext fun i => ?_)
  match i with
  | ⟨0, _⟩ => exact h2
  | ⟨1, _⟩ => exact h3

/-- The source closure of `mem`, and its states decoded. -/
def S : List Val := closureOf writeRead "mem" 64

def T : List (W (List Int)) := S.filterMap decMem

/-- The outcomes of the bound action `k` from `w`, as `Act.eval` lists them. -/
def outs {τ : Type} (h : Handler LogOp τ Unit) (k : Node) (w : W τ) :
    List (Option (Out (W τ) Unit Unit)) :=
  Act.eval 0 (model.bound (Handler.keyed h) k) w

def isOk {σ : Type} : Option (Out σ Unit Unit) → Bool
  | some (.ok _ _) => true
  | _ => false

def okState {σ : Type} (d : σ) : Option (Out σ Unit Unit) → σ
  | some (.ok _ w) => w
  | _ => d

/-! ## The link -/

/-- From each state of the source closure: it decodes and encodes back, the Composed search
never gives up and never fails, and its outcomes, encoded, are the source successors. -/
def agreeAt {τ : Type} (h : Handler LogOp τ Unit) (e : τ → Val) (d : Val → Option τ) (ctx : Ctx)
    (v : Val) : Bool :=
  match dec d v with
  | none => false
  | some w =>
    let os := model.labels.flatMap fun k => outs h k w
    decide (enc e w = v) && os.all isOk &&
      (os.map fun o => enc e (okState w o)).all (· ∈ successors ctx v) &&
      (successors ctx v).all (· ∈ os.map fun o => enc e (okState w o))

/-- The source model `m` and the Composed model bound to `h` take the same steps on the
source closure, from the same start: the source's one start state is the encoded initial
world `w0`. -/
def agrees {τ : Type} (m : String) (h : Handler LogOp τ Unit) (e : τ → Val) (d : Val → Option τ)
    (w0 : W τ) (n : Nat) : Bool :=
  match load writeRead m with
  | .ready ctx starts => decide (starts = [enc e w0]) && (closureOf writeRead m n).all (agreeAt h e d ctx)
  | _ => false

def initMem : W (List Int) := (⟨0, 0, 0⟩, fun _ => [])

def initTail : W Int := (⟨0, 0, 0⟩, fun _ => 0)

def tailV := intV "Tail" "last"

def zeroV := intV "Zero" "writes"

theorem agrees_true : agrees "mem" mem memV decLog initMem 64 = true := by decide +kernel

/-- `Tail` and `Zero` are checked against their source models the same way, over their 13
and 10 source states. -/
theorem tail_zero_agree :
    agrees "tail" tail tailV (decInt "Tail" "last") initTail 64 = true ∧
    agrees "zero" zero zeroV (decInt "Zero" "writes") initTail 64 = true := by
  decide +kernel

theorem mem_isOk {τ : Type} {h : Handler LogOp τ Unit} {k : Node} {w : W τ}
    (hk : (outs h k w).all isOk = true) {o : Out (W τ) Unit Unit} :
    (model.bound (Handler.keyed h) k).Run w o ↔ ∃ w', o = .ok () w' ∧ some o ∈ outs h k w := by
  have hn : none ∉ outs h k w := fun hn => by
    have := List.all_eq_true.1 hk _ hn
    simp [isOk] at this
  constructor
  · intro hr
    have hm := (Act.eval_exact hn o).2 hr
    have := List.all_eq_true.1 hk _ hm
    cases o with
    | ok a w' => exact ⟨w', rfl, hm⟩
    | err e s => simp [isOk] at this
  · rintro ⟨w', rfl, hm⟩
    exact (Act.eval_exact hn _).1 hm

/-- **The source semantics and the Composed model take the same steps**, on every state of
the source closure: a step of `M[Mem]` from a decoded state is a source successor, encoded,
and every source successor is one. -/
theorem mem_agrees :
    ∃ ctx starts, load writeRead "mem" = .ready ctx starts ∧ starts = [encMem initMem] ∧
      ∀ v ∈ S, ∃ w, decMem v = some w ∧ encMem w = v ∧
        (∀ w', model.toSpec (Handler.keyed mem) (fun _ => True) |>.next w w' →
          encMem w' ∈ successors ctx v) ∧
        (∀ u ∈ successors ctx v, ∃ w', (model.toSpec (Handler.keyed mem) (fun _ => True)).next w w' ∧
          encMem w' = u) := by
  have h := agrees_true
  unfold agrees at h
  split at h
  · rename_i ctx starts e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨ctx, starts, e, h.1, fun v hv => ?_⟩
    have ha := List.all_eq_true.1 h.2 v hv
    unfold agreeAt at ha
    split at ha
    · cases ha
    · rename_i w hw
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha
      obtain ⟨⟨⟨henc, hok⟩, hfw⟩, hbw⟩ := ha
      have hokk : ∀ k ∈ model.labels, (outs mem k w).all isOk = true := fun k hk =>
        List.all_eq_true.2 fun o ho => hok o (List.mem_flatMap.2 ⟨k, hk, ho⟩)
      refine ⟨w, hw, henc, fun w' hn => ?_, fun u hu => ?_⟩
      · obtain ⟨k, hk, ⟨a, hr⟩⟩ := (EModel.toSpec_next _ _ _ _ _).1 hn
        obtain ⟨_, he, hm⟩ := (mem_isOk (hokk k hk)).1 hr
        cases he
        exact hfw _ (List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨k, hk, hm⟩, rfl⟩)
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (hbw u hu)
        obtain ⟨k, hk, hm⟩ := List.mem_flatMap.1 ho
        have hio := hok o ho
        cases o with
        | none => simp [isOk] at hio
        | some o =>
          cases o with
          | err _ _ => simp [isOk] at hio
          | ok a w' =>
            cases a
            exact ⟨w', (EModel.toSpec_next _ _ _ _ _).2
              ⟨k, hk, ⟨(), (mem_isOk (hokk k hk)).2 ⟨w', rfl, hm⟩⟩⟩, rfl⟩
  · cases h

/-! ## The protocol proof, once -/

/-- The decoded closure is an inductive invariant of `M[Mem]` on which `got = want`. -/
def invCheck : Bool :=
  T.any (weq initMem) &&
    T.all fun w => decide (w.1.got = w.1.want) &&
      model.labels.all fun k => (outs mem k w).all isOk &&
        (outs mem k w).all fun o => T.any (weq (okState w o))

theorem invCheck_true : invCheck = true := by decide +kernel

def ReadsBack {τ : Type} (b : TypedTLA.Behavior (W τ)) : Prop := ∀ i, (b i).1.got = (b i).1.want

def memInit (f : Node → List Int) : Prop := ∀ k, f k = []

theorem mem_reads_back (b : TypedTLA.Behavior (W (List Int)))
    (hb : (model.toSpec (Handler.keyed mem) memInit).IsBehavior b) : ReadsBack b := by
  have h := invCheck_true
  simp only [invCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨t0, ht0, he0⟩, hT⟩ := h
  have hinv := Spec.reachable_inv (model.toSpec (Handler.keyed mem) memInit) (Inv := fun w => w ∈ T)
    (fun w hw0 => by
      obtain ⟨hw, hI⟩ := hw0
      have : w = initMem := Prod.ext hw (funext fun k => hI k)
      rw [this, weq_eq he0]
      exact ht0)
    (fun a ha w hw o hr => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
      obtain ⟨-, hl⟩ := hT w hw
      obtain ⟨hok, hin⟩ := hl k hk
      obtain ⟨w', rfl, hm⟩ := (mem_isOk (List.all_eq_true.2 hok)).1 hr
      obtain ⟨t', ht', he⟩ := hin _ hm
      show w' ∈ T
      rw [show w' = t' from weq_eq he]
      exact ht')
    hb
  exact fun i => (hT _ (hinv i)).1

/-! ## The frame

Every operation of `write_read(k)` names `k`, so under any handler, one instance per key, a
step at `k` leaves every other key's instance as it was: `keyed_frame_prog`. -/

theorem acts_opsIn (k : Node) : Prog.OpsIn (· = k) (model.acts k) :=
  ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩⟩

theorem step_frame {τ : Type} (h : Handler LogOp τ Unit) {k j : Node} (hj : j ≠ k)
    {w : W τ} {o : Out (W τ) Unit Unit} (hr : (model.bound (Handler.keyed h) k).Run w o) :
    o.state.2 j = w.2 j := by
  obtain ⟨tr, hl⟩ := (Prog.run_handle _ _ _ _).1 hr
  exact Prog.keyed_frame_prog (acts_opsIn k) hl hj

/-! ## Substitution -/

/-- A `Tail` instance holds the last entry of the `Mem` instance it stands for. -/
def R (t : Int) (m : List Int) : Prop := t = m.getLast?.getD 0

theorem tail_sim : Prog.HSim R tail mem := by
  intro β c t m b t' hR hr
  cases c with
  | append x =>
    simp only [tail, Act.run_set] at hr
    cases hr
    exact ⟨m ++ [t'], by simp [mem, Act.modify, Act.run_det], by simp [R]⟩
  | last =>
    simp only [tail, Act.run_get] at hr
    cases hr
    exact ⟨m, by simp only [mem, Act.run_det]; rw [hR], hR⟩

def tailInit (f : Node → Int) : Prop := ∀ k, f k = 0

/-- **The same proof, another handler**: every behaviour of `M[Tail]` reads back what it
wrote, by `obs_subst_safety` from `mem_reads_back` and `tail_sim`. -/
theorem tail_reads_back (b : TypedTLA.Behavior (W Int))
    (hb : (model.toSpec (Handler.keyed tail) tailInit).IsBehavior b) : ReadsBack b :=
  EModel.obs_subst_safety model (Prog.hsim_keyed tail_sim)
    (fun f hf => ⟨fun _ => [], fun _ => rfl, fun k => by simp [R, hf k]⟩)
    (fun b' => ∀ i, (b' i).got = (b' i).want)
    (fun b₂ hb₂ i => mem_reads_back b₂ hb₂ i) hb

/-! ## The source guarantee for `Tail`, by substitution

`tail_reads_back` is about the Composed model. `tail_source_safe` brings it back to the source
model `tail`: `Safe writeRead "tail"`, with no check of the property over the source closure.
What is checked is correspondence, over a box of worlds fixed by bounds alone (`box`: round,
got and each instance in `0..=3`, and `want = round`), which contains states where the
property fails:

* `boxClosed`: the box holds the initial world and is closed under the steps of `M[Tail]`;
* `tailCorresponds`: the source starts are the encoded initial world, every source successor
  of an encoded box world is an encoded `M[Tail]` step, and the source `diagnose` reports no
  failure at an encoded box world exactly when `got = want`.

So a reachable source state is the encoding of the last world of a finite behaviour of
`M[Tail]`, where `tail_reads_back` gives `got = want`, and the predicate correspondence turns
that into `diagnose = .ok none`. -/

def range4 : List Int := [0, 1, 2, 3]

def box : List (W Int) :=
  range4.flatMap fun r => range4.flatMap fun g => range4.flatMap fun a => range4.map fun b =>
    (⟨r, g, r⟩, fun i => if i = 0 then a else b)

def inBox (w : W Int) : Bool := box.any (weq w)

theorem inBox_mem {w : W Int} (h : inBox w = true) : w ∈ box := by
  obtain ⟨t, ht, he⟩ := List.any_eq_true.1 h
  rw [weq_eq he]
  exact ht

def boxClosed : Bool :=
  inBox initTail && box.all fun w => model.labels.all fun k =>
    (outs tail k w).all fun o => isOk o && inBox (okState w o)

theorem boxClosed_true : boxClosed = true := by decide +kernel

def tailCorresponds : Bool :=
  match load writeRead "tail" with
  | .ready ctx starts =>
    decide (starts = [enc tailV initTail]) && box.all fun w =>
      let os := model.labels.flatMap fun k => outs tail k w
      (successors ctx (enc tailV w)).all (· ∈ os.map fun o => enc tailV (okState w o)) &&
        decide ((diagnose ctx (enc tailV w) = .ok none) ↔ w.1.got = w.1.want)
  | _ => false

theorem tailCorresponds_true : tailCorresponds = true := by decide +kernel

abbrev tailSpec := model.toSpec (Handler.keyed tail) tailInit

/-- A world on some behaviour of `M[Tail]`. -/
def OnBehaviour (w : W Int) : Prop := ∃ b n, tailSpec.IsBehavior b ∧ b n = w

theorem onBehaviour_init : OnBehaviour initTail :=
  ⟨fun _ => initTail, 0, ⟨⟨rfl, fun _ => rfl⟩, fun _ => Or.inr rfl⟩, rfl⟩

theorem onBehaviour_step {w w' : W Int} (h : OnBehaviour w) (hn : tailSpec.next w w') :
    OnBehaviour w' := by
  obtain ⟨b, n, hb, rfl⟩ := h
  refine ⟨fun i => if i ≤ n then b i else w', n + 1, ⟨?_, fun i => ?_⟩, ?_⟩
  · show tailSpec.init (if 0 ≤ n then b 0 else w')
    rw [ite_eq_left (Nat.zero_le n)]
    exact hb.1
  · show tailSpec.next (if i ≤ n then b i else w') (if i + 1 ≤ n then b (i + 1) else w') ∨
      (if i + 1 ≤ n then b (i + 1) else w') = (if i ≤ n then b i else w')
    by_cases h1 : i + 1 ≤ n
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
      exact hb.2 i
    · rw [ite_eq_right h1]
      by_cases h2 : i ≤ n
      · rw [ite_eq_left h2]
        have : i = n := by omega
        subst this
        exact Or.inl hn
      · rw [ite_eq_right h2]
        exact Or.inr rfl
  · show (if n + 1 ≤ n then b (n + 1) else w') = w'
    rw [ite_eq_right (by omega)]

/-- **The source guarantee, by substitution**: the source model `tail` is safe. The property
comes from `tail_reads_back`, which comes from `mem_reads_back`; this theorem adds only the
correspondence checks. -/
theorem tail_source_safe : Safe writeRead "tail" := by
  have hc := tailCorresponds_true
  have hb := boxClosed_true
  unfold tailCorresponds at hc
  unfold boxClosed at hb
  unfold Safe
  split at hc
  · rename_i ctx starts e
    rw [e]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc hb
    obtain ⟨hs, hc⟩ := hc
    obtain ⟨hi, hb⟩ := hb
    have key : ∀ v, Reachable ctx starts v → ∃ w, w ∈ box ∧ OnBehaviour w ∧ enc tailV w = v := by
      intro v hv
      induction hv with
      | start hv =>
        rw [hs, List.mem_singleton] at hv
        exact ⟨initTail, inBox_mem hi, onBehaviour_init, hv.symm⟩
      | step _ hf ih =>
        obtain ⟨w, hw, ho, rfl⟩ := ih
        obtain ⟨o, hom, he⟩ := List.mem_map.1 ((hc w hw).1 _ hf)
        obtain ⟨k, hk, hko⟩ := List.mem_flatMap.1 hom
        have hok := (hb w hw k hk o hko).1
        cases o with
        | none => simp [isOk] at hok
        | some o =>
          cases o with
          | err _ _ => simp [isOk] at hok
          | ok a w' =>
            cases a
            have hall : (outs tail k w).all isOk = true :=
              List.all_eq_true.2 fun o' ho' => (hb w hw k hk o' ho').1
            refine ⟨w', inBox_mem (hb w hw k hk _ hko).2,
              onBehaviour_step ho ((EModel.toSpec_next _ _ _ _ _).2
                ⟨k, hk, ⟨(), (mem_isOk hall).2 ⟨w', rfl, hko⟩⟩⟩), he⟩
    intro v hv
    obtain ⟨w, hw, ⟨b, n, hbeh, hbn⟩, rfl⟩ := key v hv
    have hrb := tail_reads_back b hbeh n
    rw [hbn] at hrb
    exact ((hc w hw).2).2 hrb
  · cases hc

/-! ## The control: `Zero` -/

def initZero : W Int := initTail

def zeroNext : W Int := okState initZero ((outs zero 0 initZero).headD none)

theorem zero_step_check :
    (outs zero 0 initZero).all isOk = true ∧ isOk ((outs zero 0 initZero).headD none) = true ∧
      zeroNext.1 = ⟨1, 0, 1⟩ := by
  decide +kernel

/-- The behaviour: write 1 at `a`, read 0, then stutter. -/
def zeroB : TypedTLA.Behavior (W Int) := fun i => if i = 0 then initZero else zeroNext

theorem zeroB_behaviour : (model.toSpec (Handler.keyed zero) tailInit).IsBehavior zeroB := by
  obtain ⟨hall, hhead, -⟩ := zero_step_check
  refine ⟨⟨rfl, fun _ => rfl⟩, fun i => ?_⟩
  cases i with
  | succ n => exact Or.inr (by simp [zeroB])
  | zero =>
    refine Or.inl ((EModel.toSpec_next _ _ _ _ _).2 ⟨0, by simp [model], ⟨(), ?_⟩⟩)
    have hm : some (.ok () zeroNext) ∈ outs zero 0 initZero := by
      revert hhead
      unfold zeroNext
      cases (outs zero 0 initZero) with
      | nil => simp [isOk]
      | cons o os =>
        intro hh
        cases o with
        | none => simp [isOk] at hh
        | some o =>
          cases o with
          | err _ _ => simp [isOk] at hh
          | ok a w => cases a; simp [okState]
    exact (mem_isOk hall).2 ⟨_, rfl, hm⟩

/-- **`Zero` does not stand for `Mem`.** It fails the property `Mem` keeps, on a reachable
behaviour, so no relation makes keyed `Zero` simulate keyed `Mem` from the initial
instances. -/
theorem zero_no_sim :
    ¬ ∃ Rk : (Node → Int) → (Node → List Int) → Prop,
      Prog.HSim Rk (Handler.keyed zero) (Handler.keyed mem) ∧
        ∀ f, tailInit f → ∃ g, memInit g ∧ Rk f g := by
  rintro ⟨Rk, hh, hI⟩
  have := EModel.obs_subst_safety model hh hI
    (fun b' => ∀ i, (b' i).got = (b' i).want)
    (fun b₂ hb₂ i => mem_reads_back b₂ hb₂ i) zeroB_behaviour 1
  have h3 := zero_step_check.2.2
  simp only [zeroB, show (1 : Nat) ≠ 0 from by decide, ite_false, h3] at this
  exact absurd this (by decide)

end SourceSem.EffectLink

#print axioms SourceSem.EffectLink.mem_agrees
#print axioms SourceSem.EffectLink.tail_zero_agree
#print axioms SourceSem.EffectLink.step_frame
#print axioms SourceSem.EffectLink.mem_reads_back
#print axioms SourceSem.EffectLink.tail_reads_back
#print axioms SourceSem.EffectLink.tail_source_safe
#print axioms SourceSem.EffectLink.zero_no_sim
