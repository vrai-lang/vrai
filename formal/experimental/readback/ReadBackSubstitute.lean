import ReadBackReference
namespace SourceSem.EffectLink
open Composed SourceSem SourceSem.Fixtures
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

/-- Split only verification of conjunctions. No worlds are discarded. -/
private theorem halves {α} {xs : List α} {f : α → Bool}
    (l : (xs.take (xs.length / 2)).all f = true)
    (r : (xs.drop (xs.length / 2)).all f = true) : xs.all f = true := by
  have h := List.all_append (xs := xs.take (xs.length / 2)) (ys := xs.drop (xs.length / 2)) (f := f)
  rw [List.take_append_drop,l,r] at h
  exact h

private def loadWitness :
    Option {v : Ctx × List Val // load writeRead "tail" = .ready v.1 v.2} :=
  match load writeRead "tail" with
  | .ready ctx starts => some ⟨(ctx,starts),rfl⟩
  | _ => none

private def selected := loadWitness.get (by decide +kernel)

theorem tailCorresponds_true : tailCorresponds = true := by
  rw [tailCorresponds,selected.property]
  rw [Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  apply halves <;> apply halves <;> decide +kernel

abbrev tailSpec := model.toSpec (Handler.keyed tail) tailInit

/-- **The source guarantee, by substitution**: the source model `tail` is safe. The property
comes from `tail_reads_back`, which comes from `mem_reads_back`; the reachability induction is
`EffectTransfer.transfer_safe`, and this proof supplies only its premises: the box `box`, the
encoder `enc tailV`, the checked correspondence, and `P w := w.1.got = w.1.want`. -/
theorem tail_source_safe : Safe writeRead "tail" := by
  have hc := tailCorresponds_true
  have hb := boxClosed_true
  unfold tailCorresponds at hc
  unfold boxClosed at hb
  split at hc
  · rename_i ctx starts e
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc hb
    obtain ⟨hs, hc⟩ := hc
    obtain ⟨hi, hb⟩ := hb
    have hall : ∀ w ∈ box, ∀ k ∈ model.labels, (outs tail k w).all isOk = true :=
      fun w hw k hk => List.all_eq_true.2 fun o ho => (hb w hw k hk o ho).1
    refine EffectTransfer.transfer_safe writeRead "tail" tailSpec box (enc tailV)
      (fun w => w.1.got = w.1.want) e ?_ ?_ ?_ ?_ ?_
    · intro v hv
      rw [hs, List.mem_singleton] at hv
      exact ⟨initTail, inBox_mem hi, ⟨rfl, fun _ => rfl⟩, hv.symm⟩
    · intro w hw w' hn
      obtain ⟨k, hk, ⟨a, hr⟩⟩ := (EModel.toSpec_next _ _ _ _ _).1 hn
      obtain ⟨_, he, hm⟩ := (mem_isOk (hall w hw k hk)).1 hr
      cases he
      exact inBox_mem (hb w hw k hk _ hm).2
    · intro w hw u hu
      obtain ⟨o, hom, he⟩ := List.mem_map.1 ((hc w hw).1 u hu)
      obtain ⟨k, hk, hko⟩ := List.mem_flatMap.1 hom
      have hok := (hb w hw k hk o hko).1
      cases o with
      | none => simp [isOk] at hok
      | some o =>
        cases o with
        | err _ _ => simp [isOk] at hok
        | ok a w' =>
          cases a
          exact ⟨w', (EModel.toSpec_next _ _ _ _ _).2
            ⟨k, hk, ⟨(), (mem_isOk (hall w hw k hk)).2 ⟨w', rfl, hko⟩⟩⟩, he⟩
    · intro w hw hP
      exact ((hc w hw).2).2 hP
    · intro b hbeh i
      exact tail_reads_back b hbeh i
  · cases hc
end SourceSem.EffectLink
