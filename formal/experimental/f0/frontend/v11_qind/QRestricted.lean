import QStage

namespace F0.V11.QInd
open Sym

structure Restriction where
  pairs : List FactPair
  keys : List Nat
  stages : List Stage

def refineKey (keys : List Nat) (test : Cube → Sx Bool) (c : Cube) : Sx Bool :=
  match test c with
  | .need w => match splitIndex w with
    | some i =>
      let changed := fun k => (c.casesOf k).any fun ds => ds.any fun (_,d) =>
        match test d with
        | .need z => splitIndex z != some i
        | _ => true
      match keys.find? changed with
      | some k => .need (.split k)
      | none => .need w
    | none => .need w
  | r => r

def Box.seated (b : Box) (c : Cube) (w : Sv) (r : Restriction) : Sx Bool :=
  let σ := extract c sameDepth b.shape w
  if b.dom.facts.isEmpty && delta c σ 0 b.dom.doms σ then
    .ok (c.fits σ b.shape w && r.pairs.all (keeps c σ r.pairs) &&
      r.stages.all (fun s => s.kept r.pairs c b.shape w))
  else match (b.dom.doms.zip σ).find? (fun (d,v) => !c.inDom σ d v) with
    | some (_,v) => undecided c [v]
    | _ => .ok false

def Box.passed (b : Box) (r : Restriction) (q : Prog) (j : QInd.Job) : Bool :=
  let check := fun c => after q j c (fun w => b.seated c w r)
  b.forall fun c => match (if (r.keys.all fun i => (c.value i).isNone) then refineKey r.keys check c else check c) with
    | .ok true => .ok true
    | .need w => .need w
    | _ => .ok (impossible c r.pairs)

/-- Under an inductive restriction, faulting branches can be discharged
only by proving that their source cells violate that restriction. -/
def Box.region (b : Box) (r : Restriction) (v : V) : Prop :=
  ∃ ρ, b.dom.Sat ρ ∧ Free r.pairs ρ ∧ b.shape.inst ρ = v

def Box.arrives (b : Box) (r : Restriction) (v w : V) : Prop :=
  b.region r w ∧ Stable r.stages v w

variable {b : Box} {r : Restriction} {p : Program} {f : Fairness}

theorem key_sound {keys test c} (h : refineKey keys test c = .ok true) :
    test c = .ok true := by
  unfold refineKey at h
  split at h
  · split at h <;> try contradiction
    dsimp only at h
    split at h <;> contradiction
  · assumption

theorem seated_sound {c ρ w} (base : b.dom.Sat ρ) (sat : Cube.Sat c ρ) (free : Free r.pairs ρ)
    (h : b.seated c w r = .ok true) : b.arrives r (b.shape.inst ρ) (w.inst ρ) := by
  simp only [Box.seated] at h
  split at h
  · rename_i seats
    obtain ⟨ok, levels⟩ := Bool.and_eq_true_iff.mp (Sx.ok.inj h)
    refine ⟨?_,stable sat free levels⟩
    obtain ⟨fits, step⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨empty,dom⟩ := Bool.and_eq_true_iff.mp seats
    exact ⟨_,delta_sound sat base (List.isEmpty_iff.mp empty) dom,kept_free sat free step,fits_sound sat fits⟩
  · split at h <;> try cases h
    unfold undecided at h
    split at h <;> contradiction

theorem passed_sound {ρ j q} (sat : b.dom.Sat ρ) (free : Free r.pairs ρ)
    (ok : b.passed r q j = true) : Good (j.exec q ρ) (b.arrives r (b.shape.inst ρ)) := by
  obtain ⟨c,sc,h⟩ := verified sat ok
  dsimp only at h
  split at h
  · rename_i pass
    apply after_sound (post := fun w => b.seated c w r) sc _ fun w => seated_sound sat sc free
    split at pass
    · exact key_sound pass
    · exact pass
  · contradiction
  · rw [possible sc free] at h
    cases h

end F0.V11.QInd
