import V11PastInduct
import RankSym

/-!
# Symbolic obligations for an always property

A branch of the symbolic evaluator determines the atoms and an optional strengthening.
Split only on a need from the evaluator. History cells live in the proof, outside the
state compared for `prev_distinct`.
-/

namespace F0.V11.PastInduct
open Sym

/-- For an implication, require its consequent while a field belongs to a set
of values (or its complement). Even an arbitrary proposal must pass all three checks. -/
abbrev Guard := Option (Nat × List V × Bool)

def condition : Guard → Core
  | none => .lit (.bool false)
  | some (i, vs, inside) =>
    let test := Core.op .mem [.op (.proj i) [.var 0], .lit (.list vs)]
    if inside then test else .op .not [test]

def reads (p : Prog) (c : Cube) (s : Sv) (e : Core) : Sx Bool :=
  (sev p c budget [s] e).bind (Sv.truth c)

theorem reads_sound {p : Prog} {c : Cube} {s : Sv} {e b ρ} (sat : c.Sat ρ) (h : reads p c s e = .ok b) :
    eval p budget [s.inst ρ] e = .ok (.bool b) := by
  unfold reads Sx.bind at h
  split at h <;> try contradiction
  rename_i t ok
  exact (sev_ok sat ok).trans (congrArg SourceSem.Res.ok (truth_sound sat h))

theorem bind_ok {α β} {r : Sx α} {k : α → Sx β} {b} (h : r.bind k = .ok b) :
    ∃ a, r = .ok a ∧ k a = .ok b := by
  cases r <;> first | contradiction | exact ⟨_, rfl, h⟩

def collect (j : JudgedP) (c : Cube) (s : Sv) : List Nat → Sx (Nat → Bool)
  | [] => .ok fun _ => false
  | i :: is => (reads j.table c s (.call i [.var 0])).bind fun b =>
    (collect j c s is).bind fun A => .ok fun k => if k == i then b else A k

theorem collect_sound {j : JudgedP} {c : Cube} {s : Sv} {ρ} (sat : c.Sat ρ) : ∀ {is A}, collect j c s is = .ok A →
    ∀ i ∈ is, j.truth i (s.inst ρ) = .ok (A i)
  | [], _, _, _, mem => by cases mem
  | i :: is, _, h, k, mem => by
    obtain ⟨b, hb, rest⟩ := bind_ok h
    obtain ⟨B, hB, e⟩ := bind_ok rest
    cases e
    by_cases same : k = i
    · subst k
      have call := call_at (Nat.le_refl _) (i := 0) (v := s.inst ρ) rfl (reads_sound sat hb)
      simp [JudgedP.truth, JudgedT.truth, call]
    · simpa [same] using collect_sound sat hB k ((List.mem_cons.mp mem).resolve_left same)

structure View where
  atom : Nat → Bool
  extra : Bool

def view (j : JudgedP) (g : Guard) (f : Past Nat) (s : Sv) (c : Cube) : Sx View :=
  (collect j c s f.atoms).bind fun A =>
    (reads j.table c s (condition g)).bind fun b => .ok ⟨A, b⟩

def actual (j : JudgedP) (g : Guard) (v : V) : View :=
  ⟨(j.reads · v), match eval j.table budget [v] (condition g) with
    | .ok (.bool b) => b
    | _ => false⟩

/-- For a one-position formula, taking the current state as its own predecessor
gives a state predicate. Prove it at starts and carry it across each move. -/
def View.diagonal (a : View) (f : Past Nat) : Bool :=
  (f.next a.atom true (f.first a.atom)).now

def View.allows (a : View) (f : Past Nat) (m : Memo) : Bool :=
  m.now && ((!a.extra || m.right.now) &&
    if localAt true f then a.diagonal f else pending (f.next a.atom true) (previousDepth f) m)

def View.includes (a : View) (f : Past Nat) (m : Memo) : Prop :=
  m ∈ cells a.atom f ∧ a.allows f m = true

def beginAt (j : JudgedP) (g : Guard) (f : Past Nat) (s : Sv) (c : Cube) : Sx Bool :=
  (view j g f s c).bind fun a => .ok (a.allows f (f.first a.atom))

/-- One-position formulas use just the two valuations, including the identical
pair on a stutter. Only the history rule may need to compare program states. -/
def advance (f : Past Nat) (a b : View) (same : Unit → Sx Bool) : Sx Bool :=
  if localAt true f then .ok (!a.diagonal f || b.allows f (f.next b.atom false (f.first a.atom)))
  else (if observesChange f then same () else .ok false).bind fun d => .ok ((cells a.atom f).all fun m =>
    !a.allows f m || b.allows f (f.next b.atom d m))

def stutter (j : JudgedP) (g : Guard) (f : Past Nat) (s : Sv) (c : Cube) : Sx Bool :=
  (view j g f s c).bind fun a => advance f a a (fun _ => .ok true)

def transition (j : JudgedP) (g : Guard) (f : Past Nat) (s t : Sv) (c : Cube) : Sx Bool :=
  (view j g f s c).bind fun a => (view j g f t c).bind fun b =>
    advance f a b (fun _ => c.same sameDepth s t)

theorem congr_bits {A B : Nat → Bool} {f : Past Nat} (eq : ∀ i ∈ f.atoms, A i = B i) :
    cells A f = cells B f ∧ f.first A = f.first B ∧ ∀ b m, f.next A b m = f.next B b m := by
  induction f with
  | atom i => simp [cells, Past.first, Past.next, eq i List.mem_cons_self]
  | and p q l r | or p q l r | implies p q l r | since p q l r =>
    simp only [Past.atoms, List.forall_mem_append] at eq
    obtain ⟨lc, lf, ln⟩ := l eq.1
    obtain ⟨rc, rf, rn⟩ := r eq.2
    simp [cells, Past.first, Past.next, lc, lf, ln, rc, rf, rn]
  | not p l | once p l | historically p l | previously p l | weakPreviously p l | prevDistinct p l =>
    obtain ⟨lc, lf, ln⟩ := l eq
    simp [cells, Past.first, Past.next, lc, lf, ln]

theorem view_sound {j g f s} {c : Cube} {a ρ} (sat : c.Sat ρ) (h : view j g f s c = .ok a) :
    (∀ i ∈ f.atoms, ∃ b, j.truth i (s.inst ρ) = .ok b) ∧
    (∀ i ∈ f.atoms, a.atom i = j.reads i (s.inst ρ)) ∧ a.extra = (actual j g (s.inst ρ)).extra := by
  obtain ⟨A, atoms, rest⟩ := bind_ok h
  obtain ⟨b, guard, e⟩ := bind_ok rest
  cases e
  have ok := collect_sound sat atoms
  exact ⟨fun i m => ⟨_, ok i m⟩, fun i m => by simp [JudgedP.reads, ok i m],
    by simp [actual, reads_sound sat guard]⟩

def inv (j : JudgedP) (g : Guard) (f : Past Nat) (v : V) := (actual j g v).includes f

theorem allows_congr {j : JudgedP} {g v} {f : Past Nat} {a : View}
    (eq : ∀ i ∈ f.atoms, a.atom i = j.reads i v) (extra : a.extra = (actual j g v).extra) (m : Memo) :
    a.allows f m = (actual j g v).allows f m := by
  unfold View.allows
  simp only [View.diagonal, extra, (congr_bits eq).2.1, funext ((congr_bits eq).2.2 true), actual]

theorem begin_sound {j g f s} {c : Cube} {ρ} (sat : c.Sat ρ) (h : beginAt j g f s c = .ok true) :
    inv j g f (s.inst ρ) (f.first (j.reads · (s.inst ρ))) := by
  obtain ⟨a, ha, e⟩ := bind_ok h
  obtain ⟨_, eq, extra⟩ := view_sound sat ha
  refine ⟨first_mem (fun _ _ => rfl), ?_⟩
  have ok := Sx.ok.inj e
  rwa [(congr_bits eq).2.1, allows_congr eq extra] at ok

theorem advance_sound {j : JudgedP} {g} {f : Past Nat} {v w : V} {a b : View} (left : ∀ i ∈ f.atoms, a.atom i = j.reads i v)
    (right : ∀ i ∈ f.atoms, b.atom i = j.reads i w) (l : a.extra = (actual j g v).extra)
    (r : b.extra = (actual j g w).extra)
    {same : Unit → Sx Bool} (agrees : ∀ d, same () = .ok d → v.same w = d)
    (ok : advance f a b same = .ok true) :
    Keeps j f (inv j g f) v w := by
  intro m hm
  refine ⟨next_mem (fun _ _ => rfl) _ _, ?_⟩
  have mem : m ∈ cells a.atom f := (congr_bits left).1.symm ▸ hm.1
  have allow : a.allows f m = true := by rw [allows_congr left l]; exact hm.2
  have next : b.allows f (f.next b.atom (v.same w) m) = true := by
    unfold advance at ok
    split at ok
    · rename_i short
      rw [(local_next (B := b.atom) short mem (v.same w)).2]
      simp only [View.allows, short, ite_true, Bool.and_eq_true] at allow
      simpa only [allow.2.2, Bool.not_true, Bool.false_or] using Sx.ok.inj ok
    · obtain ⟨d, hd, e⟩ := bind_ok ok
      have step := List.all_eq_true.mp (Sx.ok.inj e) m mem
      have update : f.next b.atom (v.same w) m = f.next b.atom d m := by
        split at hd
        · rw [agrees d hd]
        · rename_i h
          have blind := Bool.eq_false_iff.mpr h
          exact (next_independent blind _).trans (next_independent blind _).symm
      rw [update]
      simpa only [allow, Bool.not_true, Bool.false_or] using step
  rwa [(congr_bits right).2.2, allows_congr right r] at next

theorem stutter_sound {j g f s} {c : Cube} {ρ} (sat : c.Sat ρ) (h : stutter j g f s c = .ok true) :
    (∀ i ∈ f.atoms, ∃ b, j.truth i (s.inst ρ) = .ok b) ∧ Keeps j f (inv j g f) (s.inst ρ) (s.inst ρ) := by
  obtain ⟨a, ha, e⟩ := bind_ok h
  obtain ⟨answers, eq, extra⟩ := view_sound sat ha
  exact ⟨answers, advance_sound eq eq extra extra (same := fun _ => .ok true)
    (fun _ hd => (same_self _).trans (Sx.ok.inj hd)) e⟩

theorem transition_sound {j g f s t} {c : Cube} {ρ} (sat : c.Sat ρ) (h : transition j g f s t c = .ok true) :
    Keeps j f (inv j g f) (s.inst ρ) (t.inst ρ) := by
  obtain ⟨a, ha, rest⟩ := bind_ok h
  obtain ⟨b, hb, rest⟩ := bind_ok rest
  obtain ⟨_, left, l⟩ := view_sound sat ha
  obtain ⟨_, right, r⟩ := view_sound sat hb
  refine advance_sound left right l r ?_ rest
  intro d hd
  have same := same_agrees (n := sameDepth) (a := s) (b := t) sat
  rw [hd] at same
  exact SourceSem.Res.ok.inj same

end F0.V11.PastInduct
