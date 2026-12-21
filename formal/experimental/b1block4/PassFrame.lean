import ScalarGlobals
import SemSystem

namespace B1.V1.Pass
open Surface SourceSem

def allowedItem : Item → Bool
  | .struct _ | .impl _ | .fn _ | .model _ => true
  | _ => false

theorem original {g c h q} (s : Formed g c h q) :
    entryItems g = .ok (h.file,h.items) ∧ h.items.all allowedItem = true := by
  have hit := s.original
  unfold header at hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  split at rest <;> try contradiction
  next file eq =>
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,ok,tail⟩ := Option.bind_eq_some_iff.mp tail
    split at tail <;> try contradiction
    split at tail <;> try contradiction
    split at tail <;> try contradiction
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at tail
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := tail
    exact ⟨by simp [entryItems,eq],guard_ok.mp ok⟩

private theorem nextOK {α β} {r : Res α} {k : α → Res β} {b}
    (h : (r >>= k) = .ok b) : ∃ a, r = .ok a ∧ k a = .ok b := by
  cases r with
  | ok a => exact ⟨a,rfl,h⟩
  | _ => contradiction

private theorem noCtors {xs : List Item} (ok : xs.all allowedItem = true) :
    (xs.filterMap fun
      | .type ⟨n, [], .variant cs, _⟩ => some (n.text, cs) | _ => none) = [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨head,tail⟩ := ok
    cases a <;> first | contradiction | exact ih tail

-- Read the independent frame without assuming that it already agrees
-- with the lexical helper inventory. In particular this keeps every span.
set_option maxHeartbeats 3000000 in
theorem frame {g c h q fr} (s : Formed g c h q)
    (read : readFrame g c.model = .ok fr) :
    fr.functions = globals h.items ∧ fr.ctors = [] := by
  obtain ⟨entry,allowed⟩ := original s
  rw [readFrame,entry] at read
  have bindOK {α β} (v : α) (k : α → Res β) : (Res.ok v >>= k) = k v := rfl
  rw [bindOK] at read
  repeat' obtain ⟨_,_,read⟩ := nextOK read
  dsimp only at read
  repeat' first
    | exact (by cases Res.ok.inj read; exact ⟨rfl,noCtors allowed⟩)
    | obtain ⟨_,_,read⟩ := nextOK read
    | contradiction
    | split at read

private theorem constants {fr ctx starts} (cs) (acc) :
    evalConsts fr acc cs ≠ .inl (.ready ctx starts) ∧
    (evalConsts fr acc cs = .inr ctx → ctx.frame = fr) := by
  induction cs generalizing acc with
  | nil => simp [evalConsts]; intro h; cases h; rfl
  | cons c cs ih =>
    rw [evalConsts]
    dsimp only
    repeat' first | exact ih _ | split | solve | simp

private theorem bounds {ctx starts} (ts) :
    checkBounds ts ≠ some (.ready ctx starts) := by
  induction ts with
  | nil => simp [checkBounds]
  | cons t ts ih =>
    rcases t with ⟨kind,sp⟩
    cases kind <;> first | exact ih | rw [checkBounds]; split <;> first | exact ih | simp

private theorem bindings {fr ctx ready starts} (cs) :
    checkConstBounds fr ctx cs ≠ some (.ready ready starts) := by
  induction cs with
  | nil => simp [checkConstBounds]
  | cons c cs ih =>
    rcases c with ⟨k,i,e⟩
    rw [checkConstBounds]
    repeat' first | exact ih | split | solve | simp

private theorem assumptions {ctx ready starts} (as) :
    checkAssumptions ctx as ≠ some (.ready ready starts) := by
  induction as with
  | nil => simp [checkAssumptions]
  | cons a as ih =>
    rcases a with ⟨occ,f⟩
    rw [checkAssumptions]
    split <;> first | exact ih | simp

private theorem loadFrame {g m ctx starts} (ready : load g m = .ready ctx starts) :
    readFrame g m = .ok ctx.frame := by
  unfold load at ready
  split at ready <;> try contradiction
  next fr read =>
    split at ready
    · next l eq =>
      cases ready
      exact absurd eq (constants _ _).1
    next c eq =>
      have same : c.frame = fr := (constants (ctx := c) (starts := starts) _ _).2 eq
      split at ready
      · next l hit =>
        cases ready
        cases a : checkBounds (boundTypes fr) with
        | some r =>
          rw [a] at hit
          cases hit
          exact absurd a (bounds _)
        | none =>
          rw [a] at hit
          cases b : checkConstBounds fr c (constOrder fr.consts) with
          | some r =>
            simp [Option.orElse,b] at hit
            subst r
            exact absurd b (bindings _)
          | none =>
            simp [Option.orElse,b] at hit
            exact absurd hit (assumptions _)
      · split at ready <;> try contradiction
        cases ready
        rw [same,read]

theorem loaded {g c h q ctx starts} (s : Formed g c h q)
    (ready : load g c.model = .ready ctx starts) :
    ctx.frame.functions = globals (schedule h).items ∧ ctx.frame.ctors = [] := by
  rw [free_order]
  exact frame s (loadFrame ready)

end B1.V1.Pass
