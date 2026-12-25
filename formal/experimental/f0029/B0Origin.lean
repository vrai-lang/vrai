import B0Source

namespace F0029.B0
open Surface Rules

/-- The declaration and body productions relate a reading to the given
    graph. In particular, no lowering result or checker state is an input. -/
def Origin (g : Graph) (m : String) (q : Reading) : Prop :=
  ∃ refs, (declarations g m).Yields (q.source,refs) ∧
    (program q.source refs).Yields q.program

def grammar (g : Graph) (m : String) : Rules Reading := do
  let (s,refs) ← declarations g m
  let p ← program s refs
  return ⟨s,p⟩

theorem grammar_iff : (grammar g m).Yields q ↔ Origin g m q := by
  unfold grammar Origin
  rw [bind_iff]
  constructor
  · rintro ⟨⟨s,rs⟩,hs,h⟩
    obtain ⟨p,hp,h⟩ := bind_iff.mp h
    change Yields (.done (Reading.mk s p)) q at h
    cases h
    exact ⟨rs,hs,hp⟩
  · rintro ⟨rs,hs,hp⟩
    exact ⟨_,hs,bind_iff.mpr ⟨_,hp,.done⟩⟩

/-- All live expression nodes, including the receiver inside a field read. -/
def liveSites : Expr → List Span
  | .mk (.field a _) s | .mk (.unary _ a) s => s :: liveSites a
  | .mk (.binary _ a b) s => s :: (liveSites a ++ liveSites b)
  | .mk _ s => [s]

def bodySites (f : FnItem) : List Span :=
  match f.body with
  | .mk _ (.mk (.struct _ _ fs _) s) _ =>
    s :: fs.flatMap fun (_,rhs) => rhs.toList.flatMap liveSites
  | .mk _ e _ => liveSites e

/-- All keys are in the single entry unit. A path and its expression
    can share a span. Two separate written references must remain distinct. -/
def references (q : Reading) : List Reference :=
  q.source.initial :: q.source.step :: q.program.requests.map Request.written

def keyGroups (q : Reading) : List (List Span) :=
  [q.source.methods.items.flatMap bodySites,
   (references q).map Reference.path,
   (references q).map Reference.expr,
   q.source.methods.items.map FnItem.span]

def key (s : Span) := (s.lo,s.hi)

def collision : List Span → Option Span
  | [] => none
  | x :: xs => if (xs.map key).contains (key x) then some x else collision xs

theorem collision_iff {xs} : collision xs = none ↔ (xs.map key).Nodup := by
  induction xs with
  | nil => simp [collision]
  | cons x xs ih =>
    rw [collision]
    split <;> simp_all

def keys (groups : List (List Span)) : Rules Unit :=
  match groups.findSome? collision with
  | some s => .stop ⟨.recordingConflict,some s⟩
  | none => .done ()

def WellFormed (q : Reading) : Prop :=
  ∀ group ∈ keyGroups q, (group.map key).Nodup

theorem keys_iff : (keys (keyGroups q)).Yields () ↔ WellFormed q := by
  unfold keys WellFormed
  simp only [← collision_iff, ← List.findSome?_eq_none_iff]
  split
  · constructor
    · intro h; cases h
    · simp_all
  · exact ⟨fun _ => by assumption, fun _ => .done⟩

def SpecB0 (g : Graph) (m : String) (q : Reading) : Prop :=
  Origin g m q ∧ WellFormed q

def source (g : Graph) (m : String) : Rules Reading := do
  let q ← grammar g m
  keys (keyGroups q)
  return q

theorem source_iff : (source g m).Yields q ↔ SpecB0 g m q := by
  unfold source SpecB0
  rw [bind_iff]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨⟨⟩,hk,h⟩ := bind_iff.mp h
    change Yields (.done p) q at h
    cases h
    exact ⟨grammar_iff.mp hp,keys_iff.mp hk⟩
  · rintro ⟨hg,hk⟩
    exact ⟨q,grammar_iff.mpr hg,bind_iff.mpr ⟨(),keys_iff.mpr hk,.done⟩⟩

theorem source_independent (g : Graph) (m : String) (outcomes : List (String × Option String)) :
    source {g with lowered := outcomes} m = source g m := rfl

end F0029.B0
