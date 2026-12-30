import V11Replay

/-!
# Ordered history witnesses (F0027)

The caller fixes the program and readers. This checks one chronological trace
of real inputs, starting with the initial state. Observation actions are absent,
as in the engine's joined witness. A repeated state still needs a real edge.

This lemma establishes neither source admission nor carrier truth. It does
no search. A rejected witness, a miss or exhaustion cannot prove unreachability.
-/

namespace F0.V11.HitChain
open SourceSem (Res)

abbrev GoalReader := V → Option V → Res Bool

/-- Position in the list binds the reader. Depth is relative to the previous
hit (initially input zero), offset is the absolute number of inputs consumed. -/
structure Hit where
  depth : Nat
  offset : Nat
  key : Option V

/-- Continue only on a clean state, retaining the evaluator's fault/gap distinction. -/
def withEdges (p : Program) (v : V) (next : List V → Res Bool) : Res Bool :=
  match p.look v with
  | .ok (ws, none) => next ws
  | .ok (_, some .stepFault) | .ok (_, some (.predicateFault _)) | .fault => .fault
  | .ok (_, some _) => .ok false
  | .gap g => .gap g

def walk (p : Program) (v : V) : List V → Res Bool
  | [] => withEdges p v fun _ => .ok true
  | w :: ws => withEdges p v fun out =>
      if mem w out then walk p w ws else .ok false

/-- Short circuit a miss, fault or gap without evaluating later readers. -/
def andThenOk (first : Res Bool) (next : Unit → Res Bool) : Res Bool :=
  match first with
  | .ok true => next ()
  | other => other

/-- A zero-depth segment reuses its seed. The last hit must end the trace. -/
def observe (xs : List V) (i : Nat) : List GoalReader → List Hit → Res Bool
  | [], [] => .ok (Nat.beq (i + 1) xs.length)
  | goal :: goals, hit :: hits =>
    if hit.offset = i + hit.depth then
      match xs[i + hit.depth]? with
      | none => .ok false
      | some v =>
        andThenOk (goal v hit.key) fun _ => observe xs (i + hit.depth) goals hits
    else .ok false
  | _, _ => .ok false

def check (p : Program) (goals : List GoalReader) (xs : List V) (hits : List Hit) : Res Bool :=
  match xs with
  | [] => .ok false
  | v :: vs =>
    if hits.isEmpty then .ok false else
    if mem v p.starts then
      andThenOk (walk p v vs) fun _ => observe (v :: vs) 0 goals hits
    else .ok false

/-- Every consecutive pair in chronological order is an edge of the program. -/
def Edges (p : Program) (v : V) : List V → Prop
  | [] => True
  | w :: ws => w ∈ p.edges v ∧ Edges p w ws

/-- One actual read per goal in order, with no unmatched goals or extra hits. -/
def Ordered (xs : List V) (i : Nat) : List GoalReader → List Hit → Prop
  | [], [] => i + 1 = xs.length
  | goal :: goals, hit :: hits =>
    hit.offset = i + hit.depth ∧
    (∃ v, xs[i + hit.depth]? = some v ∧ goal v hit.key = .ok true) ∧
    Ordered xs (i + hit.depth) goals hits
  | _, _ => False

variable {p : Program} {v : V} {xs : List V}

theorem withEdges_sound {next : List V → Res Bool} (h : withEdges p v next = .ok true) :
    p.diagnostic v = .ok none ∧ next (legal.steps p v) = .ok true := by
  unfold withEdges at h
  unfold Program.diagnostic legal.steps
  cases e : p.look v with
  | fault => rw [e] at h; cases h
  | gap g => rw [e] at h; cases h
  | ok pair =>
    rcases pair with ⟨out, failure⟩
    rw [e] at h
    cases failure with
    | none => exact ⟨rfl, h⟩
    | some f => cases f <;> cases h

/-- Extend an already justified reverse prefix through all remaining inputs. -/
theorem walk_sound {vs prev : List V} (path : p.path (v :: prev)) (h : walk p v vs = .ok true) :
    p.path (vs.reverse ++ (v :: prev)) ∧ Edges p v vs ∧
    ∀ w ∈ v :: vs, p.diagnostic w = .ok none := by
  induction vs generalizing v prev with
  | nil =>
    rw [walk] at h
    exact ⟨path, trivial, by simpa using (withEdges_sound h).1⟩
  | cons w ws ih =>
    rw [walk] at h
    obtain ⟨clean, step⟩ := withEdges_sound h
    change (if mem w (legal.steps p v) then walk p w ws else .ok false) = .ok true at step
    split at step
    · rename_i found
      have edge := mem_steps found
      obtain ⟨full, edges, rest⟩ := ih (v := w) (prev := v :: prev) ⟨path, edge⟩ step
      rw [List.reverse_cons, List.append_assoc]
      refine ⟨full, ⟨edge, edges⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact clean
      · exact rest x hx
    · cases step

theorem andThenOk_sound {first : Res Bool} {next : Unit → Res Bool}
    (h : andThenOk first next = .ok true) : first = .ok true ∧ next () = .ok true := by
  cases first with
  | ok b =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, h⟩
  | fault => cases h
  | gap => cases h

theorem observe_sound {i : Nat} {goals : List GoalReader} {hits : List Hit}
    (h : observe xs i goals hits = .ok true) : Ordered xs i goals hits := by
  induction goals generalizing i hits with
  | nil =>
    cases hits with
    | nil =>
      rw [observe] at h
      exact Nat.eq_of_beq_eq_true (Res.ok.inj h)
    | cons =>
      change Res.ok false = Res.ok true at h
      cases h
  | cons goal goals ih =>
    cases hits with
    | nil =>
      change Res.ok false = Res.ok true at h
      cases h
    | cons hit hits =>
      rw [observe] at h
      split at h
      · rename_i offset
        split at h
        · cases h
        · rename_i v atIndex
          obtain ⟨yes, rest⟩ := andThenOk_sound h
          exact ⟨offset, ⟨v, atIndex, yes⟩, ih rest⟩
      · cases h

theorem check_sound {goals : List GoalReader} {hits : List Hit}
    (h : check p goals xs hits = .ok true) :
    hits ≠ [] ∧ p.path xs.reverse ∧
    (∃ v vs, xs = v :: vs ∧ v ∈ p.starts ∧ Edges p v vs) ∧
    (∀ w ∈ xs, p.diagnostic w = .ok none) ∧ Ordered xs 0 goals hits := by
  cases xs with
  | nil => cases h
  | cons v vs =>
    simp only [check] at h
    split at h
    · cases h
    · rename_i nonempty
      split at h
      · rename_i first
        obtain ⟨walked, reads⟩ := andThenOk_sound h
        have start := mem_iff.mp first
        obtain ⟨path, edges, clean⟩ := walk_sound (prev := []) (v := v) (p := p) start walked
        rw [List.reverse_cons]
        exact ⟨fun e => nonempty (by subst hits; rfl), path,
          ⟨v, vs, rfl, start, edges⟩, clean, observe_sound reads⟩
      · cases h

end F0.V11.HitChain
