import V11OrbitOps

/-!
# One history goal at a supplied state (F0027)

The caller fixes the elaborated function table, struct layout and goal before
reading any hits. This checks a receiver and a call in that representation.
It establishes neither source admission nor carrier truth. In particular,
binding the slot and function to a source declaration is a separate obligation.
-/

namespace F0.V11.HitRead
open SourceSem (Res)

inductive Carrier where
  | field (slot : Nat)
  | keyed (slot : Nat)

def Carrier.slot : Carrier → Nat
  | .field i | .keyed i => i

structure Goal where
  prog : Prog
  layout : List Ty
  carrier : Carrier
  predicate : Nat

/-- The layout check below handles the types of keys and payloads. Here
`Shape.fits` checks the pair encoding and strictly increasing keys before
the ordinary V11 indexing operation. An absent index is a query fault. -/
def receiver : Carrier → Ty → V → Option V → Res V
  | .field _, .data _, v, none => .ok v
  | .keyed _, .map _ (.data _), .list ps, some k =>
    if Shape.fits 0 (.map .plain .plain) (.list ps) then orFault (find k ps)
    else bad "noncanonical carrier map"
  | _, _, _, _ => bad "carrier path"

def locate (g : Goal) (s : V) (key : Option V) : Res V :=
  match s with
  | .con 0 fields =>
    match within g.prog.defs typeDepth (.tuple g.layout) s with
    | .ok true =>
      match g.layout[g.carrier.slot]?, fields[g.carrier.slot]? with
      | some t, some v => receiver g.carrier t v key
      | _, _ => bad "carrier slot"
    | .ok false => bad "state outside layout"
    | .fault => .fault
    | .gap why => .gap why
  | _ => bad "state constructor"

/-- Keep a false predicate distinct from an undefined query. -/
def answer : Res V → Res Bool
  | .ok (.bool b) => .ok b
  | .ok _ => bad "predicate value"
  | .fault => .fault
  | .gap why => .gap why

def read (g : Goal) (s : V) (key : Option V) : Res Bool :=
  (locate g s key).bind fun v =>
    answer (eval g.prog budget [] (.call g.predicate [.lit v]))

/-- The field and query key determine the receiver. For a map, even
identical duplicate entries are excluded by `Nodup` on keys. -/
inductive Selected : Carrier → Ty → V → Option V → V → Prop where
  | field (i d : Nat) (v : V) : Selected (.field i) (.data d) v none v
  | keyed (i d : Nat) (kt : Ty) (ps : List V) (k v : V)
      (table : Table ps) (ordered : Ascending (keysOf ps)) (unique : (keysOf ps).Nodup)
      (entry : pairOf k v ∈ ps) (only : ∀ w, pairOf k w ∈ ps → w = v)
      (lookup : find k ps = some v) :
      Selected (.keyed i) (.map kt (.data d)) (.list ps) (some k) v

theorem receiver_sound {c t field key v} (h : receiver c t field key = .ok v) :
    Selected c t field key v := by
  unfold receiver at h
  split at h
  · cases h
    exact .field _ _ _
  · split at h
    · rename_i canonical
      obtain ⟨ps, eq, asc, tab, _⟩ := fits_map.mp canonical
      cases eq
      have up := (keys_ascending tab.pairs).mpr ⟨asc, tab⟩
      unfold orFault at h
      split at h
      · rename_i found
        cases h
        have entry := (find_iff tab).mp found
        exact .keyed _ _ _ _ _ _ tab up (ascending_nodup up) entry
          (fun w hw => tab.single _ w _ hw entry) found
      · cases h
    · cases h
  · cases h

theorem locate_sound {g s key v} (h : locate g s key = .ok v) :
    ∃ fields t field, s = .con 0 fields ∧
      within g.prog.defs typeDepth (.tuple g.layout) s = .ok true ∧
      g.layout[g.carrier.slot]? = some t ∧ fields[g.carrier.slot]? = some field ∧
      Selected g.carrier t field key v := by
  unfold locate at h
  split at h
  · split at h
    · rename_i fits
      split at h
      · refine ⟨_, _, _, rfl, fits, ?_, ?_, receiver_sound h⟩ <;> assumption
      · cases h
    · cases h
    · cases h
    · cases h
  · cases h

theorem answer_sound {r b} (h : answer r = .ok b) : r = .ok (.bool b) := by
  cases r with
  | ok v => cases v <;> cases h <;> rfl
  | fault => cases h
  | gap _ => cases h

/-- Every successful Boolean result, in particular a hit at `b = true`,
comes from the fixed predicate evaluated on the selected receiver. -/
theorem read_sound {g s key b} (h : read g s key = .ok b) :
    ∃ fields t field v, s = .con 0 fields ∧
      within g.prog.defs typeDepth (.tuple g.layout) s = .ok true ∧
      g.layout[g.carrier.slot]? = some t ∧ fields[g.carrier.slot]? = some field ∧
      Selected g.carrier t field key v ∧
      eval g.prog budget [] (.call g.predicate [.lit v]) = .ok (.bool b) := by
  unfold read at h
  cases e : locate g s key with
  | fault => rw [e] at h; cases h
  | gap why => rw [e] at h; cases h
  | ok v =>
    obtain ⟨fields, t, field, state, fits, ty, val, sel⟩ := locate_sound e
    rw [e] at h
    exact ⟨fields, t, field, v, state, fits, ty, val, sel, answer_sound h⟩

end F0.V11.HitRead
