import CheckBytes
import ComposeCheck
import TemporalEvidence

/-! Experimental v5. The request digest binds the ordered snapshot outside
Lean, as in v1. The internal proposal cannot set the verdict or scope. -/
namespace F0.V11.Compiled.TypeJoin

open ComposeStatementV11 (Claim ImportClaim)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def selected (g : Surface.Graph) : Bool :=
  !Compose.handlerFree g || !g.files.all Specialize.plainFile

def cap (lim : Limits) := min lim.budget 67108864
def states (lim : Limits) := min lim.maxStates 10000

namespace Read
open Temporal (Cursor Parse maxDepth maxDigits octet vectorOf value)
private def readNat := Temporal.number maxDigits

-- Bound each name independently and charge its UTF-8 bytes in place.
private def nameOf : Parse String := fun c => do
  let (n, c) ← readNat c
  if n > Temporal.maxLength then throw "length"
  if n > c.bytes.size - c.pos then throw "truncated"
  if n > c.left then throw "allocation"
  let some s := String.fromUTF8? (c.bytes.extract c.pos (c.pos + n)) | throw "utf8"
  return (s, { c with pos := c.pos + n, left := c.left - n })

private def binding : Parse Handle.Binding := fun c => do
  let (e, c) ← nameOf c
  let (h, c) ← nameOf c
  let (i, c) ← readNat c
  return (⟨e, h, i⟩, c)

private def place : Parse Import.Place := fun c => do
  let (f, c) ← nameOf c
  let (i, c) ← readNat c
  return (⟨f, i⟩, c)

private def origin : Parse Import.Origin := fun c => do
  let (tag, c) ← octet c
  match tag with
  | 0 =>
    let (f, c) ← nameOf c
    let (m, c) ← nameOf c
    let (i, c) ← readNat c
    return (.entry f m i, c)
  | 1 =>
    let (p, c) ← place c
    return (.value p, c)
  | 2 =>
    let (p, c) ← place c
    let (i, c) ← readNat c
    return (.given p i, c)
  | _ => throw "origin tag"

private def copyOf : Parse Import.Copy := fun c => do
  let (e, c) ← nameOf c
  let (h, c) ← nameOf c
  let (n, c) ← nameOf c
  return (⟨e, h, n⟩, c)

private def locations : Parse ComposeMap.Locations := fun c => do
  let (ps, c) ← vectorOf place c
  let (os, c) ← vectorOf origin c
  let (cs, c) ← vectorOf copyOf c
  return (⟨ps, os, cs⟩, c)

private def tree : Nat → Nat → Cursor → Except String (Tree × Nat × Cursor)
  | 0, _, _ => .error "tree depth"
  | fuel + 1, left, c => do
    let (tag, c) ← octet c
    if tag == 0 then return (.leaf, left, c)
    if tag != 1 then throw "tree tag"
    if left == 0 then throw "states"
    let (l, rest, c) ← tree fuel (left - 1) c
    let (v, c) ← value maxDepth c
    let (r, rest, c) ← tree fuel rest c
    return (.node l v r, rest, c)


def decode (r : RequestBytes) (b : ByteArray) : Except String ComposeMap.Evidence := do
  if b.size > cap r.limits then throw "proposal bytes"
  let (v, c) ← octet ⟨b, 0, 3 * cap r.limits⟩
  if v != 5 then throw "schema"
  let (m, c) ← nameOf c
  if m != r.model then throw "model"
  let (id, c) ← nameOf c
  if id != r.requestId then throw "request hash"
  let (bs, c) ← vectorOf binding c
  let (link, c) ← octet c
  let (ls, c) ← match link with
    | 0 => pure (none, c)
    | 1 => do
      let (l, c) ← locations c
      pure (some l, c)
    | _ => throw "link tag"
  let (tag, c) ← octet c
  let (proof, c) ← match tag with
    | 0 => do
      let (t, _, c) ← tree maxDepth (states r.limits) c
      pure (ComposeMap.ProofData.tree t, c)
    | 1 => do
      let (n, c) ← readNat c
      if n > states r.limits then throw "states"
      if n > r.limits.maxSteps + 1 then throw "steps"
      if n > c.bytes.size - c.pos then throw "truncated"
      if 2 * n > c.left then throw "allocation"
      let (tr, c) ← Temporal.many (value maxDepth) n { c with left := c.left - 2 * n } []
      let (i, c) ← readNat c
      pure (ComposeMap.ProofData.state tr i, c)
    | _ => throw "proof tag"
  if c.pos != b.size then throw "trailing"
  return ⟨proof, bs, ls⟩

def reason (s : String) : Reason :=
  if s.endsWith "depth" || ["states", "steps", "proposal bytes", "allocation", "integer width",
      "length"].contains s then .exhausted s else .invalid s
end Read

def report : ComposeMap.Decision → ComposeMap.Report
  | .direct x | .imported _ x => x

def full (x : ComposeMap.Report) : Bool :=
  x.scope.omitted.isEmpty && x.settings.isEmpty && x.listing.isNone &&
    x.standings.isEmpty && x.pending.isEmpty

structure Reply where private mk ::
  schemaVersion : Nat
  requestId : String
  model : String
  decision : ComposeMap.Decision
  evidence : ComposeMap.Evidence

def checkTypeBytes (r : RequestBytes) (g : Surface.Graph) (b : ByteArray) : Except Reason Reply :=
  if r.schemaVersion ≠ 5 then .error (.unsupported "version")
  else if matchesGraph r g = false then .error (.invalid "graph identity")
  else if selected g = false then .error (.unsupported "composition")
  else if b.size > cap r.limits then .error (.exhausted "proposal bytes")
  else match Read.decode r b with
    | .error s => .error (Read.reason s)
    | .ok e => match ComposeMap.checkCompose g r.model (states r.limits + 1) e with
      | .error why => .error (.invalid (reprStr why))
      | .ok d =>
        if full (report d) = true then .ok ⟨5, r.requestId, r.model, d, e⟩
        else .error (.unsupported "mixed or projected composition")

def Supports (g : Surface.Graph) (m : String) (e : ComposeMap.Evidence) :
    ComposeMap.Decision → Prop
  | .direct x =>
    e.locations = none ∧ e.bindings = x.bindings ∧
    Claim g m .finite x.idle x.bindings x.scope x.settings x.listing x.standings x.pending x.out
  | .imported l x =>
    e.locations = some l ∧ e.bindings = x.bindings ∧
    ImportClaim g m .finite l.items l.origins l.copies x.idle x.bindings x.scope x.settings
      x.listing x.standings x.pending x.out

structure Result (r : RequestBytes) (g : Surface.Graph) (b : ByteArray) (o : Reply) : Prop where
  version : r.schemaVersion = 5
  binding : matchesGraph r g = true
  route : selected g = true
  bytes : b.size ≤ cap r.limits
  decoded : Read.decode r b = .ok o.evidence
  checked : ComposeMap.checkCompose g r.model (states r.limits + 1) o.evidence = .ok o.decision
  schema : o.schemaVersion = 5
  request : o.requestId = r.requestId
  model : o.model = r.model
  scope : full (report o.decision) = true
  size : ComposeMap.size o.evidence.proof < states r.limits + 1
  claim : Supports g r.model o.evidence o.decision

theorem checkTypeBytes_sound {spec r g b o} (faithful : FaithfulExport spec r g)
    (ok : checkTypeBytes r g b = .ok o) :
    FaithfulExport spec r g ∧ Result r g b o := by
  unfold checkTypeBytes at ok
  split at ok <;> try contradiction
  rename_i version
  split at ok <;> try contradiction
  rename_i graph
  split at ok <;> try contradiction
  rename_i route
  split at ok <;> try contradiction
  rename_i bytes
  split at ok <;> try contradiction
  rename_i e decoded
  split at ok <;> try contradiction
  rename_i d checked
  split at ok <;> try contradiction
  rename_i scope
  cases ok
  obtain ⟨size, claim⟩ := ComposeMap.checkCompose_sound checked
  refine ⟨faithful, Decidable.of_not_not version, by simpa using graph, by simpa using route,
    Nat.le_of_not_gt bytes, decoded, checked, rfl, rfl, rfl, scope, size, ?_⟩
  change Supports g r.model e d
  cases d <;> exact claim

def direct : ComposeMap.Decision → Bool
  | .direct _ => true
  | .imported .. => false

-- The choice is a function of the original graph and model. An invalid
-- direct proposal cannot convert a direct check into a linked one.
private theorem path {g m lim e d} (ok : ComposeMap.checkCompose g m lim e = .ok d) :
    direct d = (match Compose.compose g m with | .ok _ => true | .error _ => false) := by
  unfold ComposeMap.checkCompose at ok
  split at ok <;> try contradiction
  split at ok
  · rename_i n src
    rw [src]
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    rfl
  · rename_i why src
    rw [src]
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    try dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    rfl

private theorem agrees {g m e f a b} (same : direct a = direct b)
    (left : Supports g m e a) (right : Supports g m f b)
    (safe : (report a).out = .safe) : (report b).out = .safe := by
  cases a <;> cases b
  · simp only [Supports, report] at left right safe ⊢
    have h := left.2.2
    rw [safe] at h
    exact ComposeStatementV11.claim_exclusive h right.2.2
  · cases same
  · cases same
  · simp only [Supports, report] at left right safe ⊢
    have h := left.2.2
    rw [safe] at h
    exact ComposeStatementV11.import_exclusive h right.2.2

theorem checkTypeBytes_exclusive {spec r g h b q a z}
    (faithful : FaithfulExport spec r g) (same : FaithfulExport spec r h)
    (ok : checkTypeBytes r g b = .ok a) (other : checkTypeBytes r h q = .ok z) :
    g = h ∧ direct a.decision = direct z.decision ∧
    ((report a.decision).out = .safe ↔ (report z.decision).out = .safe) := by
  have eq := Option.some.inj (faithful.2.1.symm.trans same.2.1)
  subst h
  have x := (checkTypeBytes_sound faithful ok).2
  have y := (checkTypeBytes_sound faithful other).2
  have tag := (path x.checked).trans (path y.checked).symm
  exact ⟨rfl, tag, agrees tag x.claim y.claim, agrees tag.symm y.claim x.claim⟩

end F0.V11.Compiled.TypeJoin
