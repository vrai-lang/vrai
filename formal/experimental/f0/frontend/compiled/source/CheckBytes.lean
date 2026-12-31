import SourceStatementV11
import V11Replay

/-! Package 1 of the experimental compiled checker. The outer frame, source
snapshot and graph decoding belong to the transport. No search in this module. -/
namespace F0.V11.Compiled

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

structure InputFile where
  /-- Rust's resolved path, in graph file order. -/
  path : String
  /-- Exact source bytes captured once by Rust. -/
  bytes : ByteArray
  /-- Rust computes and transport validates lowercase SHA-256 of bytes. -/
  bytesSha256 : String

inductive Options where
  /-- The sole v1 option set, ordinary full safety. -/
  | plain

structure Limits where
  /-- Maximum number of states in the proposed tree or trail. -/
  maxStates : Nat
  /-- Maximum number of edges in a proposed witness. -/
  maxSteps : Nat
  /-- Maximum number of bytes in the internal proposal. -/
  budget : Nat
  /-- Wall limit enforced by the supervisor, in milliseconds. -/
  timeoutMs : Nat

structure RequestBytes where
  /-- Rust sets 1. Unknown versions cannot receive a verdict. -/
  schemaVersion : Nat
  /-- Rust computes this binding over the ordered snapshot and configuration. -/
  requestId : String
  /-- Rust selects the entry path from the snapshot. -/
  entry : String
  /-- Entry and complete resolved imports in graph order. -/
  files : List InputFile
  /-- Rust's graph JSON bytes, decoded by the transport. -/
  graphBytes : ByteArray
  /-- The user's selected model, unchanged. -/
  model : String
  /-- Transport rejects unsupported options before constructing this field. -/
  options : Options
  /-- Rust's fixed policy limits, also bound into requestId. -/
  limits : Limits

/-- Predicate slots are physical, zero based, including a possible range slot. -/
inductive Duty where
  | step
  | range
  | invariant (slot : Nat)
  | terminal (slot : Nat)
  | deadlock
  deriving DecidableEq

inductive Evidence where
  /-- Untrusted binary search tree in V.cmp order. -/
  | tree (states : Tree)
  /-- Untrusted trace in replay order (last state first) and claimed first failure. -/
  | trail (reverseTrace : List V) (failure : SourceSem.Failure)

structure Proposal where
  /-- The proposer claims to answer this request. -/
  requestId : String
  /-- The proposer claims this model. -/
  model : String
  /-- A redundant claim checked against the complete graph-derived list. -/
  duties : List Duty
  /-- No graph, program or result is supplied by this field. -/
  evidence : Evidence

inductive Scope where
  | full

inductive Verdict where
  /-- Number of checked tree nodes, including any redundant ones. -/
  | safe (states : Nat)
  /-- Exact failed duty, failure and forward witness, initial state first. -/
  | violation (duty : Duty) (failure : SourceSem.Failure) (trace : List V)

structure Reply where
  /-- Checked version echoed by Lean. -/
  schemaVersion : Nat
  /-- Echo of the validated request binding. -/
  requestId : String
  /-- Exact model given to read. -/
  model : String
  /-- Only full scope with empty constraint and pending lists. -/
  scope : Scope
  /-- Recomputed by Lean, never copied from the evidence. -/
  duties : List Duty
  /-- Checked verdict, with witness and failed duty only for violations. -/
  verdict : Verdict

inductive Reason where
  | unsupported (reason : String)
  | invalid (reason : String)
  | exhausted (reason : String)

inductive Decision where
  | accepted (reply : Reply)
  | refused (why : Reason)

/-- Rust checks the observed process exit against this total projection. -/
def Decision.exit : Decision → Nat
  | .accepted o => match o.verdict with
    | .safe _ => 0
    | .violation _ _ _ => 1
  | .refused _ => 15

open Surface
open SourceSem (Failure)

/-- Physical slot order from Program.slots and Program.look. Keep occurrences,
even when two invariants name the same function. -/
def dutiesOf (p : Program) : List Duty :=
  let first := if p.bounded then 1 else 0
  [Duty.step] ++ (if p.bounded then [Duty.range] else []) ++
    (List.range p.invariants.length).map (fun i => Duty.invariant (first + i)) ++
    (if p.terminal.isSome then [Duty.terminal (first + p.invariants.length)] else []) ++
    (if p.deadlock then [Duty.deadlock] else [])

def failedDuty (p : Program) : Failure → Duty
  | .stepFault => .step
  | .deadlock => .deadlock
  | .predicateFault i | .predicateFalse i =>
    if p.bounded && i == 0 then .range
    else if p.terminal.isSome && i == (if p.bounded then 1 else 0) + p.invariants.length then
      .terminal i
    else .invariant i

def replyFor (r : RequestBytes) (p : Program) (v : Verdict) : Reply :=
  ⟨r.schemaVersion, r.requestId, r.model, .full, dutiesOf p, v⟩

/-- Diagnose an inverted trail separately. Only broken can authorize a violation. -/
def beginsAtStart (p : Program) (tr : List V) : Bool :=
  match tr.getLast? with
  | none => false
  | some v => mem v p.starts

def replay (r : RequestBytes) (p : Program) : Evidence → Decision
  | .tree t =>
    if t.count > r.limits.maxStates then .refused (.exhausted "states")
    else if p.starts.all t.has = true then
      if clean p t t = true then .accepted (replyFor r p (.safe t.count))
      else .refused (.invalid "unclean tree")
    else .refused (.invalid "initial coverage")
  | .trail tr f =>
    if tr.length > r.limits.maxStates || tr.length > r.limits.maxSteps + 1 then
      .refused (.exhausted "trail")
    else if beginsAtStart p tr = true then
      if failedDuty p f ∈ dutiesOf p then
        if broken p tr f = true then
          .accepted (replyFor r p (.violation (failedDuty p f) f tr.reverse))
        else .refused (.invalid "failure or edge")
      else .refused (.invalid "failure slot")
    else .refused (.invalid "trail start")

def matchesGraph (r : RequestBytes) (g : Graph) : Bool :=
  r.entry == g.entry && r.files.map (·.path) == g.files.map (·.path) &&
    g.models.contains r.model && !r.graphBytes.isEmpty && !r.requestId.isEmpty

def checkWith (r : RequestBytes) (g : Graph) (propose : Program → Proposal) : Decision :=
  if r.schemaVersion = 1 then
    if matchesGraph r g then
      if SourceStatementV11.describes g r.model .Full [] .full = true then
        match read g r.model with
        | .error _ => .refused (.unsupported "program")
        | .ok p =>
          if p.scope = .full then
            if p.starts.isEmpty then .refused (.unsupported "empty start")
            else if (propose p).requestId = r.requestId then
              if (propose p).model = r.model then
                if (propose p).duties = dutiesOf p then replay r p (propose p).evidence
                else .refused (.invalid "duties")
              else .refused (.invalid "model")
            else .refused (.invalid "request")
          else .refused (.unsupported "projection")
      else .refused (.unsupported "scope, filters or pending duties")
    else .refused (.invalid "graph identity")
  else .refused (.unsupported "version")

def checkTyped (r : RequestBytes) (g : Graph) (q : Proposal) : Decision :=
  checkWith r g (fun _ => q)

/-! The specification below uses the existing semantics. A count is a count of
the checked cover, with no assertion of minimality or exact reachability. -/

def Verdict.outcome : Verdict → SourceStatementV11.Outcome
  | .safe _ => .safe
  | .violation _ f trace => .violation trace.reverse f

def ExactResult (p : Program) (o : Reply) : Prop :=
  match o.verdict with
  | .safe n =>
    Decision.exit (.accepted o) = 0 ∧ p.Safe ∧
    ∃ t : Tree, n = t.count ∧ p.starts.all t.has = true ∧ Clean p t t
  | .violation duty f trace =>
    Decision.exit (.accepted o) = 1 ∧ duty = failedDuty p f ∧ duty ∈ dutiesOf p ∧
    p.Violation trace.reverse f

def CorrectReply (g : Graph) (p : Program) (r : RequestBytes) (o : Reply) : Prop :=
  o.schemaVersion = 1 ∧ o.requestId = r.requestId ∧ o.model = r.model ∧
  o.scope = .full ∧ o.duties = dutiesOf p ∧ ExactResult p o ∧
  SourceStatementV11.Claim g r.model .Full [] [] o.verdict.outcome

theorem fullClaim {g : Graph} {model : String} {out : SourceStatementV11.Outcome}
    (desc : SourceStatementV11.describes g model .Full [] .full = true)
    (v : SourceStatementV11.Verdict g model .full out) :
    SourceStatementV11.Claim g model .Full [] [] out := by
  have h := SourceStatementV11.claim desc v
  have none := (SourceStatementV11.recover_full h rfl).1
  rw [none] at h
  exact h

theorem replay_sound {r : RequestBytes} {g : Graph} {p : Program} {e : Evidence} {o : Reply}
    (version : r.schemaVersion = 1)
    (desc : SourceStatementV11.describes g r.model .Full [] .full = true)
    (bound : Bound g r.model .full p)
    (ok : replay r p e = .accepted o) :
    CorrectReply g p r o := by
  cases e with
  | tree t =>
    simp only [replay] at ok
    split at ok
    · cases ok
    split at ok
    · rename_i starts
      split at ok
      · rename_i body
        cases ok
        refine ⟨version, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · exact ⟨rfl, closed_safe starts body, t, rfl, starts, body⟩
        · exact fullClaim (out := .safe) desc (safeC_of_safe (safe bound starts body))
      · cases ok
    · cases ok
  | trail tr f =>
    simp only [replay] at ok
    split at ok
    · cases ok
    split at ok
    · split at ok
      · rename_i listed
        split at ok
        · rename_i bad
          cases ok
          refine ⟨version, rfl, rfl, rfl, rfl, ?_, ?_⟩
          · refine ⟨rfl, rfl, listed, ?_⟩
            change p.Violation tr.reverse.reverse f
            rw [List.reverse_reverse]
            exact broken_sound bad
          · change SourceStatementV11.Claim g r.model .Full [] [] (.violation tr.reverse.reverse f)
            rw [List.reverse_reverse]
            exact fullClaim (out := .violation tr f) desc (violationC_of_violation (violation bound bad))
        · cases ok
      · cases ok
    · cases ok

theorem checkWith_sound (r : RequestBytes) (g : Graph) (propose : Program → Proposal) (o : Reply)
    (ok : checkWith r g propose = .accepted o) :
    ∃ p : Program, Bound g r.model .full p ∧ p.starts ≠ [] ∧
      (propose p).requestId = r.requestId ∧ (propose p).model = r.model ∧
      (propose p).duties = dutiesOf p ∧ replay r p (propose p).evidence = .accepted o ∧
      CorrectReply g p r o := by
  unfold checkWith at ok
  split at ok
  rotate_left 1
  · cases ok
  rename_i version
  split at ok
  rotate_left 1
  · cases ok
  split at ok
  rotate_left 1
  · cases ok
  rename_i desc
  split at ok
  · cases ok
  · rename_i p rd
    split at ok
    rotate_left 1
    · cases ok
    rename_i scope
    split at ok
    · cases ok
    rename_i nonempty
    split at ok
    rotate_left 1
    · cases ok
    rename_i rid
    split at ok
    rotate_left 1
    · cases ok
    rename_i name
    split at ok
    rotate_left 1
    · cases ok
    rename_i duties
    have b : Bound g r.model .full p := ⟨rd, scope⟩
    refine ⟨p, b, ?_, rid, name, duties, ok, replay_sound version desc b ok⟩
    exact fun h => nonempty (List.isEmpty_iff.mpr h)

/-- The program, binding and duties are recovered even when nothing is
assumed about the proposer, snapshot or translation. -/
theorem checkTyped_sound (r : RequestBytes) (g : Graph) (q : Proposal) (o : Reply)
    (ok : checkTyped r g q = .accepted o) :
    ∃ p : Program, Bound g r.model .full p ∧ p.starts ≠ [] ∧
      q.requestId = r.requestId ∧ q.model = r.model ∧ q.duties = dutiesOf p ∧
      replay r p q.evidence = .accepted o ∧ CorrectReply g p r o := by
  exact checkWith_sound r g (fun _ => q) o ok

def Opposite (a b : Reply) : Prop :=
  match a.verdict, b.verdict with
  | .safe _, .violation _ _ _ | .violation _ _ _, .safe _ => True
  | _, _ => False

theorem no_opposite {g : Graph} {p p' : Program} {r : RequestBytes} {a b : Reply}
    (left : CorrectReply g p r a) (right : CorrectReply g p' r b) :
    ¬ Opposite a b := by
  have ca := left.2.2.2.2.2.2
  have cb := right.2.2.2.2.2.2
  unfold Opposite
  cases ha : a.verdict <;> cases hb : b.verdict
  · exact id
  · rw [ha, Verdict.outcome] at ca
    rw [hb, Verdict.outcome] at cb
    exact fun _ => SourceStatementV11.claim_exclusive ca cb
  · rw [ha, Verdict.outcome] at ca
    rw [hb, Verdict.outcome] at cb
    exact fun _ => SourceStatementV11.claim_exclusive cb ca
  · exact id

/-! Only the internal proposal crosses this seam. Neither the source nor
the graph can be replaced here. Tags and lengths are checked, nesting is
bounded, and a suffix is never ignored. -/
namespace Wire

structure Cursor where
  bytes : ByteArray
  pos : Nat

abbrev Parse (α : Type) := Cursor → Option (α × Cursor)

def octet (c : Cursor) : Option (Nat × Cursor) :=
  if h : c.pos < c.bytes.size then
    some (c.bytes[c.pos].toNat, { c with pos := c.pos + 1 })
  else none

/-- V11Core.ratTag stores 2^189 + floor(n * 2^126 / d). For signed
64-bit n and positive d it is below 2^190. Even a full unsigned 64-bit
input to ratOf fits in 191 bits. Ieee.toV stores a signed key from at
most 64 bits, ordinary integer fields use at most 64 bits and V.ofString
stores one Unicode scalar per integer. Round the largest field to four
64-bit words, then up to whole base-128 digits. This bounds arithmetic
on one field. The proposal byte budget bounds the entire input. -/
def maxDigits : Nat := (4 * 64 + 6) / 7

def maxDepth : Nat := 128

/-- Canonical unsigned little-endian base 128. -/
def number : Nat → Cursor → Option (Nat × Cursor)
  | 0, _ => none
  | fuel + 1, c => do
    let (b, c) ← octet c
    if b < 128 then some (b, c) else do
      let (high, c) ← number fuel c
      if high == 0 then none else some (b - 128 + 128 * high, c)

def many {α : Type} (one : Parse α) : Nat → Cursor → List α → Option (List α × Cursor)
  | 0, c, acc => some (acc.reverse, c)
  | n + 1, c, acc =>
    match one c with
    | none => none
    | some (v, rest) => many one n rest (v :: acc)

def vectorOf {α : Type} (one : Parse α) (c : Cursor) : Option (List α × Cursor) := do
  let (n, c) ← number maxDigits c
  if n > c.bytes.size - c.pos then none else many one n c []

def value : Nat → Cursor → Option (V × Cursor)
  | 0, _ => none
  | fuel + 1, c => do
    let (tag, c) ← octet c
    match tag with
    | 0 => return (.bool false, c)
    | 1 => return (.bool true, c)
    | 2 =>
      let (z, c) ← number maxDigits c
      return (.int (.ofNat z), c)
    | 3 =>
      let (z, c) ← number maxDigits c
      return (.int (.negSucc z), c)
    | 4 =>
      let (k, c) ← number maxDigits c
      let (vs, c) ← vectorOf (fun cur => value fuel cur) c
      return (.con k vs, c)
    | 5 =>
      let (vs, c) ← vectorOf (fun cur => value fuel cur) c
      return (.list vs, c)
    | _ => none

def tree : Nat → Cursor → Option (Tree × Cursor)
  | 0, _ => none
  | fuel + 1, c => do
    let (tag, c) ← octet c
    match tag with
    | 0 => return (.leaf, c)
    | 1 =>
      let (l, c) ← tree fuel c
      let (v, c) ← value maxDepth c
      let (r, c) ← tree fuel c
      return (.node l v r, c)
    | _ => none

def failureCode (c : Cursor) : Option (Failure × Cursor) := do
  let (tag, c) ← octet c
  match tag with
  | 0 => return (.stepFault, c)
  | 1 => return (.deadlock, c)
  | 2 =>
    let (i, c) ← number maxDigits c
    return (.predicateFault i, c)
  | 3 =>
    let (i, c) ← number maxDigits c
    return (.predicateFalse i, c)
  | _ => none

def evidence (c : Cursor) : Option (Evidence × Cursor) := do
  let (tag, c) ← octet c
  match tag with
  | 0 =>
    let (t, c) ← tree maxDepth c
    return (.tree t, c)
  | 1 =>
    let (f, c) ← failureCode c
    let (vs, c) ← vectorOf (value maxDepth) c
    return (.trail vs f, c)
  | _ => none

/-- Preflight before constructing any Tree. Charge each node on its tag,
threading one remaining budget through both children. Only a single
node's value needs to be decoded to find the next tag. -/
def checkTree : Nat → Nat → Cursor → Except Reason (Nat × Cursor)
  | 0, _, _ => .error (.exhausted "tree depth")
  | fuel + 1, left, c =>
    match octet c with
    | some (0, next) => .ok (left, next)
    | some (1, next) => do
      if left == 0 then throw (.exhausted "states")
      let (rest, next) ← checkTree fuel (left - 1) next
      let some (_, next) := value maxDepth next | throw (.invalid "proposal encoding")
      checkTree fuel rest next
    | _ => .error (.invalid "proposal encoding")

/-- The trail length precedes every state. Check both limits before
reading the first value. Full decoding still checks the payload and EOF. -/
def checkLimits (lim : Limits) (bytes : ByteArray) : Except Reason Unit :=
  match octet ⟨bytes, 0⟩ with
  | some (0, c) => do
    let _ ← checkTree maxDepth lim.maxStates c
    return ()
  | some (1, c) => do
    let some (_, c) := failureCode c | throw (.invalid "proposal encoding")
    let some (n, _) := number maxDigits c | throw (.invalid "proposal encoding")
    if n > lim.maxStates || n > lim.maxSteps + 1 then throw (.exhausted "trail")
    return ()
  | _ => .error (.invalid "proposal encoding")

def putDigits : Nat → ByteArray → Nat → Except Reason ByteArray
  | 0, _, _ => .error (.unsupported "integer width")
  | fuel + 1, b, n =>
    if n < 128 then .ok (b.push n.toUInt8)
    else putDigits fuel (b.push (128 + n % 128).toUInt8) (n / 128)

def putNat := putDigits maxDigits

def putVector {α : Type} (one : ByteArray → α → Except Reason ByteArray)
    (b : ByteArray) (xs : List α) : Except Reason ByteArray := do
  xs.foldlM one (← putNat b xs.length)

def putValue : Nat → ByteArray → V → Except Reason ByteArray
  | 0, _, _ => .error (.exhausted "value depth")
  | fuel + 1, b, v =>
    match v with
    | .bool x => .ok (b.push (if x then 1 else 0))
    | .int (.ofNat n) => putNat (b.push 2) n
    | .int (.negSucc n) => putNat (b.push 3) n
    | .con k vs => do
      putVector (fun out child => putValue fuel out child) (← putNat (b.push 4) k) vs
    | .list vs => putVector (fun out child => putValue fuel out child) (b.push 5) vs

def putTree : Nat → ByteArray → Tree → Except Reason ByteArray
  | 0, _, _ => .error (.exhausted "tree depth")
  | fuel + 1, b, t =>
    match t with
    | .leaf => .ok (b.push 0)
    | .node l v r => do
      let b ← putTree fuel (b.push 1) l
      let b ← putValue maxDepth b v
      putTree fuel b r

def putFailure (b : ByteArray) : Failure → Except Reason ByteArray
  | .stepFault => .ok (b.push 0)
  | .deadlock => .ok (b.push 1)
  | .predicateFault i => putNat (b.push 2) i
  | .predicateFalse i => putNat (b.push 3) i

end Wire

def encodeEvidence (e : Evidence) : Except Reason ByteArray :=
  let b := ByteArray.empty
  match e with
  | .tree t => Wire.putTree Wire.maxDepth (b.push 0) t
  | .trail tr f => do
    Wire.putVector (Wire.putValue Wire.maxDepth) (← Wire.putFailure (b.push 1) f) tr

/-- Typed clients can check redundant labels with checkTyped. At the byte seam
there is no place to specify a model, request binding or duty list. -/
def encodeProposal (q : Proposal) : Except Reason ByteArray := encodeEvidence q.evidence

/-- Semantic decoding independent of a request. The entry point below
checks byte, state and edge limits before materializing this evidence. -/
def decodeEvidence (bytes : ByteArray) : Option Evidence := do
  let (body, c) ← Wire.evidence ⟨bytes, 0⟩
  if c.pos == bytes.size then some body else none

def fromEvidence (r : RequestBytes) (e : Evidence) (p : Program) : Proposal :=
  ⟨r.requestId, r.model, dutiesOf p, e⟩

def checkBytes (r : RequestBytes) (g : Graph) (bytes : ByteArray) : Decision :=
  if bytes.size > min r.limits.budget 67108864 then .refused (.exhausted "proposal bytes")
  else match Wire.checkLimits r.limits bytes with
    | .error why => .refused why
    | .ok _ => match decodeEvidence bytes with
      | none => .refused (.invalid "proposal encoding")
      | some e => checkWith r g (fromEvidence r e)

theorem checked_proposal {r : RequestBytes} {g : Graph} {bytes : ByteArray} {o : Reply}
    (ok : checkBytes r g bytes = .accepted o) :
    ∃ e p, decodeEvidence bytes = some e ∧ Bound g r.model .full p ∧
      p.starts ≠ [] ∧ replay r p e = .accepted o ∧ CorrectReply g p r o := by
  unfold checkBytes at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  · rename_i e decoded
    obtain ⟨p, b, ne, _, _, _, run, correct⟩ := checkWith_sound r g (fromEvidence r e) o ok
    exact ⟨e, p, decoded, b, ne, run, correct⟩

/-! The translation is fixed independently of the checker and proposal.
Instantiating it with faithful resolution, parsing, graph export and JSON
decoding is an external obligation. No source parser is verified here. -/
structure Translation where
  /-- Entry, ordered immutable file snapshot, selected model to graph JSON. -/
  resolve : String → List (String × ByteArray) → String → Option ByteArray
  /-- Semantics of graph JSON decoding outside this module. -/
  decode : ByteArray → Option Graph

def FaithfulExport (spec : Translation) (r : RequestBytes) (g : Graph) : Prop :=
  spec.resolve r.entry (r.files.map fun f => (f.path, f.bytes)) r.model = some r.graphBytes ∧
  spec.decode r.graphBytes = some g ∧
  g.entry = r.entry ∧ g.files.map (·.path) = r.files.map (·.path) ∧
  (r.files.map (·.path)).Nodup ∧ r.entry ∈ r.files.map (·.path) ∧ r.model ∈ g.models

/-- The existing V11 reading of that translation, independent of any evidence. -/
def SourceMeaning (spec : Translation) (r : RequestBytes) (g : Graph) (p : Program) : Prop :=
  FaithfulExport spec r g ∧ Bound g r.model .full p ∧ p.starts ≠ []

theorem checkBytes_sound (spec : Translation) (r : RequestBytes) (g : Graph) (bytes : ByteArray)
    (o : Reply) (faithful : FaithfulExport spec r g)
    (ok : checkBytes r g bytes = .accepted o) :
    (∃ h p, SourceMeaning spec r h p) ∧
    (∀ h p, SourceMeaning spec r h p → CorrectReply h p r o) ∧
    (∀ h q other, FaithfulExport spec r h → checkBytes r h q = .accepted other →
      ¬ Opposite o other) := by
  obtain ⟨_, p, _, b, ne, _, correct⟩ := checked_proposal ok
  refine ⟨⟨g, p, faithful, b, ne⟩, ?_, ?_⟩
  · rintro h p' ⟨fh, b', _⟩
    have same : g = h := Option.some.inj (faithful.2.1.symm.trans fh.2.1)
    subst h
    have sameProgram : p = p' := Except.ok.inj (b.1.symm.trans b'.1)
    subst p'
    exact correct
  · intro h q other fh accepted
    have same : g = h := Option.some.inj (faithful.2.1.symm.trans fh.2.1)
    subst h
    obtain ⟨_, _, _, _, _, _, correct'⟩ := checked_proposal accepted
    exact no_opposite correct correct'

end F0.V11.Compiled
