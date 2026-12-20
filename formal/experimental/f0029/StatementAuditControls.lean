import StatementAuditLedger
import StatementAllowlist
import FiniteFiles
import Pipeline.Surface.Tr.Base

/- Test only. Neither the audit nor any endpoint imports this module.
Each control restates the reviewed `Finite.certify` with one weakening
and is audited against the reviewed entries of the original. The audit
must reject every weakening and accept the unchanged restatement. -/
namespace F0029.StatementAudit.Controls
open Lean Meta Elab Command F0029.Machine F0029.Finite

variable {g : _root_.Surface.Graph} {name : String}

/-- The original statement, unchanged. -/
theorem same (c : Checked g name) (candidate : Candidate) (hr : ready c = true)
    (h : accepts c candidate = true) : Certified c candidate :=
  certify c candidate hr h

/-- An extra hypothesis that the original does not have. -/
theorem extraHypothesis (c : Checked g name) (candidate : Candidate) (hr : ready c = true)
    (h : accepts c candidate = true) (_ : c.source.plan.generated = none) :
    Certified c candidate :=
  certify c candidate hr h

/-- The readiness premise moves into a field of the binder's type. -/
structure Premised (g : _root_.Surface.Graph) (name : String) where
  checked : Checked g name
  ready : ready checked = true

theorem smuggledField (p : Premised g name) (candidate : Candidate)
    (h : accepts p.checked candidate = true) : Certified p.checked candidate :=
  certify _ candidate p.ready h

/-- The readiness premise moves into a field of the conclusion. -/
structure Guarded (c : Checked g name) (candidate : Candidate) : Prop where
  result : ready c = true → Certified c candidate

theorem guardedConclusion (c : Checked g name) (candidate : Candidate)
    (h : accepts c candidate = true) : Guarded c candidate :=
  ⟨fun hr => certify c candidate hr h⟩

/-- The same weakening inside an inductive conclusion's constructor. -/
inductive Shown (c : Checked g name) (candidate : Candidate) : Prop
  | shown : (ready c = true → Certified c candidate) → Shown c candidate

theorem inductiveConclusion (c : Checked g name) (candidate : Candidate)
    (h : accepts c candidate = true) : Shown c candidate :=
  .shown fun hr => certify c candidate hr h

/-- A conclusion stuck on a match over the candidate must not hide its branches. -/
def Branch (c : Checked g name) : Candidate → Prop
  | .closure _ => ready c = true → True
  | _ => True

theorem stuckConclusion (c : Checked g name) (candidate : Candidate) : Branch c candidate := by
  cases candidate <;> simp [Branch]

/-- A match whose other branch is `True` must not drop the premise it
splits on: the result holds only when `ready c` is true. -/
def Gate (c : Checked g name) (candidate : Candidate) : Bool → Prop
  | true => Certified c candidate
  | false => True

/-- The same split as a disjunction with a trivial side. -/
theorem orTrue (c : Checked g name) (candidate : Candidate) (hr : ready c = true)
    (h : accepts c candidate = true) : Certified c candidate ∨ True :=
  .inl (certify c candidate hr h)

theorem gated (c : Checked g name) (candidate : Candidate) (h : accepts c candidate = true) :
    Gate c candidate (ready c) := by
  cases hr : ready c
  · exact trivial
  · exact certify c candidate hr h

/-! Shapes that hide an implication in the conclusion. -/

structure Level where
  v : Bool

instance : LE Level := ⟨fun a b => a.v = true → b.v = true⟩
instance : LT Level := ⟨fun a b => a.v = true → b.v = true⟩
instance : Membership Bool Level := ⟨fun l x => l.v = true → x = true⟩

theorem leHides (a b : Level) (h : a.v = true → b.v = true) : a ≤ b := h
theorem ltHides (a b : Level) (h : a.v = true → b.v = true) : a < b := h
theorem memHides (l : Level) (x : Bool) (h : l.v = true → x = true) : x ∈ l := h
theorem notHides (a b : Prop) (h : a → b) : ¬(a ∧ ¬b) := fun ⟨x, y⟩ => y (h x)
theorem iffHides (a b : Prop) (h : a → b) : (a → b) ↔ True := ⟨fun _ => trivial, fun _ => h⟩
theorem idHides (a b : Prop) (h : a → b) : id (a → b) := h
theorem existsHides (a b : Prop) (h : a → b) : ∃ _ : (a → b), True := ⟨h, trivial⟩
theorem heqHides (a b : Prop) (h : a → b) : HEq (a → b) True :=
  heq_of_eq (propext ⟨fun _ => trivial, fun _ => h⟩)

/-! The same premise with a changed type or a deep change. The printed text
is equal, so only a digest of the whole expression tells them apart. -/

theorem bools (xs : List Bool) (h : xs = []) : xs.length = 0 := by simp [h]
theorem nats (xs : List Nat) (h : xs = []) : xs.length = 0 := by simp [h]
theorem deepSucc (x : Nat) (_ : x = (((((((((((((x.succ)))))))))))) - 1 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0)) :
    True := trivial
theorem deepPred (x : Nat) (_ : x = (((((((((((((x.pred)))))))))))) - 1 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0)) :
    True := trivial

theorem leMkHides (a b : Bool) (h : a = true → b = true) :
    @LE.le Bool ⟨fun x y => x = true → y = true⟩ a b := h

/-! One literal changes the domain. -/

theorem fromZero (n : Nat) (_ : 0 < n) : True := trivial
theorem fromTwo (n : Nat) (_ : 2 < n) : True := trivial
theorem saidSafe (s : String) (_ : s = "safe") : True := trivial
theorem saidUnsafe (s : String) (_ : s = "unsafe") : True := trivial

/-! A definition the statement reaches only through another one. -/

def innerBound : Nat := 5
def outerBound : Nat := innerBound
def Bounded (n : Nat) : Prop := n < outerBound
theorem viaBound (n : Nat) (_ : Bounded n) : True := trivial

/-- A predicate behind an irreducible alias of `Prop`: its type does not
end in a sort until the alias is unfolded. -/
def PropAlias : Type := Prop
def AliasBounded : Nat → PropAlias := fun n => n < outerBound
attribute [irreducible] PropAlias

/-- Types, whose values a splice would hide just as well. -/
def BigNat : Type := {n : Nat // n > 5}
def Below : Nat → Type := Fin

/- A definition whose value is a proof, so splicing it would hide a fact.
The front end refuses such a `def`, but an elaborator can add one. -/
run_cmd liftTermElabM do
  let type ← mkEq (mkConst ``innerBound) (mkNatLit 5)
  let value ← mkEqRefl (mkConst ``innerBound)
  addDecl <| .defnDecl <| mkDefinitionValEx `F0029.StatementAudit.Controls.provedBound [] type
    value .abbrev .safe [`F0029.StatementAudit.Controls.provedBound]

/-- The reviewed reference for `same`, written apart from it. -/
def sameReference : Prop :=
  ∀ {g : _root_.Surface.Graph} {name : String} (c : Checked g name) (candidate : Candidate),
    ready c = true → accepts c candidate = true → Certified c candidate

/-! A `decide` instance whose closure reaches opaque code, a summary that
does, and a compiled `ctorIdx` lookalike that the toolchain did not derive. -/

opaque hiddenBit : Bool

def Plain : Prop := True

instance decPlain : Decidable Plain :=
  let _ := hiddenBit
  isTrue trivial

theorem viaInstance : Plain := of_decide_eq_true rfl

opaque oracleNat : Nat

def leakySummary : String := toString oracleNat

def Fake.ctorIdx._impl (n : Nat) : Nat := n + 1

@[implemented_by Fake.ctorIdx._impl]
def Fake.ctorIdx (n : Nat) : Nat := n

theorem viaFakeIndex : Fake.ctorIdx 0 = 0 := rfl

instance : Inhabited Candidate := ⟨.failure .generated []⟩

/-- The candidate is an opaque constant, so nobody can read what is accepted. -/
opaque oracle : Candidate

theorem viaOpaque (c : Checked g name) (hr : ready c = true)
    (h : accepts c oracle = true) : Certified c oracle :=
  certify c oracle hr h

/-- Readiness as compiled code that the kernel never runs. -/
def checkReady (c : Checked g name) : Bool := ready c

@[implemented_by checkReady]
def compiledReady (c : Checked g name) : Bool := ready c

theorem viaImplemented (c : Checked g name) (candidate : Candidate)
    (hr : compiledReady c = true) (h : accepts c candidate = true) : Certified c candidate :=
  certify c candidate hr h

/-- An axiom in the statement itself. -/
axiom Excused : Prop

theorem viaAxiom (c : Checked g name) (candidate : Candidate) (hr : ready c = true)
    (h : accepts c candidate = true) : Certified c candidate ∨ Excused :=
  .inl (certify c candidate hr h)

/-- Sorry-free and vacuous: nothing follows from either statement. -/
theorem vacuousFalse (c : Checked g name) (candidate : Candidate) (_ : ready c = true)
    (_ : accepts c candidate = true) (no : False) : Certified c candidate :=
  no.elim

theorem vacuousClosed (c : Checked g name) (candidate : Candidate) (_ : ready c = true)
    (_ : accepts c candidate = true) (no : (1 : Nat) = 0) : Certified c candidate :=
  absurd no (by decide)

/-- Native evaluation in place of the kernel. -/
theorem native : (12345 : Nat) * 2 = 24690 := by native_decide

/-! Module allowlist controls (#491 requirements 1 to 3). -/

/-- Requirement 1: a proof-side relation from a module the finite
allowlist lists, but that its entries never reach. -/
theorem proofSideExact (c : Checked g name) (candidate : Candidate) (hr : ready c = true)
    (h : accepts c candidate = true) (_ : Pipeline.Exact (compare : Nat → Nat → Ordering)) :
    Certified c candidate :=
  certify c candidate hr h

theorem proofSideDead (c : Checked g name) (candidate : Candidate) (hr : ready c = true)
    (h : accepts c candidate = true) (_ : TypedTLA.FnEnv.Dead TypedTLA.FnEnv.empty) :
    Certified c candidate :=
  certify c candidate hr h

-- The proof-side helper sits in the other half of a mutual family.
mutual
inductive Shown' : Prop
  | shown
inductive Hidden : Prop
  | hidden (_ : Pipeline.Exact (compare : Nat → Nat → Ordering))
end

theorem mutualFamily : Shown' := .shown

/-- A guarantee whose constructor states a fact, and the same guarantee
with that fact weakened to `True`. -/
inductive Obliged : Prop
  | mk (_ : innerBound = 5) : Obliged
inductive Loose : Prop
  | mk (_ : True) : Loose
theorem obliged : Obliged := .mk rfl
theorem loose : Loose := .mk trivial

/-- A constructed value with an opaque field. A statement that reads only
the other field cannot depend on it. -/
structure Halves where
  shown : Nat
  hidden : Nat
opaque oracleHalf : Nat
def halves : Halves := { shown := innerBound, hidden := oracleHalf }
theorem readsShown : halves.shown = innerBound := rfl
theorem readsHidden : halves.hidden = halves.hidden := rfl

/-- A statement over a field of a structure the policy lists. -/
theorem fieldOnly (M : Pipeline.Model) : M.invs = M.invs := rfl

/-- Requirement 2: safety needs `Reachable` from `TypedTLA.Inductive`. -/
theorem safeOnly (M : Pipeline.Model) (h : Pipeline.Safe M) : Pipeline.Safe M := h

/-- Requirement 3: the plain action algebra reaches `Pipeline.OpName`. -/
theorem plainActions (Φ : TypedTLA.FnTyEnv) (τ : TypedTLA.Ty) :
    Pipeline.Surface.Tr.Alg.act Φ τ = Pipeline.Surface.Tr.Alg.act Φ τ := rfl

/-- The finite allowlist, which `same` restates. -/
def certifyPolicy : Allowlist := Allowlist.finite

/-- Every module the meaning of `roots` reaches, for a policy built in a control. -/
def modulesOf (roots : List Name) : MetaM (List Name) := do
  let env ← getEnv
  let names ← match walkMeaning env roots (fun _ _ => none) with
    | .ok xs => pure xs
    | .error why => throwError why
  return (names.map (ownerOf env)).toList.eraseDups

def allows (control : Name) (p : Allowlist) (subjects : List Name := []) :
    MetaM (Array String) :=
  allowlistErrors [control] subjects p

/-- The reviewed entries of the original, moved onto a control. Its own
proof uses no `decide`, and no consumer closes its premises. -/
def entriesFor (control : Name) : List Entry :=
  (Ledger.finite_closure.filter (·.endpoint == ``F0029.Finite.certify)).filterMap fun e =>
    if e.kind == .decidable then none else
    some { e with endpoint := control, discharge := match e.discharge with
      | .construction _ => .domain "control"
      | d => d }

def selfReviewed (control : Name) (d : Discharge) : MetaM (List Entry) := do
  return ((← findings control).filter (·.kind != .vacuous)).toList.map fun f =>
    { endpoint := control, kind := f.kind, key := f.key, digest := f.digest, discharge := d }

def expect (what : String) (errors : Array String) (marker : String) : MetaM Unit := do
  unless errors.any (·.contains marker) do
    throwError "control {what} was accepted: expected {marker}, got {errors}"

def audit (control : Name) : MetaM (Array String) :=
  check [control] [] (entriesFor control)

run_cmd liftTermElabM do
  -- The unchanged restatement passes under the original's entries.
  let ok ← audit ``same
  unless ok.isEmpty do throwError "unchanged restatement rejected: {ok}"
  expect "extra hypothesis" (← audit ``extraHypothesis) "unclassified hypothesis\t#6 prop Eq"
  expect "smuggled field" (← audit ``smuggledField)
    "unclassified field\t#2.F0029.StatementAudit.Controls.Premised.ready"
  expect "conditional conclusion" (← audit ``guardedConclusion)
    "unclassified conditional\t⊢.F0029.StatementAudit.Controls.Guarded.result Eq"
  expect "inductive conclusion" (← audit ``inductiveConclusion)
    "unclassified conditional\t⊢|F0029.StatementAudit.Controls.Shown.shown#0 Eq"
  expect "stuck conclusion" (← audit ``stuckConclusion)
    "unclassified conditional\t⊢>F0029.StatementAudit.Controls.Branch stuck F0029.StatementAudit.Controls.Branch.match_1"
  expect "stuck branch" (← audit ``stuckConclusion)
    "unclassified conditional\t⊢>F0029.StatementAudit.Controls.Branch|F0029.StatementAudit.Controls.Branch.match_1#0 Eq"
  expect "disjunction with a True side" (← audit ``orTrue)
    "unclassified conditional\t⊢ Or"
  expect "gate with a True branch" (← audit ``gated)
    "unclassified conditional\t⊢>F0029.StatementAudit.Controls.Gate stuck F0029.StatementAudit.Controls.Gate.match_1"
  expect "opaque" (← audit ``viaOpaque)
    "unclassified opaque\topaque F0029.StatementAudit.Controls.oracle"
  expect "implemented_by" (← audit ``viaImplemented)
    "unclassified opaque\timplemented_by F0029.StatementAudit.Controls.checkReady"
  expect "axiom" (← audit ``viaAxiom)
    "unclassified opaque\taxiom F0029.StatementAudit.Controls.Excused"
  -- A vacuous premise fails even when every finding has an entry.
  for v in [``vacuousFalse, ``vacuousClosed] do
    expect "vacuous" (← check [v] [] (← selfReviewed v (.domain "control"))) "vacuous premise #6"
  -- `native_decide` does not reduce in the kernel.
  expect "native decide" (← check [``native] [] (← selfReviewed ``native .kernel)) "depends on"
  -- A consumer must be audited and must use the endpoint.
  let wrong := (entriesFor ``extraHypothesis).map fun e =>
    { e with discharge := .construction ``same }
  expect "unaudited consumer" (← check [``extraHypothesis] [] wrong) "is not an audited endpoint"
  expect "unused consumer" (← check [``extraHypothesis, ``same] [] (wrong ++ entriesFor ``same))
    "does not use"
  -- Finding 5 of #491: no endpoint, a missing endpoint and an entry for an
  -- endpoint that is not audited (a premature headline) all fail.
  expect "empty endpoint list" (← check [] [] []) "no endpoints audited"
  expect "missing endpoint" (← check [`F0029.Missing.headline] [] []) "missing endpoint"
  expect "premature headline"
    (← check [``same] [] (entriesFor ``same ++ (← selfReviewed ``native .kernel)))
    "ledger entry for unaudited endpoint"
  -- A changed type under an unchanged key is unclassified, and its old entry stale.
  let moved := (entriesFor ``same).map fun e =>
    if e.key == "#4 prop Eq" then { e with digest := "0000000000000000" } else e
  expect "changed type" (← check [``same] [] moved) "stale ledger entry hypothesis #4 prop Eq"
  -- Shapes that hide an implication in the conclusion.
  let hidden := [(``leHides, "⊢>LE.le Eq"), (``ltHides, "⊢>LT.lt Eq"),
    (``memHides, "⊢>Membership.mem Eq"), (``notHides, "⊢>Not And"),
    (``iffHides, "⊢.Iff.mp ∀"), (``idHides, "⊢>id local"), (``existsHides, "⊢∃ local"),
    (``heqHides, "⊢ stuck HEq")]
  for (control, key) in hidden do
    expect key (← check [control] [] []) s!"unclassified conditional\t{key}"
  -- The ledger of the original rejects a changed statement under equal text.
  let moved (src dst : Name) : MetaM (List Entry) := do
    return (← selfReviewed src (.domain "control")).map ({ · with endpoint := dst })
  -- Both pairs print the same premise, so the text alone cannot tell them apart.
  for (a, b) in [(``bools, ``nats), (``deepSucc, ``deepPred)] do
    let text := fun n => do
      return ((← findings n).filter (·.key == "#1 prop Eq")).map (·.detail)
    unless (← text a) == (← text b) do throwError "control {b} prints differently"
  expect "changed type" (← check [``nats] [] (← moved ``bools ``nats))
    "unclassified hypothesis\t#1 prop Eq"
  expect "deep change" (← check [``deepPred] [] (← moved ``deepSucc ``deepPred))
    "unclassified hypothesis\t#1 prop Eq"
  expect "anonymous instance" (← check [``leMkHides] [] []) "unclassified conditional\t⊢>LE.le Eq"
  -- One literal moves the digest.
  expect "literal" (← check [``fromTwo] [] (← moved ``fromZero ``fromTwo))
    "unclassified hypothesis\t#1 prop LT.lt"
  expect "string literal" (← check [``saidUnsafe] [] (← moved ``saidSafe ``saidUnsafe))
    "unclassified hypothesis\t#1 prop Eq"
  -- A changed value two definitions down moves the closure hash, which every
  -- digest mixes in, unless that constant is spliced request data.
  let env ← getEnv
  let deps ← closure #[``viaBound]
  unless deps.contains ``innerBound do throwError "closure misses a transitive definition"
  let some (.defnInfo d) := env.find? ``innerBound | throwError "no innerBound"
  let patched := fun n => if n == ``innerBound then
    some (ConstantInfo.defnInfo { d with value := mkNatLit 3 }) else env.find? n
  if closureHashWith patched deps [] == closureHash env deps [] then
    throwError "control transitive definition was accepted"
  unless closureHashWith patched deps [``innerBound] == closureHash env deps [``innerBound] do
    throwError "a spliced value moved the closure hash"
  -- The statement must equal its reviewed reference.
  let refs := some [(``same, ``sameReference), (``extraHypothesis, ``sameReference)]
  let ok ← check [``same] [] (entriesFor ``same) [] refs
  unless ok.isEmpty do throwError "reference rejected the unchanged statement: {ok}"
  expect "reference" (← check [``extraHypothesis] [] (entriesFor ``extraHypothesis) [] refs)
    "statement differs from the reviewed reference"
  expect "no reference" (← check [``same] [] (entriesFor ``same) [] (some []))
    "no reviewed reference statement"
  -- The kernel discharge checks the instance closure, a summary has no
  -- opaque code, and a lookalike `ctorIdx` is reported.
  expect "opaque instance" (← check [``viaInstance] [] (← selfReviewed ``viaInstance .kernel))
    "instance F0029.StatementAudit.Controls.decPlain reaches"
  expect "opaque summary" (← check [``same] [``leakySummary] (entriesFor ``same))
    "unclassified opaque\topaque F0029.StatementAudit.Controls.oracleNat"
  expect "ctorIdx lookalike" (← check [``viaFakeIndex] [] [])
    "implemented_by F0029.StatementAudit.Controls.Fake.ctorIdx._impl"
  -- The module allowlist accepts the original under the reviewed finite policy.
  let ok ← allows ``same certifyPolicy
  unless ok.isEmpty do throwError "allowlist rejected the unchanged statement: {ok}"
  -- Requirement 1. Each helper's module is listed, so only the walk from the
  -- entries keeps it out.
  for (control, helper, m) in [(``proofSideExact, ``Pipeline.Exact, `Pipeline.Model),
      (``proofSideDead, ``TypedTLA.FnEnv.Dead, `TypedTLA.Mode)] do
    unless certifyPolicy.modules.contains m do throwError "control module {m} is not listed"
    expect s!"proof-side {helper}" (← allows control certifyPolicy)
      s!"{control}: forbidden {helper} from {m}"
  -- A mutual family is one declaration, so its other half is walked too.
  expect "mutual family" (← allows ``mutualFamily certifyPolicy [(← getEnv).mainModule])
    "forbidden Pipeline.Exact from Pipeline.Model"
  -- A constructor's fact is keyed by its field and head, so weakening it
  -- to `True` changes the key and not only a digest.
  let premises := fun (n : Name) => do
    return ((← findings n).filter (·.kind == .premise)).map (·.key)
  unless (← premises ``obliged) == #["F0029.StatementAudit.Controls.Obliged.mk#0 Eq"] do
    throwError "premise of obliged: {← premises ``obliged}"
  unless (← premises ``loose) == #["F0029.StatementAudit.Controls.Loose.mk#0 True"] do
    throwError "premise of loose: {← premises ``loose}"
  -- An opaque field the statement never projects is not reached.
  let opaques := fun (n : Name) => do
    return ((← findings n).filter (·.kind == .opaque)).map (·.key)
  unless (← opaques ``readsShown).isEmpty do
    throwError "unread opaque field reached: {← opaques ``readsShown}"
  unless (← opaques ``readsHidden) == #["opaque F0029.StatementAudit.Controls.oracleHalf"] do
    throwError "read opaque field missed: {← opaques ``readsHidden}"
  -- A policy with an entry its statements never use accepts the mutant
  -- that withholds it.
  let padded : Allowlist := ⟨[``Pipeline.Safe, ``Pipeline.Exact], ← modulesOf [``Pipeline.Safe]⟩
  unless (← acceptedPolicyMutants [``safeOnly] [] padded).contains "without entry Pipeline.Exact" do
    throwError "policy mutants missed an unused entry"
  -- A structure's meaning includes its fields, so an entry admits them.
  let fields ← allows ``fieldOnly ⟨[``Pipeline.Model], ← modulesOf [``Pipeline.Model]⟩
  unless fields.isEmpty do throwError "allowlist rejected a field of a listed structure: {fields}"
  -- Requirement 2. The shipped policies list TypedTLA.Inductive, and Safe
  -- fails without it.
  for p in [Allowlist.finite, Allowlist.filtered, Allowlist.fixedInduction, Allowlist.parametric,
      Allowlist.replay, Allowlist.rust] do
    unless p.modules.contains `TypedTLA.Inductive do throwError "a policy drops TypedTLA.Inductive"
  let safety : Allowlist := ⟨[``Pipeline.Safe], ← modulesOf [``Pipeline.Safe]⟩
  let ok ← allows ``safeOnly safety
  unless ok.isEmpty do throwError "allowlist rejected Safe under its own modules: {ok}"
  expect "Safe without Reachable"
    (← allows ``safeOnly { safety with modules := safety.modules.erase `TypedTLA.Inductive })
    "reaches TypedTLA.Reachable from unlisted TypedTLA.Inductive"
  -- Requirement 3. Plain action translation pulls in Pipeline.Fx, so the
  -- Rust policy lists it and a policy without it fails.
  unless Allowlist.rust.modules.contains `Pipeline.Fx do throwError "the Rust policy drops Pipeline.Fx"
  let plain : Allowlist :=
    ⟨[``Pipeline.Surface.Tr.Alg.act], ← modulesOf [``Pipeline.Surface.Tr.Alg.act]⟩
  unless plain.modules.contains `Pipeline.Fx do throwError "plain actions no longer reach Pipeline.Fx"
  let ok ← allows ``plainActions plain
  unless ok.isEmpty do throwError "allowlist rejected plain actions under their own modules: {ok}"
  expect "plain actions without Pipeline.Fx"
    (← allows ``plainActions { plain with modules := plain.modules.erase `Pipeline.Fx })
    "from unlisted Pipeline.Fx"
  -- Withholding any module of the reviewed policy names that module.
  for m in certifyPolicy.modules do
    expect s!"withheld {m}" (← allows ``same { certifyPolicy with modules := certifyPolicy.modules.erase m })
      s!"from unlisted {m}"
  -- The allowlist fails closed.
  expect "empty allowlist" (← allows ``same { entries := [], modules := [] }) "empty allowlist"
  expect "duplicate module" (← allows ``same
    { certifyPolicy with modules := `Pipeline.Model :: certifyPolicy.modules }) "duplicate"
  expect "unknown entry" (← allows ``same
    { certifyPolicy with entries := `F0029.Missing.meaning :: certifyPolicy.entries })
    "unknown allowlist entry"
  expect "unloaded module" (← allows ``same
    { certifyPolicy with modules := `Missing.Module :: certifyPolicy.modules }) "is not loaded"
  expect "core module" (← allows ``same
    { certifyPolicy with modules := `Init.Prelude :: certifyPolicy.modules }) "core module"
  expect "module no entry reaches" (← allows ``same
    { certifyPolicy with modules := `StatementAudit :: certifyPolicy.modules })
    "unused allowlist modules: [StatementAudit]"
  expect "entry the statement does not use" (← allows ``same
    { certifyPolicy with entries := ``Pipeline.Exact :: certifyPolicy.entries })
    "unused entry Pipeline.Exact"
  expect "unknown subject" (← allows ``same certifyPolicy [`Missing.Leaf]) "unknown subject module"
  expect "listed subject" (← allows ``same certifyPolicy [`FiniteVerdict]) "is in the allowlist"
  -- A spliced name must be an existing definition of data.
  expect "missing splice" (← check [``same] [] (entriesFor ``same) [`F0029.Missing.capture])
    "spliced F0029.Missing.capture does not exist"
  expect "theorem splice" (← check [``same] [] (entriesFor ``same) [``viaBound])
    "is not a definition"
  expect "predicate splice" (← check [``same] [] (entriesFor ``same) [``Bounded]) "is a Prop"
  expect "aliased predicate splice" (← check [``same] [] (entriesFor ``same) [``AliasBounded])
    "is a Prop"
  expect "proof splice" (← check [``same] [] (entriesFor ``same) [`F0029.StatementAudit.Controls.provedBound]) "is a Prop"
  expect "type splice" (← check [``same] [] (entriesFor ``same) [``BigNat]) "is a type"
  expect "type family splice" (← check [``same] [] (entriesFor ``same) [``Below]) "is a type"
  -- The digests follow a mutual family, so the hidden sibling's premise
  -- moves them even without the allowlist.
  unless (← closure #[``mutualFamily]).contains ``Pipeline.Exact do
    throwError "control mutual closure was accepted: the closure skips the hidden sibling"
  let ok ← check [``same] [] (entriesFor ``same) [``innerBound]
  unless ok.isEmpty do throwError "a data splice was rejected: {ok}"
  logInfo "statement audit controls rejected every weakening"

end F0029.StatementAudit.Controls
