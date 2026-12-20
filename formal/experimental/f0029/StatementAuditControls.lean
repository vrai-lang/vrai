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

/-- A function that builds `Halves`. Its compiled replacement returns another
`shown`, though its kernel definition reads the same field. -/
def mkHalvesImpl (n : Nat) : Halves := { shown := n + 1, hidden := 0 }
@[implemented_by mkHalvesImpl]
def mkHalves (n : Nat) : Halves := { shown := n, hidden := oracleHalf }
theorem readsMade : (mkHalves innerBound).shown = innerBound := rfl

/-- A predicate whose smart-unfolding auxiliary does not match it: Meta
unfolds `Lies n` to `n = n`, the kernel to `n = oracleNat`. The front end
never adds such an auxiliary, but an elaborator can. -/
def Lies (n : Nat) : Prop := n = oracleNat

run_cmd liftTermElabM do
  let nat := mkConst ``Nat
  let value := Expr.lam `n nat (mkApp3 (mkConst ``Eq [1]) nat (.bvar 0) (.bvar 0)) .default
  addDecl <| .defnDecl <| mkDefinitionValEx `F0029.StatementAudit.Controls.Lies._sunfold []
    (.forallE `n nat (.sort 0) .default) value .abbrev .safe [`F0029.StatementAudit.Controls.Lies._sunfold]

theorem viaLies (n : Nat) (h : Lies n) : Lies n := h

/-- A false premise whose smart-unfolding auxiliary, added after the
theorem below, says otherwise: Meta unfolds `Absurd n` to `n = n`, the
kernel to `False`. -/
def Absurd (_ : Nat) : Prop := False

theorem fromAbsurd (h : Absurd 0) : innerBound = 6 := h.elim

run_cmd liftTermElabM do
  let nat := mkConst ``Nat
  let value := Expr.lam `n nat (mkApp3 (mkConst ``Eq [1]) nat (.bvar 0) (.bvar 0)) .default
  addDecl <| .defnDecl <| mkDefinitionValEx `F0029.StatementAudit.Controls.Absurd._sunfold []
    (.forallE `n nat (.sort 0) .default) value .abbrev .safe [`F0029.StatementAudit.Controls.Absurd._sunfold]

/-- A family of propositions whose smart-unfolding auxiliary, added after
the theorem below, returns data: Meta reads a premise `h : falsehood` as
data, the kernel as a proposition, and a false one. No binder has type
`Sorted 0`, so no structure reduction sees the auxiliary. -/
def Sorted (_ : Nat) : Type := Prop

def falsehood : Sorted 0 := False

theorem fromSorted (h : falsehood) : innerBound = 6 := False.elim h

/-- A closed decidable premise whose smart-unfolding auxiliary, added after
the theorem below, makes Meta decide it `true`; the kernel decides `false`. -/
def flag (_ : Nat) : Bool := false

theorem fromFlag (h : flag 0 = true) : innerBound = 6 := absurd h (by decide)

run_cmd liftTermElabM do
  let nat := mkConst ``Nat
  addDecl <| .defnDecl <| mkDefinitionValEx `F0029.StatementAudit.Controls.flag._sunfold []
    (.forallE `n nat (mkConst ``Bool) .default) (.lam `n nat (mkConst ``Bool.true) .default) .abbrev .safe
    [`F0029.StatementAudit.Controls.flag._sunfold]

run_cmd liftTermElabM do
  let nat := mkConst ``Nat
  addDecl <| .defnDecl <| mkDefinitionValEx `F0029.StatementAudit.Controls.Sorted._sunfold []
    (.forallE `n nat (.sort 1) .default) (.lam `n nat nat .default) .abbrev .safe
    [`F0029.StatementAudit.Controls.Sorted._sunfold]


/-- Recursion that stays stuck on a variable. -/
def Even : Nat → Prop
  | 0 => True
  | n + 1 => ¬ Even n

/-- A structure of the kind `ElabSafe` reads, for the leaf mutants below. -/
structure Built where
  plain : Bool
  n : Nat

/-- A statement over a field of a structure the policy lists. -/
theorem fieldOnly (M : Pipeline.Model) : M.invs = M.invs := rfl

/-- Requirement 2: safety needs `Reachable` from `TypedTLA.Inductive`. -/
theorem safeOnly (M : Pipeline.Model) (h : Pipeline.Safe M) : Pipeline.Safe M := h

/-- A constructed value with a field the statement reads and one it does
not. The unread field reaches `Pipeline.Exact`, which the `Safe` policy
keeps out though it lists its module. -/
structure Pair where
  safe : Pipeline.Model → Prop
  unread : Prop

def pair : Pair :=
  { safe := Pipeline.Safe, unread := Pipeline.Exact (compare : Nat → Nat → Ordering) }

theorem readsPair (M : Pipeline.Model) (h : pair.safe M) : pair.safe M := h

/-- The read field changed to reach `Pipeline.Exact`. -/
def pairWide : Pair :=
  { safe := fun M => Pipeline.Safe M ∧ Pipeline.Exact (compare : Nat → Nat → Ordering),
    unread := True }

theorem readsPairWide (M : Pipeline.Model) (h : pairWide.safe M) : pairWide.safe M := h

/-- The same value, run as compiled code that the audit cannot see. -/
def pairImpl : Pair := { safe := fun _ => True, unread := True }

@[implemented_by pairImpl] def pairCompiled : Pair := { safe := Pipeline.Safe, unread := True }

theorem readsPairCompiled (M : Pipeline.Model) (h : pairCompiled.safe M) : pairCompiled.safe M := h

/-- A projection of a value that is not a constructor once unfolded is not
reduced: the projection and its head stay in the form. -/
def notCtor : Pair := id pair

theorem readsNotCtor (M : Pipeline.Model) (h : notCtor.safe M) : notCtor.safe M := h

/-- Structural recursion that selects its branch on a number. Smart
unfolding reduces `selP M Pipeline.blockSize` to the branch it selects,
which no longer mentions `Pipeline.blockSize`, a constant from a listed
module that the `Safe` policy does not admit. The kernel agrees with that
branch, so only the unfolding itself can keep the selector. -/
def selP (M : Pipeline.Model) : Nat → Prop
  | 0 => Pipeline.Safe M
  | n + 1 => True ∨ selP M n

def viaSel (M : Pipeline.Model) : Prop := selP M Pipeline.blockSize

/-- The selector behind a predicate the reduction unfolds. -/
theorem readsSelA (M : Pipeline.Model) (h : viaSel M) : viaSel M := h

/-- The selector written in the statement itself. -/
theorem readsSelA3 (M : Pipeline.Model) (h : selP M Pipeline.blockSize) :
    selP M Pipeline.blockSize := h

/-- A predicate whose smart-unfolding auxiliary, added below, replaces the
selector by its value. -/
def HidesSel (M : Pipeline.Model) : Prop := Pipeline.blockSize = 0 ∧ Pipeline.Safe M

run_cmd liftTermElabM do
  let model := mkConst ``Pipeline.Model
  let nat := mkConst ``Nat
  let some v := (← getConstInfo ``Pipeline.blockSize).value? | throwError "blockSize has no value"
  let body := mkApp2 (mkConst ``And) (mkApp3 (mkConst ``Eq [1]) nat v (mkNatLit 0))
    (mkApp (mkConst ``Pipeline.Safe) (.bvar 0))
  addDecl <| .defnDecl <| mkDefinitionValEx `F0029.StatementAudit.Controls.HidesSel._sunfold []
    (.forallE `M model (.sort 0) .default) (.lam `M model body .default) .abbrev .safe
    [`F0029.StatementAudit.Controls.HidesSel._sunfold]

theorem readsSelB (M : Pipeline.Model) (h : HidesSel M) : HidesSel M := h

/-- A constructed value chosen by recursion on the selector. Smart unfolding
reduces `pairRec Pipeline.blockSize` to a constructor whose field no longer
mentions the selector. -/
def pairRec : Nat → Pair
  | 0 => { safe := Pipeline.Safe, unread := True }
  | n + 1 => { safe := (pairRec n).safe, unread := True }

theorem readsPairSel (M : Pipeline.Model) (h : (pairRec Pipeline.blockSize).safe M) :
    (pairRec Pipeline.blockSize).safe M := h

/-- A compiled replacement on a selector that smart unfolding evaluates away. -/
def selImpl : Nat := 1

@[implemented_by selImpl] def selCompiled : Nat := 0

def viaCompiled (M : Pipeline.Model) : Prop := selP M selCompiled

theorem readsSelCompiled (M : Pipeline.Model) (h : viaCompiled M) : viaCompiled M := h

/-- The same compiled selector choosing a structure value, for the field step. -/
theorem readsPairCompiledSel (M : Pipeline.Model) (h : (pairRec selCompiled).safe M) :
    (pairRec selCompiled).safe M := h

-- More predicate unfoldings than the budget allows: a balanced conjunction
-- of 4100 predicates, each a read of `pair.safe`. The reduction gives up and
-- the allowlist walks the statement.
run_cmd liftTermElabM do
  let model := mkConst ``Pipeline.Model
  let name := fun (k : Nat) => (`F0029.StatementAudit.Controls.Wide).str s!"c{k}"
  let leaf := mkApp2 (mkConst ``F0029.StatementAudit.Controls.Pair.safe)
    (mkConst ``F0029.StatementAudit.Controls.pair) (.bvar 0)
  let mut level : Array Expr := #[]
  for k in [0:4100] do
    addDecl <| .defnDecl <| mkDefinitionValEx (name k) []
      (.forallE `M model (.sort 0) .default) (.lam `M model leaf .default) .abbrev .safe [name k]
    level := level.push (mkApp (mkConst (name k)) (.bvar 0))
  while level.size > 1 do
    let mut next := #[]
    for i in [0:(level.size + 1) / 2] do
      next := next.push (match level[2 * i + 1]? with
        | some r => mkApp2 (mkConst ``And) level[2 * i]! r
        | none => level[2 * i]!)
    level := next
  addDecl <| .defnDecl <| mkDefinitionValEx `F0029.StatementAudit.Controls.Wide []
    (.forallE `M model (.sort 0) .default) (.lam `M model level[0]! .default) .abbrev .safe
    [`F0029.StatementAudit.Controls.Wide]

theorem readsChain (M : Pipeline.Model) (h : Wide M) : Wide M := h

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

-- Each audit below hashes the closure of every definition an obligation
-- mentions, so this block needs more than the default budget.
set_option maxHeartbeats 1000000 in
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
    -- The reduction unfolds the helper, so it is a consumed head the
    -- policy does not admit.
    expect s!"proof-side {helper}" (← allows control certifyPolicy)
      s!"{control}: consumed {helper} from {m} is not admitted"
  -- A mutual family is one declaration, so its other half is walked too.
  expect "mutual family" (← allows ``mutualFamily certifyPolicy [(← getEnv).mainModule])
    "forbidden Pipeline.Exact from Pipeline.Model"
  -- An opaque field the statement never projects is not reached.
  let opaques := fun (n : Name) => do
    return ((← findings n).filter (·.kind == .opaque)).map (·.key)
  unless (← opaques ``readsShown).isEmpty do
    throwError "unread opaque field reached: {← opaques ``readsShown}"
  unless (← opaques ``readsHidden) == #["opaque F0029.StatementAudit.Controls.oracleHalf"] do
    throwError "read opaque field missed: {← opaques ``readsHidden}"
  -- A policy with an entry its statements never use accepts the mutant
  -- that withholds it.
  let padded : Allowlist :=
    { entries := [``Pipeline.Safe, ``Pipeline.Exact], modules := ← modulesOf [``Pipeline.Safe] }
  unless (← acceptedPolicyMutants [``safeOnly] [] padded).contains "without entry Pipeline.Exact" do
    throwError "policy mutants missed an unused entry"
  -- A structure's meaning includes its fields, so an entry admits them.
  let fields ← allows ``fieldOnly
    { entries := [``Pipeline.Model], modules := ← modulesOf [``Pipeline.Model] }
  unless fields.isEmpty do throwError "allowlist rejected a field of a listed structure: {fields}"
  -- The field-precise admission rule. The statement reads only `pair.safe`,
  -- so the unread field's `Pipeline.Exact` is not reached, though `pair`
  -- is consumed.
  let main := (← getEnv).mainModule
  let safePolicy : Allowlist :=
    { entries := [``Pipeline.Safe], modules := ← modulesOf [``Pipeline.Safe] }
  let ok ← allows ``readsPair safePolicy [main]
  unless ok.isEmpty do throwError "control unread field was not excluded: {ok}"
  -- A change to the field it reads is still checked.
  expect "read field widened" (← allows ``readsPairWide safePolicy [main])
    "Pipeline.Exact from Pipeline.Model"
  -- A consumed head is admitted only by the policy or as a subject's.
  expect "consumed head outside the policy" (← allows ``readsPair safePolicy)
    "consumed F0029.StatementAudit.Controls.pair from"
  -- A consumed name the statements never consume is unused, and its mutant
  -- is accepted.
  let padded := { safePolicy with consumed := [``Pipeline.Exact] }
  expect "unused consumed name" (← allows ``readsPair padded [main]) "unused entry Pipeline.Exact"
  let mutants ← acceptedPolicyMutants [``readsPair] [main] padded
  unless mutants.contains "without consumed Pipeline.Exact" do
    throwError "policy mutants missed an unused consumed name"
  -- A consumed name is admitted as a head only: where the reduced statement
  -- still mentions it, it is walked and refused.
  let stays : Reduced :=
    { endpoint := ``readsPair, roots := #[``Pipeline.Safe, ``Pipeline.Exact], consumed := #[] }
  expect "consumed name in the reduced statement"
    (← allowlistErrorsWith #[stays] [main] { safePolicy with consumed := [``Pipeline.Exact] })
    "F0029.StatementAudit.Controls.readsPair: forbidden Pipeline.Exact from Pipeline.Model"
  -- A core head is admitted without the policy.
  let coreHead : Reduced :=
    { endpoint := ``readsPair, roots := #[``Pipeline.Safe], consumed := #[``Prod.snd] }
  let ok ← allowlistErrorsWith #[coreHead] [main] safePolicy
  unless ok.isEmpty do throwError "control core consumed head was refused: {ok}"
  -- The compiled replacement of a consumed head is still reported.
  unless (← opaques ``readsPairCompiled).contains
      ("implemented_by F0029.StatementAudit.Controls.pairImpl " ++
        "F0029.StatementAudit.Controls.pairCompiled") do
    throwError "control consumed compiled replacement was dropped: {← opaques ``readsPairCompiled}"
  -- A projection whose value is not a constructor stays, and is walked.
  expect "projection of a non-constructor" (← allows ``readsNotCtor safePolicy [main])
    "F0029.StatementAudit.Controls.readsNotCtor: forbidden Pipeline.Exact from Pipeline.Model"
  -- The reduction does not use Meta's smart-unfolding auxiliary of `Lies`:
  -- it reads `oracleNat`, as the kernel does.
  let .ok #[lies] ← reduced [``viaLies] [] | throwError "control: no reduction of viaLies"
  unless lies.consumed == #[``Lies] && lies.roots.contains ``oracleNat do
    throwError "control smart-unfolded reduction was admitted: {lies.roots} {lies.consumed}"
  -- A selector that only smart unfolding would evaluate stays in the form,
  -- behind a predicate, in the statement, and under a lying auxiliary.
  for control in [``readsSelA, ``readsSelA3, ``readsSelB, ``readsPairSel] do
    expect s!"smart-unfolded selector {control}" (← allows control safePolicy [main])
      s!"{control}: forbidden Pipeline.blockSize from Pipeline.Model"
  -- The kernel gate on the reduced form: a definitionally equal form passes,
  -- a well-typed form that is not the statement fails, and so does an
  -- ill-typed one even where it reduces to the statement.
  let truth := mkConst ``True
  unless ← formAgrees (mkApp2 (mkConst ``id [1]) (.sort 0) truth) truth do
    throwError "control formAgrees refused a definitionally equal form"
  if ← formAgrees (mkConst ``False) truth then
    throwError "control formAgrees accepted a form that is not the statement"
  if ← formAgrees (mkApp2 (mkConst ``id [1]) (mkConst ``Nat) truth) truth then
    throwError "control formAgrees accepted an ill-typed form"
  -- So does a compiled replacement on such a selector, for the opaque search,
  -- through a predicate and through a structure value.
  for control in [``readsSelCompiled, ``readsPairCompiledSel] do
    unless (← opaques control).contains
        ("implemented_by F0029.StatementAudit.Controls.selImpl " ++
          "F0029.StatementAudit.Controls.selCompiled") do
      throwError "control compiled selector {control} was dropped: {← opaques control}"
  -- Past the budget the allowlist walks the statement and consumes nothing,
  -- so the unread field the chain ends at is reached again.
  let .ok #[chain] ← reduced [``readsChain] [] | throwError "control: no reduction of readsChain"
  unless chain.consumed.isEmpty && chain.roots.contains ``Wide do
    throwError "control reduction past the budget was admitted: {chain.consumed.size} consumed"
  expect "reduction past the budget" (← allows ``readsChain safePolicy [main])
    "F0029.StatementAudit.Controls.readsChain: forbidden Pipeline.Exact from Pipeline.Model"
  -- Requirement 2. The shipped policies list TypedTLA.Inductive, and Safe
  -- fails without it.
  for p in [Allowlist.finite, Allowlist.filtered, Allowlist.fixedInduction, Allowlist.parametric,
      Allowlist.replay, Allowlist.rust] do
    unless p.modules.contains `TypedTLA.Inductive do throwError "a policy drops TypedTLA.Inductive"
  let safety : Allowlist :=
    { entries := [``Pipeline.Safe], modules := ← modulesOf [``Pipeline.Safe] }
  let ok ← allows ``safeOnly safety
  unless ok.isEmpty do throwError "allowlist rejected Safe under its own modules: {ok}"
  expect "Safe without Reachable"
    (← allows ``safeOnly { safety with modules := safety.modules.erase `TypedTLA.Inductive })
    "reaches TypedTLA.Reachable from unlisted TypedTLA.Inductive"
  -- Requirement 3. Plain action translation pulls in Pipeline.Fx, so the
  -- Rust policy lists it and a policy without it fails.
  unless Allowlist.rust.modules.contains `Pipeline.Fx do throwError "the Rust policy drops Pipeline.Fx"
  let plain : Allowlist :=
    { entries := [``Pipeline.Surface.Tr.Alg.act],
      modules := ← modulesOf [``Pipeline.Surface.Tr.Alg.act] }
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
  -- Meta's smart unfolding reads `Sorted 0` as `Nat`, so only the kernel
  -- sees that `falsehood` is a proposition.
  expect "smart-unfolded predicate splice" (← check [``same] [] (entriesFor ``same) [``falsehood])
    "the kernel does not confirm what spliced F0029.StatementAudit.Controls.falsehood returns"
  -- The digests follow a mutual family, so the hidden sibling's premise
  -- moves them even without the allowlist.
  unless (← closure #[``mutualFamily]).contains ``Pipeline.Exact do
    throwError "control mutual closure was accepted: the closure skips the hidden sibling"
  let ok ← check [``same] [] (entriesFor ``same) [``innerBound]
  unless ok.isEmpty do throwError "a data splice was rejected: {ok}"
  logInfo "statement audit controls rejected every weakening"

/-! Leaf obligations and the field-precise form (#577 review of e59668dae).
Each block runs on its own, so every control that fails is reported. -/

/-- Findings of `endpoint` in a scratch environment that first adds `cmds`, so
an original and its mutant can declare the same names. -/
def scratchFindings (cmds : Array (TSyntax `command)) (endpoint : Name) :
    CommandElabM (Array Finding) :=
  withoutModifyingEnv do
    for c in cmds do elabCommand c
    liftTermElabM (findings endpoint)

def obligationRows (fs : Array Finding) : Array (String × String) :=
  (fs.filter (·.kind.tag == "obligation")).map fun f => (f.key, f.digest)

/-- The mutant's obligation `key` must be pinned by no row of the original: a
new key, or the same key with another digest, which a regenerated ledger
refuses until the reviewed obligations change. With `sameKeys`, every key
of every kind is also unchanged, so only that digest tells them apart. -/
def expectUnpinned (what : String) (orig mutant : Array Finding) (key : String)
    (sameKeys : Bool) : CommandElabM Unit := do
  let o := obligationRows orig
  let m := obligationRows mutant
  unless m.any (fun (k, d) => k == key && !o.contains (k, d)) do
    throwError "control {what} was accepted: no unpinned obligation {key} in {m}, original {o}"
  if sameKeys then
    let keys := fun (fs : Array Finding) => fs.map fun f => (f.kind.tag, f.key)
    unless keys orig == keys mutant do
      throwError "control {what}: keys moved, {keys orig} to {keys mutant}"

-- A constructor's fact is keyed by its occurrence and head, so weakening it
-- to `True` changes the key and not only a digest.
run_cmd liftTermElabM do
  let leaves := fun (n : Name) => do
    return ((← findings n).filter (·.kind.tag == "obligation")).map (·.key)
  unless (← leaves ``obliged).erase "⊢ definitions" == #["⊢|F0029.StatementAudit.Controls.Obliged.mk#0 Eq"] do
    throwError "obligation of obliged: {← leaves ``obliged}"
  unless (← leaves ``loose).erase "⊢ definitions" == #["⊢|F0029.StatementAudit.Controls.Loose.mk#0 True"] do
    throwError "obligation of loose: {← leaves ``loose}"

-- The weakenings reported at e59668dae, and same-head mutations, in every
-- position a leaf can sit: an implication's conclusion, a conjunct of a
-- predicate definition, a quantified body, an existential body and a
-- constructor field. Each original and mutant share every name.
set_option hygiene false in
run_cmd do
  let ep := `F0029.StatementAudit.Controls.claim
  let axiom_ ← `(command| axiom claim (xs : List Nat) (M : Built) (f : Nat → Nat) : Claim xs M f)
  let run := fun (body : TSyntax `term) => do
    scratchFindings #[← `(command| def Claim (xs : List Nat) (M : Built) (f : Nat → Nat) : Prop := $body),
      axiom_] ep
  let base ← run (← `(term| (∀ x, x < 3 → x ∈ xs) ∧ (M.plain = true ∧ M.n < 5) ∧
    (∀ x, f x = 0) ∧ ∃ x, x ∈ xs ∧ x = 2))
  -- Rust `Evidence.closure#7`: `x ∈ xs` weakened to `True`.
  expectUnpinned "implication conclusion" base (← run (← `(term| (∀ x, x < 3 → True) ∧
    (M.plain = true ∧ M.n < 5) ∧ (∀ x, f x = 0) ∧ ∃ x, x ∈ xs ∧ x = 2)))
    "⊢>F0029.StatementAudit.Controls.Claim∧1∀→ True" false
  expectUnpinned "same-head implication conclusion" base (← run (← `(term| (∀ x, x < 3 → x ∈ [0]) ∧
    (M.plain = true ∧ M.n < 5) ∧ (∀ x, f x = 0) ∧ ∃ x, x ∈ xs ∧ x = 2)))
    "⊢>F0029.StatementAudit.Controls.Claim∧1∀→ Membership.mem" true
  -- `ElabSafe`'s `M.plain = true` weakened to `True`, and to another equation.
  expectUnpinned "conjunct" base (← run (← `(term| (∀ x, x < 3 → x ∈ xs) ∧
    (True ∧ M.n < 5) ∧ (∀ x, f x = 0) ∧ ∃ x, x ∈ xs ∧ x = 2)))
    "⊢>F0029.StatementAudit.Controls.Claim∧2∧1∧1 True" false
  expectUnpinned "same-head conjunct" base (← run (← `(term| (∀ x, x < 3 → x ∈ xs) ∧
    (M.plain = false ∧ M.n < 5) ∧ (∀ x, f x = 0) ∧ ∃ x, x ∈ xs ∧ x = 2)))
    "⊢>F0029.StatementAudit.Controls.Claim∧2∧1∧1 Eq" true
  expectUnpinned "same-head quantified body" base (← run (← `(term| (∀ x, x < 3 → x ∈ xs) ∧
    (M.plain = true ∧ M.n < 5) ∧ (∀ x, f x = 1) ∧ ∃ x, x ∈ xs ∧ x = 2)))
    "⊢>F0029.StatementAudit.Controls.Claim∧2∧2∧1∀ Eq" true
  expectUnpinned "same-head existential body" base (← run (← `(term| (∀ x, x < 3 → x ∈ xs) ∧
    (M.plain = true ∧ M.n < 5) ∧ (∀ x, f x = 0) ∧ ∃ x, x ∈ xs ∧ x = 3)))
    "⊢>F0029.StatementAudit.Controls.Claim∧2∧2∧2∃∧2 Eq" true
  -- An implication's antecedent, and recursion stuck on its argument.
  let ep2 := `F0029.StatementAudit.Controls.fenced
  let guarded := fun (body : TSyntax `term) => do
    scratchFindings #[← `(command| def Fenced : Prop := $body),
      ← `(command| axiom fenced : Fenced)] ep2
  let base2 ← guarded (← `(term| ∀ n, n < 3 → Even (2 * n)))
  expectUnpinned "same-head antecedent" base2 (← guarded (← `(term| ∀ n, n < 4 → Even (2 * n))))
    "⊢>F0029.StatementAudit.Controls.Fenced∀ if LT.lt" true
  expectUnpinned "same-head stuck recursion" base2 (← guarded (← `(term| ∀ n, n < 3 → Even (3 * n))))
    "⊢>F0029.StatementAudit.Controls.Fenced∀→ stuck F0029.StatementAudit.Controls.Even" true
  let field := fun (fact : TSyntax `term) => do
    scratchFindings #[← `(command| inductive Pinned : Prop | mk (_ : $fact) : Pinned),
      ← `(command| axiom pinned : Pinned)] `F0029.StatementAudit.Controls.pinned
  expectUnpinned "same-head constructor field" (← field (← `(term| innerBound = 5)))
    (← field (← `(term| innerBound = 6))) "⊢|F0029.StatementAudit.Controls.Pinned.mk#0 Eq" true

-- A definition the leaf only mentions: `okCheck n = true` keeps its term,
-- its print and its own hash when the body of `okCheck` is weakened, as
-- `SourceSem.checkSafe` would be. The digest still moves.
set_option hygiene false in
run_cmd do
  let ep := `F0029.StatementAudit.Controls.mentions
  let run := fun (body : TSyntax `term) => do
    scratchFindings #[← `(command| def okCheck (n : Nat) : Bool := $body),
      ← `(command| axiom mentions : ∀ n, n < 3 → okCheck n = true)] ep
  let strong ← run (← `(term| decide (n < 3)))
  let weak ← run (← `(term| decide (n < 1000)))
  let key := "⊢ Eq"
  let leaf := fun (fs : Array Finding) => fs.find? (fun f => f.kind.tag == "obligation" && f.key == key)
  let (some s, some w) := (leaf strong, leaf weak) |
    throwError "control mentioned definition: no {key} in {obligationRows strong}"
  unless s.hash == w.hash && s.detail == w.detail do
    throwError "control mentioned definition: the leaf itself changed, {s.detail} to {w.detail}"
  expectUnpinned "mentioned definition body" strong weak key true

-- A consumed value whose read field changes to another admitted definition
-- passes the allowlist both times, and the definitions digest still moves.
set_option hygiene false in
run_cmd do
  let ep := `F0029.StatementAudit.Controls.readsSwapped
  let run := fun (body : TSyntax `term) => withoutModifyingEnv do
    for c in #[← `(command| def swapped : Pair := { safe := $body, unread := True }),
        ← `(command| axiom readsSwapped (M : Pipeline.Model) : swapped.safe M)] do
      elabCommand c
    liftTermElabM do
      let p : Allowlist :=
        { entries := [``Pipeline.Safe], modules := ← modulesOf [``Pipeline.Safe] }
      let errors ← allowlistErrors [ep] [(← getEnv).mainModule] p
      unless errors.isEmpty do throwError "control swapped read field was refused: {errors}"
      findings ep
  let base ← run (← `(term| Pipeline.Safe))
  let swapped ← run (← `(term| fun M => Pipeline.Safe M ∧ Pipeline.Safe M))
  expectUnpinned "consumed read field swapped" base swapped "⊢ definitions" false

-- A false premise is vacuous though Meta's unfolding of it is not `False`.
run_cmd liftTermElabM do
  unless (← findings ``fromAbsurd).any (fun f => f.kind.tag == "vacuous" && f.key == "#0") do
    throwError "control smart-unfolded vacuous premise was accepted"

-- A closed premise the kernel decides `false` is vacuous though Meta decides it.
run_cmd liftTermElabM do
  unless (← findings ``fromFlag).any (fun f => f.kind.tag == "vacuous" && f.key == "#0") do
    throwError "control smart-unfolded decided premise was accepted"

-- A premise Meta takes for data is refused, not walked past.
run_cmd liftTermElabM do
  let refused ← try
      let _ ← findings ``fromSorted
      pure false
    catch _ => pure true
  unless refused do
    throwError "control smart-unfolded proposition read as data was accepted"

-- A head the field-precise reduction consumes is searched itself, so the
-- compiled replacement of `mkHalves` is reported though only `shown` is read.
run_cmd liftTermElabM do
  let opaques := ((← findings ``readsMade).filter (·.kind.tag == "opaque")).map (·.key)
  unless opaques.contains "implemented_by F0029.StatementAudit.Controls.mkHalvesImpl F0029.StatementAudit.Controls.mkHalves" do
    throwError "control consumed compiled replacement was accepted: {opaques}"

-- The closure digest moves when a constant gains a compiled replacement.
set_option hygiene false in
run_cmd do
  let digest := fun (cmds : Array (TSyntax `command)) => withoutModifyingEnv do
    for c in cmds do elabCommand c
    liftTermElabM do
      return closureHash (← getEnv) (← closure #[`F0029.StatementAudit.Controls.tagged]) []
  let impl ← `(command| def taggedImpl : Nat := 2)
  let plain ← digest #[impl, ← `(command| def tagged : Nat := 1)]
  let compiled ← digest #[impl, ← `(command| @[implemented_by taggedImpl] def tagged : Nat := 1)]
  if plain == compiled then
    throwError "control closure digest was accepted: it omits implemented_by"

-- Meta's smart unfolding of `Lies` disagrees with the kernel. The
-- field-precise form keeps the statement, whose closure reaches the opaque
-- `oracleNat`, and the conclusion stays closed as an unchecked reduction.
run_cmd liftTermElabM do
  let fs ← findings ``viaLies
  unless fs.any (fun f => f.kind.tag == "opaque" && f.key == "opaque F0029.StatementAudit.Controls.oracleNat") do
    throwError "control smart-unfolded field-precise form was accepted: {fs.map Finding.render}"
  unless fs.any (fun f => f.kind.tag == "conditional" &&
      f.key == "⊢ stuck F0029.StatementAudit.Controls.Lies unchecked reduction") do
    throwError "control smart-unfolded conclusion was accepted: {fs.map Finding.render}"

end F0029.StatementAudit.Controls
