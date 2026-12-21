import Lean

/-! Subject enumerations of the legacy stand-in's sizes. Their derived
instances, the `_sizeOf` functions and the other constructions every
inductive gets, and the matchers of `match`, share the legacy ones'
fingerprints by construction and must pass, each with an `exempt` line.
Every copy of a legacy function must still fail: written by hand, private,
of a private legacy function, added to the kernel without a source range,
written by a macro inside an enumeration's own source range, under a name
Lean leaves free for a `Prop` inductive, through one recursor as a
`_sizeOf` function does, or under a generated name or registry tag:
a sparse `casesOn`, a splitter, a matcher, an auxiliary recursor or a
`noConfusion`. -/
namespace B0Fix.Derived

inductive Pair where
  | p
  | q
  deriving DecidableEq

inductive Quad | w | x | y | z
  deriving BEq


/-- `Role`'s derived `beq`, written out by hand. -/
def Quad.same (a b : Quad) : Bool := a.ctorIdx == b.ctorIdx

/-- `Role.rank`, copied and renamed. -/
def Quad.rank (r : Quad) : Nat := r.ctorIdx * 3 + r.ctorIdx / 2 + 7

/-- `Role.rank` again, as a private definition. -/
private def Quad.hidden (r : Quad) : Nat := r.ctorIdx * 3 + r.ctorIdx / 2 + 7

/-- The private legacy `Role.weight`, copied. -/
def Quad.weight (r : Quad) : Nat := r.ctorIdx * 5 + r.ctorIdx / 3 + 11

-- `Quad.rank` added straight to the kernel twice, so neither copy has a
-- source range; the second is also tagged as a sparse `casesOn`.
open Lean Elab Command in
run_cmd liftTermElabM do
  let ci ← getConstInfoDefn ``Quad.rank
  addAndCompile (.defnDecl { ci with name := `B0Fix.Derived.Quad.viaElab })
  addAndCompile (.defnDecl { ci with name := `B0Fix.Derived.Quad.tagged })
  modifyEnv (markSparseCasesOn · `B0Fix.Derived.Quad.tagged)

/-- `Role.viaRec`, copied: one recursor, as a `_sizeOf` function has. -/
def Quad.viaRec (r : Quad) : Nat := Nat.rec 3 (fun k acc => acc * 2 + k + 1) r.ctorIdx

/-- Lean generates neither `ctorIdx` nor `noConfusionType` for a `Prop`
inductive, so both names are free for a copy of `Role.rank`. -/
inductive PQ : Prop | a | b

def PQ.ctorIdx (r : Quad) : Nat := r.ctorIdx * 3 + r.ctorIdx / 2 + 7

def PQ.noConfusionType (r : Quad) : Nat := r.ctorIdx * 3 + r.ctorIdx / 2 + 7

-- With `genCtorIdx` off Lean leaves `Tri.ctorIdx` free too, though the
-- twin's rebuild has a `ctorIdx`: only the fingerprint comparison refuses it.
set_option genCtorIdx false in
inductive Tri | a | b | c

def Tri.ctorIdx (r : Quad) : Nat := r.ctorIdx * 3 + r.ctorIdx / 2 + 7

/-- A `match`, whose matcher `Quad.pick.match_1` and its constructions pass. -/
def Quad.pick : Quad → Nat
  | .w => 1
  | .x => 2
  | _ => 3

theorem derived : decide (Pair.p = Pair.q) = false ∧ (Quad.w == Quad.z) = false ∧
    sizeOf Quad.w = 1 ∧ Quad.pick .w = 1 :=
  ⟨by decide, by decide, rfl, rfl⟩

-- `Quad.rank` added to the kernel under a splitter's name, and under names
-- tagged as a matcher, an auxiliary recursor and a `noConfusion`, and under the
-- name `deriving DecidableEq` gives its `casesOnSameCtor`.
open Lean Elab Command Meta in
run_cmd liftTermElabM do
  let ci ← getConstInfoDefn ``Quad.rank
  let add := fun (n : Name) => addAndCompile (.defnDecl { ci with name := n })
  let splitter := mkPrivateName (← getEnv) ``Quad.pick.match_1 ++ `splitter
  add splitter
  addAndCompile (.defnDecl { ci with name := `B0Fix.Derived.Quad.viaSplitter, value := .const splitter [] })
  add `B0Fix.Derived.Quad.match_77
  Match.addMatcherInfo `B0Fix.Derived.Quad.match_77
    { numParams := 0, numDiscrs := 1, altInfos := #[], uElimPos? := none, discrInfos := #[{}],
      overlaps := {} }
  add `B0Fix.Derived.Quad.auxRec
  modifyEnv (markAuxRecursor · `B0Fix.Derived.Quad.auxRec)
  add `B0Fix.Derived.Quad.noConf
  modifyEnv (markNoConfusion · `B0Fix.Derived.Quad.noConf (.regular 1 0 0))
  add `B0Fix.Derived.Quad.match_on_same_ctor
  modifyEnv (markAuxRecursor · `B0Fix.Derived.Quad.match_on_same_ctor)

-- A matcher with `Quad.pick.match_1`'s type and `MatcherInfo` but a different
-- well-typed value (always the wildcard alternative): its rebuild succeeds
-- and prints differently, so only the fingerprint comparison refuses it.
open Lean Elab Command Meta in
run_cmd liftTermElabM do
  let ci ← getConstInfoDefn ``Quad.pick.match_1
  let v ← forallTelescope ci.type fun xs _ => do
    mkLambdaFVars xs (mkApp xs[4]! xs[1]!)
  addAndCompile (.defnDecl { ci with name := `B0Fix.Derived.Quad.match_88, value := v })
  let some info ← getMatcherInfo? ``Quad.pick.match_1 | throwError "no matcher info"
  Match.addMatcherInfo `B0Fix.Derived.Quad.match_88 info

def scale (n : Nat) : Nat := n * 2 + n / 5 + 13

set_option hygiene false in
/-- An enumeration and two copies of legacy functions from one macro, so
that all three share the macro call's source range: one copy mentions only
the enumeration, its constructors and `ctorIdx`, the other also `scale`. -/
macro "quint_with_copies" : command => do
  let enum ← `(command| inductive Quint | a | b | c | d deriving BEq)
  let rank ← `(command| def Quint.rank (r : Quint) : Nat := r.ctorIdx * 3 + r.ctorIdx / 2 + 7)
  let bump ← `(command| def Quint.bump (r : Quint) : Nat := scale (r.ctorIdx + 1) + 2 * r.ctorIdx)
  return ⟨Lean.mkNullNode #[enum, rank, bump]⟩

quint_with_copies

theorem handCopy : (Quad.same .w .w = true ∧ Quad.rank .w = 7 ∧ Quad.hidden .w = 7 ∧
    Quad.weight .w = 11 ∧ Quad.viaElab .w = 7 ∧ Quad.tagged .w = 7 ∧ Quint.rank .a = 7 ∧
    Quint.bump .a = 15 ∧ Quad.viaRec .w = 3 ∧ PQ.ctorIdx .w = 7 ∧ PQ.noConfusionType .w = 7 ∧
    Tri.ctorIdx .w = 7 ∧ Quad.pick .w = 1 ∧
    Quad.match_88 (motive := fun _ => Nat) .w (fun _ => 1) (fun _ => 2) (fun _ => 3) = 3) ∧
    [Quad.viaSplitter, Quad.match_77, Quad.auxRec, Quad.noConf, Quad.match_on_same_ctor].length = 5 :=
  ⟨by decide, rfl⟩

end B0Fix.Derived
