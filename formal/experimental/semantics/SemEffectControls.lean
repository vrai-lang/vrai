import SemEngine
import SemVerdictControls

/-!
# Effects pilot: the effect fragment on its fixtures

`fixtures/write_read.spock` binds one effect interface, `Log`, to three handlers. Each step
writes a value at one key and reads that key back. `read_back` says the value read is the
value written. The Rust engine reports `mem` ok with 15 states, `tail` ok with 13, and `zero`
failing `State::read_back` on a two-state trace. The independent semantics, with its effect
fragment, agrees on each.

`fixtures/counters_pilot.spock` binds `Counter` once and holds instances that can be told
apart: `left` starts at 10, `right` at 20, each key of `cells` at 0. Shadow fields count what
each instance should hold; the invariants compare them with what an operation returns. Its
`swapped` model binds the two initial instances the other way round, and Rust reports
`State::left_ok` failing after one `bump_left`. The wrong-path, crossed-key, dropped,
used-twice and aliased variants (`counters_confused`, `counters_crossed`, `counters_dropped`,
`counters_twice`, `counters_aliased`) break the handle discipline: Rust rejects each before
checking, and so does the source semantics at load (`SemFrame`, `blockHandles`).
`counters_branch` is the discipline's boundary: Rust accepts it, and load refuses it. The Rust
outcomes are asserted by `just experimental-semantics-rust`.

`mem_safe` and `tail_safe` check their closures directly. They are regression controls: the
guarantee for `tail` is derived by substitution in `SemEffectLink` (`tail_source_safe`).

The closures are computed by `explore`, a breadth-first search with fuel, and then checked
by `checkSafe`, which does not trust the search.
-/

namespace SourceSem.EffectControls
open SourceSem SourceSem.Fixtures

/-- Breadth-first exploration with fuel: the states found, in order of discovery. -/
def explore (ctx : Ctx) : Nat → List Val → List Val → List Val
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, v :: todo, seen =>
    let new := (successors ctx v).filter (· ∉ seen)
    explore ctx n (todo ++ new) (seen ++ new)

def closureOf (g : Surface.Graph) (m : String) (fuel : Nat) : List Val :=
  match load g m with
  | .ready ctx starts => explore ctx fuel starts starts
  | _ => []

/-- `Mem` keeps the property, over the 15 states Rust reports. -/
theorem mem_safe : Safe writeRead "mem" ∧ (closureOf writeRead "mem" 64).length = 15 :=
  ⟨checkSafe_sound (S := closureOf writeRead "mem" 64) (by decide +kernel), by decide +kernel⟩

/-- `Tail` keeps it, over the 13 states Rust reports. -/
theorem tail_safe : Safe writeRead "tail" ∧ (closureOf writeRead "tail" 64).length = 13 :=
  ⟨checkSafe_sound (S := closureOf writeRead "tail" 64) (by decide +kernel), by decide +kernel⟩

def node (i : Nat) : Val := .atom "Node" i

def zeroLog (w : Int) : Val := .record "Zero" ["writes"] (.ofList [.int w])

def wr (round got want : Int) (a b : Val) : Val :=
  .record "State" ["round", "got", "want", "logs"]
    (.ofList [.int round, .int got, .int want, .map (.ofList [node 0, node 1]) (.ofList [a, b])])

/-- The trace Rust reports for `zero`: write 1 at `a`, read back 0. -/
def zeroTrace : List Val := [wr 0 0 0 (zeroLog 0) (zeroLog 0), wr 1 0 1 (zeroLog 1) (zeroLog 0)]

/-- `Zero` breaks the property on that trace, and both orders of failure name it. -/
theorem zero_violation :
    checkReported writeRead "zero" zeroTrace (.predicateFalse 0) = true ∧
    checkSafe writeRead "zero" (closureOf writeRead "zero" 64) = false := by
  decide +kernel

/-! ## Counters -/

def cell (n : Int) : Val := .record "Cell" ["n"] (.ofList [.int n])

def nodes (x y : Val) : Val := .map (.ofList [node 0, node 1]) (.ofList [x, y])

def ct (steps lv rv sl sr : Int) (l r : Val) (ca cb : Int) (sc : Int) (sk : Nat) (xa xb : Val) : Val :=
  .record "State" ["steps", "lv", "rv", "seen_l", "seen_r", "left", "right", "cv", "seen_c", "seen_k", "cells"]
    (.ofList [.int steps, .int lv, .int rv, .int sl, .int sr, l, r, nodes (.int ca) (.int cb), .int sc,
      node sk, nodes xa xb])

def ct0 (l r : Val) : Val := ct 0 10 20 10 20 l r 0 0 0 0 (cell 0) (cell 0)

/-- Distinct initial values keep the invariants over the 70 states Rust reports. -/
theorem counters_safe :
    Safe countersPilot "good" ∧ (closureOf countersPilot "good" 256).length = 70 :=
  ⟨checkSafe_sound (S := closureOf countersPilot "good" 256) (by decide +kernel), by decide +kernel⟩

/-- The swapped initialization fails `left_ok` on Rust's trace: `left` starts at 20, so one
`bump_left` returns 21 where 11 is owed. -/
theorem swapped_violation :
    checkReported countersPilot "swapped"
      [ct0 (cell 20) (cell 10), ct 1 11 20 21 20 (cell 21) (cell 10) 0 0 0 0 (cell 0) (cell 0)]
      (.predicateFalse 0) = true := by
  decide +kernel

/-- The refusal a load ends in, if it ends in a frame gap. -/
def frameGap : Loaded → Option String
  | .gap (.frame w) => some w
  | _ => none

/-- **Handle discipline**: the five variants Rust rejects statically are refused at load,
each for the reason Rust gives. Wrong path: `left`'s result stored in `right`. Crossed key: the
instance taken at `k` put back at `j`. Dropped: an operation's result not put back. Twice: a
second operation on an instance already consumed. Aliased: `self.left` moved to a local by
`let`, which Rust allows only for an operation or a put-back. -/
theorem handle_refusals :
    frameGap (load countersConfused "confused") = some "handle discipline: instance put in the wrong place" ∧
    frameGap (load countersCrossed "crossed") = some "handle discipline: instance put in the wrong place" ∧
    frameGap (load countersDropped "dropped") = some "handle discipline: instance not put back exactly once" ∧
    frameGap (load countersTwice "twice") = some "handle discipline: instance used twice: p" ∧
    frameGap (load countersAliased "aliased") = some "handle discipline: unsupported use of an instance" := by
  decide +kernel

/-- **Seven more shapes Rust rejects, refused at load.** A name rebound over a live instance
(`shadow`); an instance taken at a key that is not a parameter (`key_rebind`); `self` bound as a
value and its field reused (`selfalias_dup`, `selfalias_twice`); an action's resulting state
bound and its instance reused (`action_dup`); an instance made in a step (`fresh_drop`); and an
operation in a function (`fn_op`). `SemAdmission` ties every fixture's admission to Rust's. -/
theorem probe_refusals :
    frameGap (load probeShadow "good") = some "handle discipline: instance name rebound" ∧
    frameGap (load probeKeyRebind "good") = some "handle discipline: unsupported use of an instance" ∧
    frameGap (load probeSelfaliasDup "good") = some "handle discipline: unsupported use of an instance" ∧
    frameGap (load probeSelfaliasTwice "good") = some "handle discipline: unsupported use of an instance" ∧
    frameGap (load probeActionDup "good") = some "handle discipline: unsupported use of an instance" ∧
    frameGap (load probeFreshDrop "good") = some "handle discipline: instance made outside init" ∧
    frameGap (load probeFnOp "good") = some "handle discipline: instance in a function" := by
  decide +kernel

/-- **The admitted fragment is an allowlist.** The 16 second-round variants Rust rejects are
each refused at load with the handle discipline: fresh instances in a step or placed twice or
dropped, rebinding through tuple patterns or nested blocks, constant keys, operations in nested
branches, and `self` reached through blocks, branches, tuples and function arguments. So are a
field copy (`right: self.left`), a field of a bound state record copied, a key's name reused for
the instance taken at it, one name bound twice by a pattern, a table comprehension with a
constant key or over a set, state fields holding instances in a tuple or a sequence, and two
shapes Rust admits (listed exceptions in `SemAdmission`): a key parameter rebound to a constant,
and an unused function with a state parameter. A handler record in an instance field, and a
handler parameter given a handler record, are refused earlier, by the record-literal check. -/
theorem variant_refusals :
    ([
      (varFieldFreshInStep, "handle discipline: unsupported use of an instance"),
      (varFreshWholeRecord, "handle discipline: instance made outside init"),
      (varInitFreshDroppedTuple, "handle discipline: unsupported use of an instance"),
      (varInitFreshTuple, "handle discipline: unsupported use of an instance"),
      (varInitFreshTwice, "handle discipline: instance not put back exactly once"),
      (varInstRebindTuplepat, "handle discipline: instance name rebound"),
      (varKeyAliasTwoTakes, "handle discipline: instance not put back exactly once"),
      (varKeyRebindInnerQuant, "handle discipline: unsupported use of an instance"),
      (varKeyTupleRebind, "handle discipline: instance name rebound"),
      (varNestedBlockRebind, "handle discipline: unsupported use of an instance"),
      (varNestedIf, "handle discipline: unsupported use of an instance"),
      (varSelfBlockalias, "handle discipline: unsupported use of an instance"),
      (varSelfFnarg, "handle discipline: unsupported use of an instance"),
      (varSelfIfalias, "handle discipline: unsupported use of an instance"),
      (varSelfTuple, "handle discipline: unsupported use of an instance"),
      (varSelfTupleNested, "handle discipline: unsupported use of an instance"),
      (countersCopy, "handle discipline: unsupported use of an instance"),
      (varKeyParamRebound, "handle discipline: unsupported use of an instance"),
      (varSelfRecordLocal, "handle discipline: unsupported use of an instance"),
      (varKeyPatternReuse, "handle discipline: instance name rebound"),
      (varFnStateUnused, "handle discipline: instance or state as a parameter"),
      (varDupPattern, "handle discipline: unsupported use of an instance"),
      (varMapofConstKey, "handle discipline: unsupported use of an instance"),
      (varMapofSetDomain, "handle discipline: unsupported use of an instance"),
      (varTupleField, "handle discipline: instance in an unsupported field"),
      (varSeqField, "handle discipline: instance in an unsupported field")
    ] : List (Surface.Graph × String)).all (fun (g, w) => frameGap (load g "good") = some w) = true ∧
    [varHandlerLiteral, varFnHandlerParam].all
      (fun g => match load g "good" with | .gap (.construct "record type" _) => true | _ => false) =
      true := by
  decide +kernel

/-- **Operations commit, and results keep their shape.** Each third-round variant Rust rejects,
and three shapes Rust admits (listed exceptions in `SemAdmission`: a key bound by a `let`, a key
parameter rebound by a `let`, and `one_of` over a nonempty literal after an operation), is
refused at load with the reason given. Mirrored from the Rust discipline: after an operation a
`require` and `one_of` are refused (Rust admits `one_of` over a nonempty literal set there; load
refuses every `one_of`); an operation's result is bound as `h` when the interface declares it to
return `Self` and as `(h, r)` when it returns a pair. -/
theorem commit_refusals :
    ([
      (var3V01PairAsInst, "handle discipline: operation result bound with the wrong shape"),
      (var3V02SelfOpDestructured, "handle discipline: operation result bound with the wrong shape"),
      (var3V03AliasFieldDup, "handle discipline: unsupported use of an instance"),
      (var3V04AliasFieldDrop, "handle discipline: unsupported use of an instance"),
      (var3V05ComputedKey, "handle discipline: unsupported use of an instance"),
      (var3V06FieldKey, "handle discipline: unsupported use of an instance"),
      (var3V07TwoKeysSameTable, "handle discipline: unsupported use of an instance"),
      (var3V08NestedComp, "handle discipline: unsupported use of an instance"),
      (var3V09InstInActioncall, "handle discipline: instance not put back exactly once"),
      (var3V10AnyTailInst, "handle discipline: instance not put back exactly once"),
      (var3V11ShadowParamTuple, "handle discipline: unsupported use of an instance"),
      (var3V12InstInTuple, "handle discipline: unsupported use of an instance"),
      (var3V13CopyTable, "handle discipline: unsupported use of an instance"),
      (var3V14Swap, "handle discipline: instance put in the wrong place"),
      (var3V15MoveThenUse, "handle discipline: instance used twice: l"),
      (var3V17RequireAfter, "handle discipline: a `require` after an operation"),
      (var3V18UpdateComputedKey, "handle discipline: instance put in the wrong place"),
      (var3V19HandlerField, "handle discipline: instance in an unsupported field"),
      (var3V21AliasParamAction, "handle discipline: unsupported use of an instance"),
      (var3V22OneOfAfterOp, "handle discipline: `one_of` after an operation"),
      (var3V23AliasValid, "handle discipline: unsupported use of an instance"),
      (var3V24NewViaPathCall, "handle discipline: unsupported use of an instance"),
      (var3V26SingleBinderInit, "handle discipline: operation result bound with the wrong shape"),
      (var4OneOfLiteralAfter, "handle discipline: `one_of` after an operation"),
      (var4RefutableAfter, "handle discipline: unsupported use of an instance"),
      (var4RequireNested, "handle discipline: unsupported use of an instance")
    ] : List (Surface.Graph × String)).all (fun (g, w) => frameGap (load g "good") = some w) = true := by
  decide +kernel

/-- **The boundary refuses, it does not skip.** An operation inside an `if` branch is outside
the shapes the discipline reads. Rust accepts the model (70 states); load refuses it rather
than pass it unchecked. -/
theorem handle_boundary :
    frameGap (load countersBranch "branch") = some "handle discipline: unsupported use of an instance" := by
  decide +kernel

/-! ## Keyed isolation

Over every step of the closure, a key's instance changes only when its own count does: an
operation at one key leaves every other key's instance unchanged. The crossed model breaks
it, so the check discriminates: on the crossed model's first step (write at `a`, instance put
back at `b`), `b`'s instance changes while its count does not. The crossed model itself is
refused at load (`handle_refusals`). -/

def cellsOf (v : Val) : Option (List Val) := match v with
  | .record _ names vs => match field "cells" names vs.toList with
    | some (.map _ xs) => some xs.toList | _ => none
  | _ => none

def countsOf (v : Val) : Option (List Val) := match v with
  | .record _ names vs => match field "cv" names vs.toList with
    | some (.map _ xs) => some xs.toList | _ => none
  | _ => none

/-- Every key whose instance changed from `v` to `w` also changed its count. -/
def isolated (v w : Val) : Bool :=
  match cellsOf v, cellsOf w, countsOf v, countsOf w with
  | some c, some c', some n, some n' =>
    c.length = c'.length && (List.zip (List.zip c c') (List.zip n n')).all
      (fun ((x, x'), (m, m')) => x = x' || m != m')
  | _, _, _, _ => false

def isolatedOver (g : Surface.Graph) (m : String) (S : List Val) : Bool :=
  match load g m with
  | .ready ctx _ => S.all fun v => (successors ctx v).all (isolated v)
  | _ => false

/-! ## Bounded table keys -/

def intMap (ks : List Int) (v : Int) : Val := .map (.ofList (ks.map .int)) (.ofList (ks.map fun _ => .int v))

def bk (round : Int) (m : Val) (b : Val) : Val := .record "State" ["round", "m", "b"] (.ofList [.int round, m, b])

def bk0 : Val := bk 0 (intMap [0, 1] 0) (intMap [0, 1] 0)

def mv (x y : Int) : Val := .map (.ofList [.int 0, .int 1]) (.ofList [.int x, .int y])

/-- **The generated check reads bounded table keys.** In `bounded_keys`, a map whose key type
is a range is checked at every key and every value, as the Rust engine checks it: with a slot
per key (`m`) or whole (`b`, 100 keys). `within` is safe over the 6 states Rust reports. In
each other model the check fails on the trace Rust reports, naming the field: keys 2 and 3 at
the initial state (`at_init`) or after a step (`at_step`), key 100 in the whole map
(`big_key`), and a value past 2 (`value_past`). Beside a false invariant, the generated
check is named first (`with_invariant`). -/
theorem bounded_keys :
    Safe boundedKeys "within" ∧ (closureOf boundedKeys "within" 32).length = 6 ∧
    checkReported boundedKeys "at_init" [bk 0 (intMap [0, 1, 2, 3] 0) (intMap [0, 1] 0)]
      (.predicateFalse 0) = true ∧
    checkReported boundedKeys "at_step" [bk0, bk 1 (intMap [0, 1, 2, 3] 0) (intMap [0, 1] 0)]
      (.predicateFalse 0) = true ∧
    checkReported boundedKeys "big_key" [bk0, bk 1 (intMap [0, 1] 0) (intMap [99, 100] 0)]
      (.predicateFalse 0) = true ∧
    checkReported boundedKeys "value_past"
      [bk0, bk 1 (mv 1 0) (intMap [0, 1] 0), bk 2 (mv 2 0) (intMap [0, 1] 0), bk 3 (mv 3 0) (intMap [0, 1] 0)]
      (.predicateFalse 0) = true ∧
    checkReported boundedKeys "with_invariant" [bk0, bk 1 (intMap [0, 1, 2, 3] 0) (intMap [0, 1] 0)]
      (.predicateFalse 0) = true ∧
    checkReported boundedKeys "with_invariant" [bk0, bk 1 (intMap [0, 1, 2, 3] 0) (intMap [0, 1] 0)]
      (.predicateFalse 1) = false :=
  ⟨checkSafe_sound (S := closureOf boundedKeys "within" 32) (by decide +kernel), by decide +kernel⟩

/-- The breadth-first exploration of the corpus `keyed_log` models finds as many states as
Rust's exploration counts (103 and 83). This is a count of the explored lists, not a proof
that they are closed, and no verdict is claimed. -/
theorem keyed_log_counts :
    (closureOf keyedLog "mem" 400).length = 103 ∧ (closureOf keyedLog "tail" 400).length = 83 := by
  decide +kernel

theorem keyed_isolation :
    isolatedOver countersPilot "good" (closureOf countersPilot "good" 256) = true ∧
    isolated (ct0 (cell 10) (cell 20)) (ct 1 10 20 10 20 (cell 10) (cell 20) 1 0 1 0 (cell 0) (cell 1))
      = false := by
  decide +kernel


/-- **Implementations match their interface, and choices stay out of values.** An
implementation whose operation differs from the interface in its result or parameter types, or
that lacks one of its operations, is refused at load, whether or not the model uses that
operation; the result shape of a binding is read from the interface. A refutable `let` inside a
quantifier and an `any` used as a value, over a set or a range, are refused too: they are never
pure. Rust rejects each of these. -/
theorem conformance_refusals :
    ([
      (var5M01TraitPairImplSelf, "handle discipline: an operation implemented with another signature: reset"),
      (var5M02TraitSelfImplPair, "handle discipline: an operation implemented with another signature: reset"),
      (var5M03TraitSelfImplPairPairbind, "handle discipline: an operation implemented with another signature: reset"),
      (var5M04TraitSelfImplPairUnused, "handle discipline: an operation implemented with another signature: reset"),
      (var5M05TraitSelfImplPairAddUsed, "handle discipline: an operation implemented with another signature: add"),
      (var5M06ImplMissingUnusedOp, "handle discipline: an operation not implemented: reset"),
      (var5M07ImplParamTypeDiffers, "handle discipline: an operation implemented with another signature: add"),
      (var5N11QuantRefutableBody, "handle discipline: unsupported use of an instance"),
      (var5N31AnyValueAfter, "handle discipline: unsupported use of an instance"),
      (var5N32AnyRangeValueAfter, "handle discipline: unsupported use of an instance")
    ] : List (Surface.Graph × String)).all (fun (g, w) => frameGap (load g "good") = some w) = true := by
  decide +kernel


/-- **Interfaces and implementations are checked as Rust checks them.** Each fifth-round
variant Rust rejects, and seven more controls, is refused at load with the reason given:
- an implementation whose parameter, range, set, tuple or result types differ from the
interface's, that drops `self` or adds a parameter, or that implements a `spec` read, a read or
a borrowed read as a plain function, an action or a moving read;
- an interface that names its handler as a result, has two operations of one name, has a read
that gives an instance, an operation that is not an action, or a constructor that does not
return `Self`;
- a handler that is not a struct, and a method defined twice across two implementations on one
handler, bound or not;
- an implementation's own action, not an operation of the interface, called on an instance (the
result shape is read from the interface, which has no such operation). -/
theorem trait_refusals :
    ([
      (var6ExtraImplOpCalled, "handle discipline: unsupported use of an instance"),
      (var6Q01ParamTypesSwapped, "handle discipline: an operation implemented with another signature: mix"),
      (var6Q04TwoTraitsOneHandler, "handle discipline: a method defined twice: Cell::reset"),
      (var6Q05bRangeParamDiffers, "handle discipline: an operation implemented with another signature: lim"),
      (var6Q06bNestedTupleDiffers, "handle discipline: an operation implemented with another signature: nest"),
      (var6Q07SpecVsFn, "handle discipline: an operation implemented with another signature: peek"),
      (var6Q07bReadVsAction, "handle discipline: an operation implemented with another signature: peek"),
      (var6Q08TraitNamesHandler, "handle discipline: an operation that returns neither Self nor Self and a result: reset"),
      (var6Q09SetParamDiffers, "handle discipline: an operation implemented with another signature: st"),
      (var6Q10SelfDropped, "handle discipline: an operation implemented with another signature: reset"),
      (var6Q11ExtraParam, "handle discipline: an operation implemented with another signature: reset"),
      (var6Q12RetNonselfDiffers, "handle discipline: an operation implemented with another signature: peek"),
      (var6Q13TwoTraitsClashUnbound, "handle discipline: a method defined twice: Cell::reset"),
      (var6DeclConstructorNotSelf, "handle discipline: a constructor that does not return Self: new"),
      (var6DeclOpNotAction, "handle discipline: an operation that is not an action: reset"),
      (var6DeclReadGivesInstance, "handle discipline: a read that gives an instance: copy"),
      (var6DeclTwoOpsOneName, "handle discipline: two operations of an interface share a name"),
      (var6UnboundTwoOps, "handle discipline: two operations of an interface share a name"),
      (var6UnboundBadConstructor, "handle discipline: a constructor that does not return Self: mk"),
      (var6HandlerNotStruct, "handle discipline: a handler that is not a struct: Tag"),
      (var6ImplReadMovesSelf, "handle discipline: an operation implemented with another signature: peek")
    ] : List (Surface.Graph × String)).all (fun (g, w) => frameGap (load g "good") = some w) = true := by
  decide +kernel

/-- A frame gap at the intended check, even for the missing binding which used
to slip through the frame and be refused incidentally during construction. -/
theorem admission_refusals :
    ([
      ([var7NegZeroLo, var7NegZeroHi, var7NegZeroHiEx, var7NegZeroReverse, var7NegZeroRet],
        "an operation implemented with another signature: tick"),
      ([var7NegZeroRead], "an operation implemented with another signature: peek"),
      ([var7IfaceInFieldOther], "interface nested in a field"),
      ([var7IfaceResultNested], "interface in a signature"),
      ([var7IfaceConst], "interface in a constant"),
      ([var7Variant, var7VariantNamed, var7CarrierInAlias, var7CarrierInVariant], "opaque alias or payload"),
      ([var7Binder, var7BinderState, var7BinderHidden, var7NestedAnnotation], "opaque local type"),
      ([var7ReadAsInst, var7ReadSpecAction, var7ReadStateTag, var7SpecInStep], "borrowed read in an action"),
      ([var7CtorAsMethod, var7CtorReplacement], "constructor called on an instance"),
      ([var7WrongIface, var7MapWrongIface], "instance put in the wrong place"),
      ([var7MayStop, var7OpFailAfter, var7HiddenFailure, var7ChainGuard, var7ChooseEmpty,
        var7LeftThenGuard], "operation may block after commitment"),
      ([var7UnusedField], "no handler for D"),
      ([var7NoBinding, var7BindingVacuous, var7UnusedCtl, var7TableNoBinding,
        var7UnboundSibling], "no handler for E")
    ] : List (List Surface.Graph × String)).all (fun (gs, w) =>
      gs.all fun g => frameGap (load g "m") = some ("handle discipline: " ++ w)) = true := by
  decide +kernel

/-- Both handler choices must refuse the same invalid caller before evaluation.
The smaller cases cover a nested type, a helper, an alias and each label separately. -/
theorem keyed_caller_refusals :
    ([
      (var7LocalInterface, ["mem", "tail"], "opaque local type"),
      (var7LocalInterfaceNested, ["m"], "opaque local type"),
      (var7LocalInterfaceHelper, ["m"], "opaque local type"),
      (var7LocalInterfaceAlias, ["m"], "opaque alias or payload"),
      (var7UpdateLabels, ["mem", "tail"], "unsupported use of an instance"),
      (var7UpdateLabelKey, ["m"], "unsupported use of an instance"),
      (var7UpdateLabelValue, ["m"], "unsupported use of an instance"),
      (var7UpdateLabelPlain, ["m"], "named method argument")
    ] : List (Surface.Graph × List String × String)).all (fun (g, ms, w) =>
      ms.all fun m => frameGap (load g m) = some ("handle discipline: " ++ w)) = true := by
  decide +kernel

/-- Check rejection at frame construction, before evaluating a constant or stepping
into a derived field. In particular, the other model's binding must not contaminate
the valid selection in the same file. -/
theorem expression_root_admission :
    ([
      ([var7RootDerivedLocal, var7RootConstLocal], "opaque local type"),
      ([var7RootDerivedHandle, var7RootUnusedCarrier], "instance in a derived field"),
      ([var7RootConstQualified], "qualified access to an opaque type"),
      ([var7RootFnLabel], "named call argument"),
      ([var7RootConstLabel, var7RootDerivedLabel, var7RootUnusedDerived, var7RootPlainFn,
        var7RootRangeFn, var7RootRangeLocal, var7RootRangeTuple], "named method argument")
    ] : List (List Surface.Graph × String)).all (fun (gs, w) =>
      gs.all fun g => frameGap (load g "m") = some ("handle discipline: " ++ w)) = true ∧
    frameGap (load var7RootConstSibling "sibling") = some "handle discipline: named method argument" ∧
    [var7RootDerivedOk, var7RootConstOk, var7RootConstSibling, var7RootFnPositional, var7RootPlainFnOk].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- Pure calls on self resolve on the caller's owner. The second carrier's
derived field reaches a helper chain even when no action calls its methods. -/
theorem pure_self_calls :
    ([
      ([var7PureUnknown, var7PureForeign, var7PureStatic, var7PureArity, var7PureNested,
        var7PureOpArg, var7PureTail], "unsupported use of an instance"),
      ([var7PureCollision], "a method defined twice: S::bogus"),
      ([var7PureHelper, var7PureFreeCaller, var7PureChainMissing], "instance in a function"),
      ([var7PureDerived], "instance in a derived field")
    ] : List (List Surface.Graph × String)).all (fun (gs, w) =>
      gs.all fun g => frameGap (load g "m") = some ("handle discipline: " ++ w)) = true ∧
    [var7PureSplit, var7PureDerivedCall, var7PureChainOk].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- Declaration admission excludes laws independently of the binding or type parameters. -/
theorem admitted_traits_law_free {items : List Surface.Item} {t : Surface.TraitItem}
    (h : itemsRead items = .ok ()) (ht : .trait t ∈ items) : t.laws = [] := by
  unfold itemsRead at h
  split at h
  · contradiction
  · rename_i absent
    have valid := List.find?_eq_none.mp absent _ ht
    simp at valid
    exact valid.2

/-- A source restriction, distinct from a diagnostic triggered by a
particular specialization or invalid binder. -/
private def outsideFragment (g : Surface.Graph) : Bool :=
  frameGap (load g "m") == some "handle discipline: outside monomorphic fragment"

/-- The bound twin is the existing private-local control. The other pairs
have no binding, and one declaration is generic with two laws. -/
theorem effect_law_admission :
    [(var7LawBound, "E"), (var7LawUnused, "Spare"), (var7LawGeneric, "Spare")].all
      (fun (g, name) => frameGap (load g "m") =
        some ("handle discipline: law on effect " ++ name)) = true ∧
    [var7LawGenericOk].all outsideFragment = true ∧
    [var7LocalInterfacePrivate, var7LawUnusedOk].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- A successful scan of any single namespace gives unique keys. -/
private theorem keys_unique {α : Type} [DecidableEq α] {keys : List α}
    (h : firstDuplicate [] keys = none) : keys.Nodup :=
  (scan h).1
where
  scan {seen keys : List α} (ok : firstDuplicate seen keys = none) :
      keys.Nodup ∧ ∀ key ∈ keys, key ∉ seen := by
    induction keys generalizing seen with
    | nil => simp
    | cons k ks ih =>
      simp only [firstDuplicate] at ok
      split at ok
      · contradiction
      · rename_i fresh
        obtain ⟨nodup, disjoint⟩ := ih ok
        refine ⟨List.nodup_cons.mpr ⟨fun mem => disjoint k mem (by simp), nodup⟩, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | m
        · exact fresh
        · exact fun mem => disjoint x m (List.mem_cons_of_mem _ mem)

/-- A successful declaration check gives unique keys over all collected
callables, including declarations no model selects. -/
theorem callable_keys_unique {items : List Surface.Item}
    (h : duplicateCallable [] (callableKeys items) = none) :
    (callableKeys items).Nodup :=
  keys_unique (by simpa [duplicateCallable] using h)

/-- Each scope is checked independently, including every implementation's
parameter list and every named constructor payload. -/
theorem declaration_names_unique {items : List Surface.Item} {es : List Surface.ModelEntry}
    (h : duplicateDeclaration items es = none) :
    ∀ scope ∈ declarationScopes items es, scope.2.Nodup := by
  rintro ⟨kind, names⟩ mem
  apply keys_unique
  unfold duplicateDeclaration at h
  simpa using List.findSome?_eq_none_iff.mp h _ mem

/-- The first repeated name wins inside a scope. The generic-first
struct, unused generic field and unused generic method are conservative
refusals. The other negatives are rejected by the default Rust checker. -/
theorem declaration_name_admission :
    ([
      ([var7NamesStructExtra], "type H"),
      ([var7NamesAlias, var7NamesCross, var7NamesReverse, var7NamesGenericLast,
        var7NamesGeneric], "type R"),
      ([var7NamesGenericParam], "type parameter T"),
      ([var7NamesFieldDupe, var7NamesDerived], "field n"),
      ([var7NamesPayload, var7NamesGenericField], "field x"),
      ([var7NamesRepeat], "field y"),
      ([var7NamesConstructor], "constructor First"),
      ([var7NamesConstDupe], "constant X"),
      ([var7NamesBinding], "model constant X"),
      ([var7NamesParamDupe], "parameter a"),
      ([var7NamesParamOrder], "parameter b"),
      ([var7NamesFree, var7NamesMethod, var7NamesGenericMethod], "parameter p")
    ] : List (List Surface.Graph × String)).all (fun (gs, name) =>
      gs.all fun g => frameGap (load g "m") =
        some ("handle discipline: " ++ name ++ " is declared twice")) = true ∧
    [var7NamesConstant, var7NamesDupeDeclParam, var7NamesFnOk,
     var7NamesOther, var7NamesPayloadOk].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- Declaration order determines which key is repeated first. Binding and
reachability do not change the namespace of a callable. -/
theorem callable_admission :
    ([
      ([var7KeyUnused, var7KeyLift], "m", "a method defined twice: H::tick"),
      ([var7KeyPlain, var7KeySplit], "good", "a method defined twice: State::ok"),
      ([var7KeyDerived], "m", "a method defined twice: S::go"),
      ([var7KeyDerivedPair, var7KeyDerivedLast], "m", "a method defined twice: Spare::flag"),
      ([var7KeyFunction, var7KeyFreePlain, var7KeyMixed], "m", "a function defined twice: f"),
      ([var7KeyOrder], "m", "a function defined twice: g")
    ] : List (List Surface.Graph × String × String)).all (fun (gs, m, w) =>
      gs.all fun g => frameGap (load g m) = some ("handle discipline: " ++ w)) = true ∧
    [var7KeyOwners, var7KeyField, var7KeyLiftOk].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- No free function or action that passes declaration admission can acquire
a receiver from the state selected later. -/
theorem free_callables_receiverless {items : List Surface.Item} {f : Surface.FnItem}
    (h : itemsRead items = .ok ()) (hf : .fn f ∈ items) : f.selfParam = none := by
  unfold itemsRead at h
  split at h
  · contradiction
  · rename_i absent
    simpa using List.find?_eq_none.mp absent _ hf

/-- The selected state has a method of the requested name, but a free
function cannot obtain its receiver. The no-effect cases are uncalled. -/
theorem free_receiver_admission :
    ([
      ([var7OwnerMove, var7OwnerBorrow], "check"),
      ([var7OwnerFnBorrow, var7OwnerActionMove], "unused")
    ] : List (List Surface.Graph × String)).all (fun (gs, name) =>
      gs.all fun g => frameGap (load g "m") =
        some ("handle discipline: receiver on a free callable " ++ name)) = true ∧
    [var7OwnerFree, var7OwnerMethod, var7OwnerActionOk].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- The default declaration pass excludes function-level type parameters
and both kinds of ghost field, even on declarations that nobody uses. -/
theorem default_feature_boundary {items : List Surface.Item}
    (h : items.findSome? defaultFeatureIssue = none) :
    (∀ f, .fn f ∈ items → f.typeParams = []) ∧
    (∀ i, .impl i ∈ items → ∀ f ∈ i.items, f.typeParams = []) ∧
    (∀ s, .struct s ∈ items →
      (∀ d ∈ s.fields, d.name.text.startsWith "#" = false) ∧
      (∀ d ∈ s.derived, d.name.text.startsWith "#" = false)) := by
  have clean := List.findSome?_eq_none_iff.mp h
  refine ⟨fun f hf => ?_, fun i hi f hf => ?_, fun s hs => ?_⟩
  · simpa [defaultFeatureIssue, defaultFeatureIssue.checkFn] using clean _ hf
  · have methods := List.findSome?_eq_none_iff.mp (show i.items.findSome?
        defaultFeatureIssue.checkFn = none from clean _ hi)
    simpa [defaultFeatureIssue.checkFn] using methods _ hf
  · simpa [defaultFeatureIssue] using clean _ hs

/-- Uncalled declarations participate. A generic impl alone reaches
the fragment gate. A generic method fails the feature check earlier. -/
theorem default_feature_admission :
    ([
      ([var7FeatGhost, var7FeatUnused, var7FeatDerived], "unsupported ghost fields"),
      ([var7FeatSingle, var7FeatDuplicate, var7FeatAction, var7FeatMethod, var7FeatBoth],
        "unsupported generic functions")
    ] : List (List Surface.Graph × String)).all (fun (gs, w) =>
      gs.all fun g => frameGap (load g "m") = some ("handle discipline: " ++ w)) = true ∧
    [var7FeatGenericImpl].all outsideFragment = true ∧
    [var7FeatField, var7FeatVisible, var7FeatPlain, var7FeatMethodOk].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- The selected actions have exactly the inputs supplied by runBody. -/
theorem behavior_signature {state : String} {aliases : List (String × Surface.TypeExpr)}
    {init next : Surface.FnItem} (h : behaviorIssue state aliases init next = none) :
    init.kind = .action ∧ init.selfParam = none ∧ init.params = [] ∧
    returnsState state aliases init.ret = true ∧
    next.kind = .action ∧ next.selfParam ≠ none ∧ next.params = [] ∧
    returnsState state aliases next.ret = true := by
  unfold behaviorIssue at h
  repeat' first | contradiction | split at h
  cases hi : init.kind <;> cases hn : next.kind <;> simp_all <;> contradiction

/-- Expression children inherit the receiver. A type written inside the
same expression checks its range bounds without any receiver. -/
theorem body_receiver_scope {bad paths specs : List String} {n : Nat} {hasSelf : Bool}
    {k : Surface.ExprKind} {s : Surface.Span}
    (h : EffectTypes.bodyIssue bad paths specs (n + 1) hasSelf (.mk k s) = none) :
    (k = .selfValue → hasSelf = true) ∧
    (∀ t ∈ EffectTypes.exprTypes k,
      EffectTypes.boundsIssue (EffectTypes.bodyIssue bad paths specs n false) 64 t = none) ∧
    (∀ e ∈ children k, EffectTypes.bodyIssue bad paths specs n hasSelf e = none) := by
  have clean (a b : Option String) :
      a.orElse (fun _ => b) = none ↔ a = none ∧ b = none := by
    cases a <;> simp [Option.orElse]
  simp only [EffectTypes.bodyIssue, clean, List.findSome?_eq_none_iff] at h
  refine ⟨?_, h.2⟩
  rintro rfl
  simpa using h.1

/-- Check unbound uses even in dead branches, type bounds, private
helpers and closures. The unused generic method and the named state
parameter are conservative refusals. -/
theorem receiver_admission :
    ([
      ([var7RecvInitSelf, var7RecvInitBorrow, var7RecvInitParam, var7RecvDouble],
        "init takes parameters"),
      ([var7RecvInitFn], "init is an action"),
      ([var7RecvInitScalar], "init must return the state"),
      ([var7RecvNextFn], "next is an action"),
      ([var7RecvNextArg, var7RecvNextNoarg, var7RecvNextWrong, var7RecvNextState],
        "next must take only self"),
      ([var7RecvNextScalar], "next must return the state"),
      ([var7RecvNextSelf, var7RecvHidden, var7RecvFree, var7RecvMethod,
        var7RecvHandlerHelper, var7RecvCtor, var7RecvConst, var7RecvBound,
        var7RecvSignature, var7RecvClosure, var7RecvGenericUnused], "self without a receiver")
    ] : List (List Surface.Graph × String)).all (fun (gs, w) =>
      gs.all fun g => frameGap (load g "m") = some ("handle discipline: " ++ w)) = true ∧
    [var7RecvValid, var7RecvSelfType, var7RecvSelfAliasChain, var7RecvNextBorrowEffect,
     var7RecvInitAlt, var7RecvMethodOk, var7RecvDerived, var7RecvClosureOk, var7RecvConstOk,
     var7RecvAliasOk, var7RecvSignatureOk].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- With a checked interface list, looking up a name from either
end selects the same declaration, including its operation signatures. -/
theorem interface_lookup_agrees {items : List Surface.Item} {ts : List Surface.TraitItem}
    (h : checkedInterfaces items = .ok ts) (name : String) :
    ts.find? (·.name.text == name) = ts.reverse.find? (·.name.text == name) := by
  have unique : (ts.map (·.name.text)).Nodup := by
    simp only [checkedInterfaces] at h
    split at h
    · contradiction
    · rename_i absent
      cases h
      exact keys_unique absent
  clear h
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    rw [List.reverse_cons, List.find?_append]
    by_cases same : t.name.text = name
    · have miss : rest.reverse.find? (·.name.text == name) = none := by
        apply List.find?_eq_none.mpr
        intro u mem
        simp only [beq_iff_eq]
        intro eq
        exact unique.1 (List.mem_map.mpr ⟨u, List.mem_reverse.mp mem, eq.trans same.symm⟩)
      simp [same, miss]
    · simp [same, ih unique.2]

/-- Retained generic effects have separate member and parameter namespaces.
The monomorphic declarations go through declCheck instead. -/
theorem generic_effect_names_unique {items : List Surface.Item} {es : List Surface.ModelEntry}
    {t : Surface.TraitItem} (h : duplicateDeclaration items es = none)
    (mem : .trait t ∈ items) (generic : t.typeParams ≠ []) :
    (t.items.map (·.name.text)).Nodup ∧ (t.typeParams.map (·.text)).Nodup := by
  have scope := declaration_names_unique h
  constructor
  · apply scope ("operation", t.items.map (·.name.text))
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨_, mem, by simp [generic]⟩
  · apply scope ("type parameter", t.typeParams.map (·.text))
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨_, mem, by simp [generic]⟩

/-- Duplicate monomorphic names refuse in both orders, even when Rust
accepts the last declaration. The generic checks cover clashes with types,
member and parameter precedence, and the two distinct namespaces. -/
theorem interface_admission :
    ([
      ([var7RegistryBoundDuplicateTrait, var7RegistryShadowFirst, var7RegistryBoundDuplicateBad,
        var7RegistryBadLast, var7RegistryDuplicateEffect, var7RegistryIdentical,
        var7RegistryUnused], "duplicate effect interface E"),
      ([var7RegistryGenericTraitClash, var7RegistryArity, var7RegistryTypeName,
        var7RegistryTypeAfter, var7RegistryOwner, var7RegistryGenericOwner,
        var7RegistryAlias], "type A is declared twice"),
      ([var7RegistryGenericTraitDupe, var7RegistryMulti], "operation put is declared twice"),
      ([var7RegistryOperationOrder], "operation b is declared twice"),
      ([var7RegistryGenericParamDupe], "type parameter T is declared twice"),
      ([var7RegistryParamOrder], "type parameter U is declared twice")
    ] : List (List Surface.Graph × String)).all (fun (gs, w) =>
      gs.all fun g => frameGap (load g "m") = some ("handle discipline: " ++ w)) = true ∧
    [var7RegistryDistinctGeneric, var7RegistryArityOk, var7RegistryLabel, var7RegistrySplitBound,
     var7RegistrySplitReverse, var7RegistryCtor].all outsideFragment = true ∧
    [var7RegistryUnique, var7RegistryDistinct, var7RegistryMonoStruct].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- Integer names take precedence over both the owner and local aliases at
every step of the chain, including the final comparison at zero fuel. -/
theorem fixed_width_precedence (state : String) (aliases : List (String × Surface.TypeExpr))
    (fuel : Nat) (name : String) (fixed : fixedWidthName name = true) :
    returnsState.resolves state aliases fuel name = false := by
  rw [returnsState.resolves.eq_def, ite_eq_left fixed]

/-- Both entry actions use the same rule. Ordinary aliases and explicit
`Self` on an owner named like an integer still reach the evaluator. -/
theorem fixed_width_admission :
    ([
      ([var7WidthInitI8, var7WidthInitU16, var7WidthChainInitI8, var7WidthChainInitU16],
        "init must return the state"),
      ([var7WidthNextI8, var7WidthNextI16, var7WidthNextI32, var7WidthNextI64,
        var7WidthNextU8, var7WidthNextU16, var7WidthNextU32, var7WidthNextU64,
        var7WidthChainI8, var7WidthChainU16, var7WidthOwnerI8, var7WidthOwnerAliasU16],
        "next must return the state")
    ] : List (List Surface.Graph × String)).all (fun (gs, w) =>
      gs.all fun g => frameGap (load g "m") = some ("handle discipline: " ++ w)) = true ∧
    [var7WidthOkAlias, var7WidthChainOk, var7WidthOkI08, var7WidthOkI128, var7WidthOkF32,
     var7WidthOkI8, var7WidthOwnerSelfI8, var7WidthUnused].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- An argument-bearing trait implementation can only belong to a
retained generic declaration. Every other admitted trait path also names
one local effect, even on a block that supplies no selected methods. -/
theorem implementation_paths {items : List Surface.Item} {effects : List Surface.TraitItem}
    (interfaces : checkedInterfaces items = .ok effects)
    (ok : implementationIssue items effects = none)
    {i : Surface.ImplItem} (mem : .impl i ∈ items)
    {p : Surface.Path} (path : i.traitPath = some p) :
    (i.traitArgs = [] ∧ ∃ t ∈ localInterfaces items, [t.name.text] = p.segments.map (·.text)) ∨
    (∃ t : Surface.TraitItem, .trait t ∈ items ∧ t.keyword = .effect ∧
      t.typeParams ≠ [] ∧ [t.name.text] = p.segments.map (·.text)) := by
  have eq : effects = localInterfaces items := by
    simp only [checkedInterfaces] at interfaces
    split at interfaces <;> cases interfaces
    rfl
  subst effects
  unfold implementationIssue at ok
  have h := List.findSome?_eq_none_iff.mp ok _ mem
  simp only [path] at h
  split at h
  · rename_i hl
    left
    simpa using hl
  · split at h
    · rename_i hr
      right
      obtain ⟨item, hi, hm⟩ := List.mem_filterMap.mp hr
      cases item <;> try contradiction
      rename_i t
      simp [and_assoc] at hm
      refine ⟨t, hi, ?_, hm.2⟩
      have effect := hm.1
      cases hkw : t.keyword <;> rw [hkw] at effect <;> first | rfl | contradiction
    · split at h <;> contradiction

/-- A concrete block contributing methods has a built-in or local owner. -/
theorem concrete_impl_owner {items : List Surface.Item} {effects : List Surface.TraitItem}
    (ok : implementationIssue items effects = none)
    {i : Surface.ImplItem} (mem : .impl i ∈ items) (concrete : concreteImpl i = true)
    (nonempty : i.items ≠ [])
    (lifted : ∀ p, i.traitPath = some p →
      ∃ t ∈ effects, [t.name.text] = p.segments.map (·.text)) :
    i.ty.text ∈ builtinImplHeads ∨
    (∃ s : Surface.StructItem, .struct s ∈ items ∧ s.name.text = i.ty.text) ∨
    (∃ t : Surface.TypeItem, .type t ∈ items ∧ t.typeParams = [] ∧ t.name.text = i.ty.text) := by
  unfold implementationIssue at ok
  have h := List.findSome?_eq_none_iff.mp ok _ mem
  have args : i.traitArgs = [] := by
    simp [concreteImpl] at concrete
    exact concrete.1.2
  cases hp : i.traitPath <;> simp [hp, concrete, nonempty] at h
  case' some p => simp [args, lifted p hp] at h
  all_goals
    by_cases outside : i.ty.text ∈ builtinImplHeads
    · exact .inl outside
    right
    obtain ⟨item, hi, hm⟩ := h outside
    cases item <;> try contradiction
    · right
      exact ⟨_, hi, by simpa using hm⟩
    · left
      exact ⟨_, hi, by simpa using hm⟩

/-- Check all blocks before selecting methods. In the mixed cases a generic
template cannot shadow the implementation supplying the selected actions. -/
theorem implementation_admission :
    ([
      ([var7ImplUnknownTrait, var7ImplNoTraitEmpty, var7ImplPlainNoTrait, var7ImplTraitFirst],
        "unknown impl trait Missing"),
      ([var7ImplPath], "unknown impl trait Other::E"),
      ([var7ImplPathLast], "unknown impl trait E::Other"),
      ([var7ImplUnboundName], "unknown impl trait D"),
      ([var7ImplUnknownOwner, var7ImplPlainUnknown], "unknown impl owner Missing"),
      ([var7ImplGenericAlias], "unknown impl owner Alias"),
      ([var7ImplTraitArgs, var7ImplBadFirst, var7ImplBadLast, var7ImplRepeatedMethod,
        var7ImplArgsFirst], "unexpected impl trait arguments for E"),
      ([var7ImplUnboundArity], "unexpected impl trait arguments for D"),
      ([var7ImplOwnerArgs, var7ImplDualOnly, var7ImplOwnerGeneric], "no implementation of E"),
      ([var7ImplState], "no state method start"),
      ([var7ImplStateNext], "no state method go")
    ] : List (List Surface.Graph × String)).all (fun (gs, w) =>
      gs.all fun g => frameGap (load g "m") = some ("handle discipline: " ++ w)) = true ∧
    [var7ImplAliasOwner, var7ImplDualFirst, var7ImplDualLast, var7ImplOwnerBefore,
     var7ImplStateBefore, var7ImplUnusedGeneric].all outsideFragment = true ∧
    [var7ImplBase, var7ImplEmpty, var7ImplLater, var7ImplPlain, var7ImplUnboundOk].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- Every storage type, including those on unselected declarations,
passes the monomorphic storage check before a frame is returned. -/
theorem admitted_storage {g : Surface.Graph} {m : String} {fr : Frame}
    (ok : readFrame g m = .ok fr) : ∀ file ∈ g.files,
      EffectTypes.supportedStorage file.ast.items = true := by
  unfold readFrame at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i valid
  simpa using valid

/-- An explicit stored trait request always names a lifted interface and
has no arguments, at any nesting depth visited by the storage check. -/
theorem stored_trait_request {lifted retained : List String} {fuel : Nat}
    {p : Surface.Path} {args : List Surface.TypeExpr} {s : Surface.Span}
    (ok : EffectTypes.storageOk lifted retained fuel (.mk (.anyTrait p args) s) = true) :
    args = [] ∧ ∃ x, p.segments = [x] ∧ x.text ∈ lifted := by
  cases fuel with
  | zero => contradiction
  | succ n =>
    rcases p with ⟨segments, span⟩
    match segments, args with
    | [x], [] => simpa [EffectTypes.storageOk] using ok
    | [], _ | _ :: _ :: _, _ | [_], _ :: _ => contradiction

/-- Rust accepts a unique implementation in either order and skips
unused generic structs. All three are explicit conservative refusals. -/
theorem stored_request_admission :
    [var7StoredMissing, var7StoredKeyed, var7StoredAlias, var7StoredUnusedAlias,
     var7StoredVariant, var7StoredNested, var7StoredQualified, var7StoredUnknown,
     var7StoredUnknownMono, var7StoredBare, var7StoredNoArgs, var7StoredTwoArgs,
     var7StoredDual, var7StoredOther, var7StoredAmbiguous, var7StoredPlain,
     var7StoredOne, var7StoredAfter, var7StoredGeneric].all
      (fun g => frameGap (load g "m") = some "handle discipline: unsupported stored interface") = true ∧
    [var7StoredOrdinary, var7StoredUnused, var7StoredDualOk, var7StoredUnselected].all outsideFragment = true := by
  decide +kernel

/-- Reserved declarations, built-in receivers and fixed-width names
have different lookup rules. A stored handler's substituted field type
must still denote that handler. -/
theorem builtin_owner_admission :
    ([
      ([var7HeadStructBool], "reserved type Bool"),
      ([var7HeadStructInt, var7ReservedUnused], "reserved type Int"),
      ([var7HeadStructNat], "reserved type Nat"),
      ([var7HeadStructOption, var7HeadVariant, var7ReservedStateOption], "reserved type Option"),
      ([var7HeadStructSet], "reserved type Set"),
      ([var7HeadStructSeq, var7ReservedAlias], "reserved type Seq"),
      ([var7HeadStructMap], "reserved type Map"),
      ([var7HeadStructTemporal], "reserved type Temporal"),
      ([var7HeadStructFairness], "reserved type Fairness"),
      ([var7HeadImplTemporal], "unknown impl owner Temporal"),
      ([var7HeadImplFairness], "unknown impl owner Fairness"),
      ([var7HeadImplResult], "unknown impl owner Result"),
      ([var7HeadImplI8], "unknown impl owner i8"),
      ([var7HeadPlainOwner], "unknown impl trait Foo"),
      ([var7ReservedSelfI8, var7ReservedSelfU32, var7FixedhandlerI8, var7FixedhandlerU64],
        "fixed-width name for a stored handler")
    ] : List (List Surface.Graph × String)).all (fun (gs, w) =>
      gs.all fun g => frameGap (load g "m") = some ("handle discipline: " ++ w)) = true ∧
    [var7HeadImplBool, var7HeadImplInt, var7HeadImplNat, var7HeadImplOption, var7HeadImplSet,
     var7HeadImplSeq, var7HeadImplMap, var7HeadGeneric, var7HeadGenericAlias, var7HeadInherent,
     var7HeadStructResult].all outsideFragment = true ∧
    [var7HeadEffect, var7HeadLifted, var7ReservedStateOther, var7ReservedStateI8,
     var7ReservedCtor, var7FixedhandlerEmptyI8, var7FixedhandlerEmptyU64, var7FixedhandlerI128].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- Calls must supply one well-typed positional argument per parameter. -/
theorem action_arguments {c : ActionTypes.Context} {ev : Surface.Expr → Option ActionTypes.Ty}
    {pos : ActionTypes.Position} {kind : Surface.FnKind}
    {self : Option ActionTypes.Ty} {result : ActionTypes.Ty} {params : List Surface.Param} {args : List Surface.Arg}
    {ret : Surface.TypeExpr} (h : ActionTypes.call c ev pos kind self params ret args = some result) :
    params.length = args.length ∧
    (∀ p ∈ params.zip args, ActionTypes.argument c ev self p = true) ∧
    c.types.ty self ret = some result := by
  unfold ActionTypes.call at h
  split at h <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨ok.1.2, ok.2, h⟩

/-- No unknown result or exhausted derivation counts as an accepted body. -/
theorem action_results {c : ActionTypes.Context} {f : Surface.FnItem}
    (h : ActionTypes.accepts c f = true) :
    ∃ env t, ActionTypes.parameters c f = some env ∧ c.ty f.ret = some t ∧
      ActionTypes.resultFits c (ActionTypes.bodyPosition f) env t f.body = true := by
  unfold ActionTypes.accepts at h
  split at h <;> try contradiction
  rename_i env t params ret
  exact ⟨env, t, params, ret, h⟩

theorem admitted_actions {g : Surface.Graph} {m : String} {fr : Frame}
    (ok : readFrame g m = .ok fr) :
    ∀ file ∈ g.files, actionIssue file.ast.items fr = none := by
  unfold readFrame at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i clean
  split at ok <;> try contradiction
  cases ok
  exact List.findSome?_eq_none_iff.mp clean

/-- Source membership suffices. No assumption about reachability, resolution
or the set of specializations requested by a checker. -/
theorem admitted_fragment {g : Surface.Graph} {m : String} {fr : Frame}
    (ok : readFrame g m = .ok fr) (file) (unit : file ∈ g.files) :
    ∀ item ∈ file.ast.items, monomorphicItem file.ast.items item = true := by
  unfold readFrame at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i checked
  exact List.all_eq_true.mp (List.all_eq_true.mp checked file unit)

/-- The ordinary control group uses the Boolean record syntax exercised
by B0. This is a syntactic restriction for the comparison, with no
ordinary-language type inference. A deeper expression is out of scope. -/
private def booleanTerm : Nat → Surface.Expr → Bool
  | 0, _ => false
  | n + 1, .mk k _ => match k with
    | .bool _ | .field (.mk .selfValue _) _ => true
    | .unary .not x => booleanTerm n x
    | .binary .and x y => booleanTerm n x && booleanTerm n y
    | _ => false

private def booleanType : Surface.TypeExpr → Bool
  | .mk (.path ⟨[x], _⟩ []) _ => x.text == "Bool"
  | _ => false

private def booleanMethod (f : Surface.FnItem) : Bool :=
  f.params.isEmpty && match f.kind, f.body with
    | .fn, .mk [] e _ => booleanType f.ret && booleanTerm 256 e
    | .action, .mk [] (.mk (.struct _ [] fields none) _) _ =>
      fields.all fun (_, value) => value.any (booleanTerm 256)
    | _, _ => false

def booleanRecord (items : List Surface.Item) : Bool :=
  items.length == 3 && items.all fun
    | .struct s => s.derived.isEmpty && s.fields.all (booleanType ·.ty)
    | .impl i => i.traitPath.isNone && i.items.all booleanMethod
    | .model m => m.entries.all fun
      | .set k _ _ => k.text ∈ ["init", "next", "invariants", "deadlock"]
      | _ => false
    | _ => false

/-- The restricted admission comparison covers monomorphic effect units
and a small ordinary Boolean control group. An ordinary frame by itself
only supplies input to the evaluator. It does not establish admission. -/
def inAdmissionFragment (g : Surface.Graph) (m : String) : Bool :=
  match readFrame g m with
  | .ok _ => g.files.all fun f => hasEffects f.ast.items || booleanRecord f.ast.items
  | _ => false

/-- Every in-scope comparison has passed the actual frame checks.
The ordinary branch cannot opt into the effect argument by assumption. -/
theorem fragment_scope {g : Surface.Graph} {m : String}
    (yes : inAdmissionFragment g m = true) :
    ∃ fr, readFrame g m = .ok fr ∧ ∀ file ∈ g.files,
      (hasEffects file.ast.items || booleanRecord file.ast.items) = true ∧
      ∀ item ∈ file.ast.items, monomorphicItem file.ast.items item = true := by
  unfold inAdmissionFragment at yes
  split at yes <;> try contradiction
  rename_i fr ok
  exact ⟨fr, ok, fun file unit =>
    ⟨List.all_eq_true.mp yes file unit, admitted_fragment ok file unit⟩⟩

/-- No declaration in an accepted unit can supply a local storage or
effect template, an argument-bearing impl, or a deferred inherent block. -/
theorem monomorphic_declarations {g : Surface.Graph} {m : String} {fr : Frame}
    (ok : readFrame g m = .ok fr) (file) (unit : file ∈ g.files) :
    let items := file.ast.items
    (∀ s, Surface.Item.struct s ∈ items → s.typeParams = []) ∧
    (∀ t, Surface.Item.type t ∈ items → t.typeParams = []) ∧
    (∀ t, Surface.Item.trait t ∈ items → t.typeParams = [] ∧ t.laws = []) ∧
    (∀ i, Surface.Item.impl i ∈ items →
      i.typeParams = [] ∧ i.bounds = [] ∧ i.tyArgs = [] ∧ i.traitArgs = [] ∧
      concreteMethod items i = true) := by
  have check := admitted_fragment ok file unit
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    have h := check _ hs
    simp [monomorphicItem] at h
    exact h.1
  · intro t ht
    simpa [monomorphicItem] using check _ ht
  · intro t ht
    have h := check _ ht
    simp [monomorphicItem] at h
    exact ⟨h.1.2, h.2⟩
  · intro i hi
    have h := check _ hi
    simp [monomorphicItem] at h
    have concrete := h.1.1
    simp only [concreteMethod, Bool.and_eq_true] at concrete
    have args := concrete.1.1
    simp [concreteImpl] at args
    exact ⟨args.1.1, h.1.2, args.2, args.1.2, h.1.1⟩

/-- Direct source membership, independent of the inventory traversal. -/
inductive Declared (items : List Surface.Item) : CallableBody → Prop where
  | free {f} (atSite : Surface.Item.fn f ∈ items) : Declared items ⟨.free, f⟩
  | method {i f} (atSite : Surface.Item.impl i ∈ items) (member : f ∈ i.items) :
      Declared items ⟨.method i, f⟩
  | derived {s f} (atSite : Surface.Item.struct s ∈ items) (member : f ∈ s.derived) :
      Declared items ⟨.derived s, f⟩

/-- Nothing in the source callable inventory can be skipped as a
template, including unused methods and siblings of a called method. -/
theorem every_body_concrete {g : Surface.Graph} {m : String} {fr : Frame}
    {file : Surface.SourceFile} {b : CallableBody}
    (ok : readFrame g m = .ok fr) (unit : file ∈ g.files)
    (src : Declared file.ast.items b) :
    b.fn.typeParams = [] ∧ b.site.concrete file.ast.items = true := by
  have check := admitted_fragment ok file unit
  cases src with
  | free hf =>
    exact ⟨by simpa [monomorphicItem] using check _ hf, rfl⟩
  | derived hs hf =>
    have h := check _ hs
    simp [monomorphicItem] at h
    exact ⟨h.2 _ hf, rfl⟩
  | method hi hf =>
    have h := check _ hi
    simp [monomorphicItem] at h
    exact ⟨h.2 _ hf, h.1.1⟩

/-- Both directions, including unselected impls and templates. -/
theorem inventory_exact {items : List Surface.Item} {b : CallableBody} :
    b ∈ bodyInventory items ↔ Declared items b := by
  constructor
  · intro h
    obtain ⟨item, hi, hb⟩ := List.mem_flatMap.mp h
    cases item <;> simp only [itemBodies, List.mem_map, List.mem_singleton, List.not_mem_nil] at hb
      <;> try contradiction
    · obtain ⟨f, hf, rfl⟩ := hb
      exact .derived hi hf
    · obtain ⟨f, hf, rfl⟩ := hb
      exact .method hi hf
    · subst b
      exact .free hi
  · intro h
    cases h with
    | free hi => exact List.mem_flatMap.mpr ⟨_, hi, by simp [itemBodies]⟩
    | method hi hf => exact List.mem_flatMap.mpr ⟨_, hi, List.mem_map.mpr ⟨_, hf, rfl⟩⟩
    | derived hi hf => exact List.mem_flatMap.mpr ⟨_, hi, List.mem_map.mpr ⟨_, hf, rfl⟩⟩

/-- The context contains exactly the callable's source owner and receiver.
A static method has an owner without a receiver. -/
theorem callable_context (a : BodyChecks) (b : CallableBody) :
    (a.forBody b).owner.ty = b.site.owner.map ActionTypes.Ty.named ∧
    (a.forBody b).receiver = b.fn.selfParam.isSome := by
  refine ⟨?_, rfl⟩
  cases h : b.site.owner with
  | none => simp [BodyChecks.forBody, BodyChecks.context, h, ActionTypes.Owner.ty]
  | some name =>
    cases hs : a.structs.find? (·.name.text == name) with
    | none => simp [BodyChecks.forBody, BodyChecks.context, h, hs, ActionTypes.Owner.ty]
    | some s =>
      have matched := List.find?_some hs
      have eq : s.name.text = name := beq_iff_eq.mp matched
      simp [BodyChecks.forBody, BodyChecks.context, h, hs, ActionTypes.Owner.ty, eq]

/-- The same two passes guard every file. Only the effect pass can opt
out on a plain unit. No premise about the presence of effects is needed. -/
theorem admitted_passes {g : Surface.Graph} {m : String} {fr : Frame}
    (ok : readFrame g m = .ok fr) (file) (unit : file ∈ g.files) :
    let a := admission file.ast.items fr
    a.effectIssue file.ast.items fr = none ∧ a.binderIssue fr = none := by
  have h := admitted_actions ok file unit
  dsimp only [actionIssue] at h
  dsimp only
  cases he : (admission file.ast.items fr).effectIssue file.ast.items fr with
  | none => rw [he] at h; exact ⟨rfl, h⟩
  | some v => rw [he] at h; contradiction

/-- A unit without an effect has no return-type, declaration or predicate
checks from the effect pass. -/
theorem plain_binder_only (items : List Surface.Item) (fr : Frame)
    (plain : hasEffects items = false) :
    actionIssue items fr = (admission items fr).binderIssue fr := by
  simp [actionIssue, BodyChecks.effectIssue, plain]

/-- Every source occurrence, including unused functions, private
methods and derived fields, satisfies the same structural binder check.
Both the scope and the occurrence come from the source declarations. -/
theorem source_binder_admission {g : Surface.Graph} {m : String} {fr : Frame}
    {file : Surface.SourceFile} {b : CallableBody}
    (ok : readFrame g m = .ok fr) (unit : file ∈ g.files)
    (src : Declared file.ast.items b) :
    BinderAdmission.accepts ((admission file.ast.items fr).forBody b) b.fn = true := by
  let a := admission file.ast.items fr
  have checked : a.binderIssue fr = none := (admitted_passes ok file unit).2
  have concrete := (every_body_concrete ok unit src).2
  have mem : b ∈ a.bodies := List.mem_filter.mpr ⟨inventory_exact.mpr src, concrete⟩
  unfold BodyChecks.binderIssue at checked
  dsimp only at checked
  generalize h : a.bodies.findSome? _ = res at checked
  cases res with
  | some => contradiction
  | none =>
    have pass := List.findSome?_eq_none_iff.mp h b mem
    split at pass <;> first | assumption | contradiction

/-- Successful discovery preserves the declaring scope. Every selected
template must pass containment before the shared traversal checks the
bounds of its fields, aliases and variant payloads. -/
theorem source_declaration_bounds {g : Surface.Graph} {m : String} {fr : Frame}
    (ok : readFrame g m = .ok fr) (file) (unit : file ∈ g.files) :
    let a := admission file.ast.items fr
    ∃ d, declarationTypes file.ast.items fr (concreteBodies file.ast.items) = some d ∧
      (∀ i ∈ d.templates, templateBoundIssue i = none) ∧
      BinderAdmission.bounds (BinderAdmission.check (a.context none false) 256) d.types = true := by
  let a := admission file.ast.items fr
  have checked : a.binderIssue fr = none := (admitted_passes ok file unit).2
  change ∃ d, a.declarations = some d ∧
    (∀ i ∈ d.templates, templateBoundIssue i = none) ∧
    BinderAdmission.bounds (BinderAdmission.check (a.context none false) 256) d.types = true
  unfold BodyChecks.binderIssue at checked
  dsimp only at checked
  generalize h : a.bodies.findSome? _ = res at checked
  cases res with
  | some => contradiction
  | none =>
    cases hd : a.declarations with
    | none => simp [hd] at checked
    | some d =>
      cases ht : d.templates.findSome? templateBoundIssue with
      | some why => simp [hd, ht] at checked
      | none =>
        refine ⟨d, rfl, List.findSome?_eq_none_iff.mp ht, ?_⟩
        cases hb : BinderAdmission.bounds (BinderAdmission.check (a.context none false) 256)
            d.types with
        | true => rfl
        | false => simp [hd, ht, hb] at checked

/-- No reachability, selected-owner or checker-success premise. Every source
body of an effect unit passes the common check.
This covers free functions and actions, methods, and derived fields. -/
theorem source_body_admission {g : Surface.Graph} {m : String} {fr : Frame}
    {file : Surface.SourceFile} {t : Surface.TraitItem} {b : CallableBody}
    (ok : readFrame g m = .ok fr) (unit : file ∈ g.files)
    (decl : Surface.Item.trait t ∈ file.ast.items) (effect : t.keyword = .effect)
    (src : Declared file.ast.items b) :
    ActionTypes.accepts ((admission file.ast.items fr).forBody b) b.fn = true := by
  have active : hasEffects file.ast.items = true :=
    List.any_eq_true.mpr ⟨_, decl, by simp [effect]; rfl⟩
  have h := (admitted_passes ok file unit).1
  simp only [BodyChecks.effectIssue, active, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  split at h <;> try contradiction
  rename_i clean
  have mem : b ∈ (admission file.ast.items fr).bodies :=
    List.mem_filter.mpr ⟨inventory_exact.mpr src, (every_body_concrete ok unit src).2⟩
  have checked := List.findSome?_eq_none_iff.mp clean b mem
  unfold BodyChecks.bodyIssue at checked
  split at checked <;> first | assumption | contradiction

/-- Every source method in an admitted effect unit passes, independently
of which calls reach its block. -/
theorem source_method_admission {g : Surface.Graph} {m : String} {fr : Frame}
    {file : Surface.SourceFile} {t : Surface.TraitItem} {i : Surface.ImplItem} {f : Surface.FnItem}
    (ok : readFrame g m = .ok fr) (unit : file ∈ g.files)
    (decl : Surface.Item.trait t ∈ file.ast.items) (effect : t.keyword = .effect)
    (block : Surface.Item.impl i ∈ file.ast.items) (member : f ∈ i.items) :
    ActionTypes.accepts ((admission file.ast.items fr).forBody ⟨.method i, f⟩) f = true :=
  source_body_admission ok unit decl effect (.method block member)

/-- The original unused wildcard and infinite domain both refuse in
a plain unit, with accepted finite and lexical neighbors. Comprehensions
and sums remain available without importing the effect grammar. -/
theorem shared_binder_controls :
    frameGap (load var7SharedPlainStateBad "m") = some "invalid binder in S::unused" ∧
    [var7SharedPlainFreeWild, var7SharedPlainFreeParts, var7SharedPlainAbstract,
     var7SharedPlainFreeInt, var7SharedPlainBadnested].all (fun g =>
      frameGap (load g "m") == some "invalid binder in unused") = true ∧
    [var7SharedPlainProof, var7SharedPlainInstance, var7SharedPlainStateOk,
     var7SharedPlainFreeBool, var7SharedPlainFreeShadow,
     var7SharedPlainSum, var7SharedPlainSeq, var7SharedPlainTupletype,
     var7SharedEffectStateOk, var7SharedEffectFreeBool].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- Compare full loads on every Rust-accepted case in the type and map
key sweep. A failure while loading does not count as a positive result. -/
theorem type_and_key_controls :
    [var7SharedSweepLocalBad, var7SharedSweepNestedBad, var7SharedSweepMapBad,
     var7SharedSweepMultiBad, var7SharedSweepPartsBad, var7SharedSweepResultBad,
     var7SharedSweepSuccessBad, var7SharedSweepGenericResultBad].all (fun g =>
       frameGap (load g "m") == some "invalid binder in unused") = true ∧
    [var7SharedSweepAliasBad, var7SharedSweepFieldBad, var7SharedSweepPayloadBad,
     var7SharedSweepNamedBad, var7SharedSweepConstBad, var7SharedSweepStateBad,
     var7SharedSweepBoxBad, var7SharedSweepSumBad].all (fun g =>
       frameGap (load g "m") == some "invalid binder in a declared type") = true ∧
    [var7SharedSweepBoxOk, var7SharedSweepDeferredImpl, var7SharedSweepDeferredRecord,
     var7SharedSweepDeferredVariant, var7SharedSweepGenericOk, var7SharedSweepGenericResultOk,
     var7SharedSweepPathOk, var7SharedSweepSumOk].all outsideFragment = true ∧
    [var7SharedSweepAliasOk, var7SharedSweepAliasedOk, var7SharedSweepAnyOk,
     var7SharedSweepAtomsOk, var7SharedSweepBindingOk, var7SharedSweepBoolOk,
     var7SharedSweepBranchOk, var7SharedSweepChoiceOk, var7SharedSweepClosureOk,
     var7SharedSweepConflictOk, var7SharedSweepConstOk, var7SharedSweepDeferredOperation,
     var7SharedSweepDerivedOk, var7SharedSweepDomainOk, var7SharedSweepFieldOk,
     var7SharedSweepFieldmixOk, var7SharedSweepFnargOk, var7SharedSweepFnretOk,
     var7SharedSweepInnerOk, var7SharedSweepKeyOk, var7SharedSweepLambdaOk,
     var7SharedSweepLocalOk, var7SharedSweepLowerOk, var7SharedSweepMapOk, var7SharedSweepMapofOk,
     var7SharedSweepMixOk, var7SharedSweepMixedOk, var7SharedSweepMultiOk, var7SharedSweepNamedOk,
     var7SharedSweepNestedOk, var7SharedSweepOpOk, var7SharedSweepOptionOk, var7SharedSweepPairOk,
     var7SharedSweepParamOk, var7SharedSweepPartsOk, var7SharedSweepPayloadOk,
     var7SharedSweepQuantOk, var7SharedSweepRandomOk, var7SharedSweepRangeOk,
     var7SharedSweepRecordOk, var7SharedSweepResultOk, var7SharedSweepRetOk,
     var7SharedSweepSeqofOk, var7SharedSweepSetOk, var7SharedSweepSetofOk,
     var7SharedSweepShadowOk, var7SharedSweepStateOk, var7SharedSweepSuccessOk,
     var7SharedSweepTupleOk, var7SharedSweepValueOk, var7SharedSweepVariantOk].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- Earlier domain, binder and depth diagnostics survive. Even valid
user-defined generic declarations now fall outside the final fragment. -/
theorem template_domain_controls :
    [var7SharedTemplateOptionBad, var7SharedTemplateSetBad, var7SharedTemplateMapBad,
     var7SharedTemplateResultBad, var7SharedTemplateSeqBad, var7SharedTemplateAliasBad,
     var7SharedTemplateVariantBad, var7SharedTemplateIndirectBad,
     var7SharedTemplateDependentBad, var7SharedTemplateArityBad,
     var7SharedTemplateBareBad].all (fun g =>
       frameGap (load g "m") == some "invalid binder in unused") = true ∧
    frameGap (load var7SharedTemplateDepth4Bad "m") = some "invalid binder in a declared type" ∧
    [var7SharedTemplateDepth64Bad, var7SharedTemplateDepth64Ok].all (fun g =>
       frameGap (load g "m") == some "template reference depth exhausted") = true ∧
    [var7SharedTemplateOptionOk, var7SharedTemplateSetOk, var7SharedTemplateMapOk,
     var7SharedTemplateResultOk, var7SharedTemplateSeqOk, var7SharedTemplateAliasOk,
     var7SharedTemplateVariantOk, var7SharedTemplateIndirectOk, var7SharedTemplateDependentOk,
     var7SharedTemplateArityOk, var7SharedTemplateBareOk, var7SharedTemplateDepth4Ok].all outsideFragment = true := by
  decide +kernel

/-- Keep the parameter and depth diagnostics distinct. The final
fragment also excludes independent and unused generic declarations. -/
theorem template_containment_controls :
    [var7SharedContainmentRecordBad, var7SharedContainmentAliasBad,
     var7SharedContainmentNamedBad, var7SharedContainmentPositionalBad,
     var7SharedContainmentNestedBad, var7SharedContainmentTransitiveBad,
     var7SharedContainmentFirstBad, var7SharedContainmentLastBad,
     var7SharedContainmentDomainBad, var7SharedContainmentLowerBad,
     var7SharedContainmentValidSingle, var7SharedContainmentValidMultiple,
     var7SharedContainmentValidIndirect].all (fun g =>
       frameGap (load g "m") == some "parameter in a template bound") = true ∧
    [var7SharedContainmentExhaustedBad, var7SharedContainmentExhaustedIndependent].all
      (fun g => frameGap (load g "m") == some "template reference depth exhausted") = true ∧
    [var7SharedContainmentRecordIndependent, var7SharedContainmentAliasIndependent,
     var7SharedContainmentNamedIndependent, var7SharedContainmentPositionalIndependent,
     var7SharedContainmentNestedIndependent, var7SharedContainmentTransitiveIndependent,
     var7SharedContainmentFirstIndependent, var7SharedContainmentLastIndependent,
     var7SharedContainmentDomainIndependent, var7SharedContainmentLowerIndependent,
     var7SharedContainmentUnused, var7SharedContainmentUnrelated].all outsideFragment = true := by
  decide +kernel

/-- A call can activate a sibling signature, a separate block, or a
queued method body. A call through an alias or built-in can do the same
without generic syntax. No activation test is needed for the refusal. -/
theorem fragment_controls :
    [var7SharedFragmentSibling, var7SharedFragmentSeparate, var7SharedFragmentSpecialized,
     var7SharedFragmentPending, var7SharedFragmentSingle, var7SharedFragmentAlias,
     var7SharedFragmentBuiltin].all outsideFragment = true ∧
    [var7SiteAliasTemplate, var7SiteBuiltin, var7SiteBuiltinTemplate, var7SiteGenericImpl,
     var7SharedFragmentAliasUnused, var7SharedFragmentBuiltinUnused, var7SharedFragmentDormant,
     var7SharedFragmentFinite].all outsideFragment = true ∧
    frameGap (load var7SharedFragmentConcreteBad "m") =
      some "invalid binder in Via::spare" ∧
    (match load var7SharedFragmentConcrete "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- The two original bypasses now fail at their own declarations.
The entire generated matrix also enters `admission_agrees`. -/
theorem callable_site_controls :
    [var7SiteFreeInt, var7SiteFreePart, var7SiteFreeWild].all (fun g =>
      frameGap (load g "m") == some "handle discipline: unsupported action types in blind") = true ∧
    [var7SiteHandlerSelf, var7SiteHandlerNested].all (fun g =>
      frameGap (load g "m") == some "handle discipline: unsupported action types in H::helper") = true ∧
    [var7SiteFreeBool, var7SiteFreeWhole, var7SiteHandlerSelfOk, var7SiteHandlerNestedOk].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- The refusal identifies the method containing the ill-typed expression.
Both model choices must check both concrete implementations. -/
theorem action_type_admission :
    ([
      ([var7TypesAlias, var7TypesAliasBool, var7TypesArg, var7TypesArithmetic,
        var7TypesChained, var7TypesComputed, var7TypesCondition,
        var7TypesForward, var7TypesInverted, var7TypesLocal, var7TypesNested,
        var7TypesSecond, var7TypesStep], "S::go"),
      ([var7TypesAliasfield, var7TypesBlock, var7TypesBody, var7TypesBranch,
        var7TypesField, var7TypesPair, var7TypesPairOwner, var7TypesSelfField,
        var7TypesShorthand, var7TypesSpread, var7TypesUnused, var7TypesVec,
        var7TypesWrongexpr], "H::tick"),
      ([var7TypesCtor, var7TypesCtorBody], "H::new"),
      ([var7TypesExtra], "R::tick"),
      ([var7TypesFresh], "S::start"),
      ([var7TypesPrivate], "H::helper"),
      ([var7CallsDerivedBad], "S::total"),
      ([var7CallsHelperBad], "S::count")
    ] : List (List Surface.Graph × String)).all (fun (gs, w) =>
      gs.all fun g => frameGap (load g "m") =
        some ("handle discipline: unsupported action types in " ++ w)) = true ∧
    [var7TypesAliasBoolOk, var7TypesAliasOk, var7TypesBool, var7TypesExtraOk,
     var7TypesForwardOk, var7TypesHelperOk, var7TypesLocalOk,
     var7TypesNestedOk, var7TypesOk, var7TypesOrdinary, var7TypesPairOk,
     var7TypesSecondOk, var7TypesStepOk, var7TypesVecOk, var7CallsBare,
     var7CallsBareTick, var7CallsDerivedOk, var7CallsHelperOk].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true ∧
    ["mem", "tail"].all (fun m =>
      frameGap (load var7TypesKeyed m) ==
        some "handle discipline: unsupported action types in State::bump" &&
      frameGap (load var7TypesKeyedUnselected m) ==
        some "handle discipline: unsupported action types in Tail::append" &&
      match load var7TypesKeyedLocal m with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- Ordinary expression calls cannot resolve to actions, regardless of the
receiver or the result type of the declaration. -/
theorem value_call_is_function {c : ActionTypes.Context} {ev : Surface.Expr → Option ActionTypes.Ty}
    {kind : Surface.FnKind} {self : Option ActionTypes.Ty} {result : ActionTypes.Ty} {params : List Surface.Param}
    {args : List Surface.Arg} {ret : Surface.TypeExpr}
    (ok : ActionTypes.call c ev .value kind self params ret args = some result) :
    kind = .fn := by
  cases kind with
  | fn => rfl
  | action => simp [ActionTypes.call, show (ActionTypes.Position.value != .value) = false from rfl,
                    show (Surface.FnKind.action == .fn) = false from rfl] at ok

/-- As in `bindPair`, a repeated name refers to the second component. -/
theorem pair_shadows_left (env : ActionTypes.Env) (x : String) (a b : ActionTypes.Ty)
    (s l r : Surface.Span) :
    let name := fun p => Surface.Pattern.mk (.path ⟨[⟨x, p⟩], p⟩) p
    (ActionTypes.bind env (.mk (.tuple [name l, name r]) s) (.pair a b) >>=
      fun bound => bound.lookup x) = some (some b) := by
  simp [ActionTypes.bind, ActionTypes.bindPattern, List.lookup]

/-- The last tuple binding wins in either order. Action calls belong in
steps and direct bindings, while ordinary functions may also appear in values. -/
theorem call_position_admission :
    ([
      ([var7PositionSecondBool, var7PositionActionField, var7PositionActionArg,
        var7PositionActionGuard, var7PositionActionInner, var7PositionActionReceiver,
        var7PositionActionValue, var7StepsTyped, var7StepsAny, var7StepsChoice], "tick"),
      ([var7PositionActionNested], "read"),
      ([var7StepsTailPure], "project")
    ] : List (List Surface.Graph × String)).all (fun (gs, name) =>
      gs.all fun g => frameGap (load g "m") =
        some ("handle discipline: unsupported action types in H::" ++ name)) = true ∧
    [var7PositionSecondInt, var7PositionPureField, var7TypesHelperOk,
     var7PositionActionBranch, var7StepsLet, var7StepsAnyOk, var7StepsChoiceOk].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- A successful choice initializer requires a single name in an action block. -/
theorem choice_binds_name {c : ActionTypes.Context} {pos : ActionTypes.Position}
    {env : ActionTypes.Env} {p : Surface.Pattern} {xs : Surface.Expr} {n : Nat}
    {t : ActionTypes.Ty} {s i j k : Surface.Span}
    (ok : ActionTypes.infer c n (ActionTypes.initializerPosition pos p) env
      (.mk (.call (.mk (.path ⟨[⟨"one_of", i⟩], j⟩) k) [.mk none xs]) s) = some t) :
    pos = .step ∧ ∃ x a b, p = .mk (.path ⟨[x], a⟩) b := by
  cases n with
  | zero => contradiction
  | succ n =>
    unfold ActionTypes.initializerPosition at ok
    split at ok
    · exact ⟨rfl, _, _, _, rfl⟩
    · contradiction
    · contradiction

theorem require_in_step {c : ActionTypes.Context} {pos : ActionTypes.Position}
    {go : ActionTypes.Position → ActionTypes.Infer} {env result : ActionTypes.Env}
    {e : Surface.Expr} {s : Surface.Span}
    (ok : ActionTypes.statement c pos go env (.require e s) = some result) :
    pos = .step := by
  cases pos <;> first | rfl | contradiction

theorem quantifier_not_step (c : ActionTypes.Context) (env : ActionTypes.Env)
    (n : Nat) (q : Surface.Quant) (bs : List Surface.Binder) (b : Surface.Block)
    (s : Surface.Span) :
    ActionTypes.infer c n .step env (.mk (.quant q bs b) s) = none := by
  cases n <;> rfl

/-- Check both directions of the boundary, including expression blocks
inside an action and actual steps inside a branch or an `any` arm. -/
theorem guard_position_admission :
    ([
      ([var7GuardposWild, var7GuardposWildTyped, var7GuardposTuple,
        var7GuardposGuardBinding, var7GuardposGuardIf, var7GuardposGuardValue], "tick"),
      ([var7GuardposFnRequire, var7GuardposQuantGuard, var7GuardposAllArm,
        var7GuardposAllBranch, var7GuardposAllStep, var7GuardposExistsArm,
        var7GuardposExistsBranch, var7GuardposExistsStep], "helper")
    ] : List (List Surface.Graph × String)).all (fun (gs, name) =>
      gs.all fun g => frameGap (load g "m") =
        some ("handle discipline: unsupported action types in H::" ++ name)) = true ∧
    [var7GuardposName, var7GuardposTupleNamed, var7GuardposTuplePlain,
     var7GuardposWildAction, var7GuardposWildPlain, var7GuardposActionRequire,
     var7GuardposFnOk, var7GuardposGuardBody, var7GuardposGuardStep,
     var7GuardposQuantGuardStep, var7GuardposAllFn, var7GuardposAllLet,
     var7GuardposAllValue, var7GuardposExistsFn, var7GuardposExistsLet,
     var7GuardposExistsValue].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- A binder needs a name or a tuple pattern. A plain let remains
free to discard its value. -/
theorem wildcard_not_binder (c : ActionTypes.Context) (go : ActionTypes.Infer)
    (scope : ActionTypes.BinderScope) (d : Surface.Domain) (s t : Surface.Span) :
    ActionTypes.binder c go scope (.mk (.mk .wild s) d t) = none := by
  unfold ActionTypes.binder
  cases d <;> simp [ActionTypes.binderEntries, Option.bind_eq_bind]
  intro a _
  cases a <;> rfl

theorem admitted_type_domain {c : ActionTypes.Context} {go : ActionTypes.Infer}
    {before after : ActionTypes.BinderScope} {p : Surface.Pattern}
    {a : Surface.TypeExpr} {s : Surface.Span}
    (ok : ActionTypes.binder c go before (.mk p (.type a) s) = some after) :
    ∃ t, c.types.resolve c.owner.ty 64 a = some t ∧ t.finite = true := by
  cases h : c.types.resolve c.owner.ty 64 a with
  | none => simp [ActionTypes.binder, ActionTypes.Context.domain, h] at ok
  | some r =>
    refine ⟨r, rfl, ?_⟩
    cases fin : r.finite with
    | true => rfl
    | false => simp [ActionTypes.binder, ActionTypes.Context.domain, h, fin, guard] at ok; contradiction

/-- No declaration or alias can give a free callable an owner, including
when the alias has the reserved spelling. -/
theorem self_domain_owner (ts : ActionTypes.Types) (owner : Option ActionTypes.Ty)
    (a b d : Surface.Span) (fuel : Nat) :
    ts.resolve owner (fuel + 1) (.mk (.path ⟨[⟨"Self", a⟩], b⟩ []) d) =
      owner.map ts.ofOwner := by
  cases owner <;> simp [ActionTypes.Types.resolve]

/-- Every part of a destructured binder is unavailable to later domains.
A repeated name also hides outer locals and model constants. -/
theorem domain_part_hidden (c : ActionTypes.Context) (x : String) (env entries : ActionTypes.Env)
    (part : x ∈ entries.map Prod.fst) :
    ActionTypes.lookup c (entries.map (fun (y, _) => (y, none)) ++ env) x = none := by
  induction entries with
  | nil => contradiction
  | cons entry rest ih =>
    rcases entry with ⟨y, ty⟩
    by_cases h : x = y
    · subst y
      simp [ActionTypes.lookup]
    · have tail : x ∈ rest.map Prod.fst := by simpa [h] using part
      simpa [ActionTypes.lookup, List.lookup, show (x == y) = false by simpa using h] using ih tail

/-- Bindings in quantifiers, action choices and map comprehensions.
The refusal belongs to the helper even when no transition calls it. -/
theorem binder_admission :
    [var7QuantAlias, var7QuantAnyInt, var7QuantAnyParts, var7QuantAnyWild, var7QuantAtom,
     var7QuantCycle, var7QuantDirect, var7QuantFixed, var7QuantInnerBad, var7QuantInt,
     var7QuantMap, var7QuantMapBad, var7QuantNat, var7QuantNested,
     var7QuantNestedDomain, var7QuantOuter, var7QuantPair, var7QuantRight,
     var7QuantSelf, var7QuantSeq, var7QuantSet, var7QuantStruct, var7QuantThrough,
     var7QuantUnknown, var7QuantVariant, var7QuantWild, var7QuantWildSet,
     var7DomainsDomainConst, var7DomainsMapWild, var7DomainsMapWrong,
     var7DomainsNestedDep, var7DomainsRangeBad, var7DomainsRangeBool,
     var7DomainsRangeLocal, var7DomainsRecursive, var7DomainsTypedDep,
     var7DomainsVariantField].all
      (fun g => frameGap (load g "m") =
        some "handle discipline: unsupported action types in H::helper") = true ∧
    [var7QuantAliasOk, var7QuantAnyNamed, var7QuantAnyOk, var7QuantBool,
     var7QuantIndependent, var7QuantInner, var7QuantMapFinite, var7QuantMapOk,
     var7QuantName, var7QuantNestedOk, var7QuantNestedPair, var7QuantNestedQuant,
     var7QuantOrdinary, var7QuantPairOk, var7QuantRange, var7QuantSetOk,
     var7QuantShadow, var7QuantStructOk, var7QuantTupleWild, var7QuantValues,
     var7QuantVariantOk, var7DomainsAtoms, var7DomainsChain, var7DomainsMapDep,
     var7DomainsMapPair, var7DomainsRangeConst, var7DomainsRangeExpr,
     var7DomainsTypedIndependent, var7DomainsVariantFieldOk].all
      (fun g => match load g "m" with | .ready .. => true | _ => false) = true := by
  decide +kernel

/-- The pilot, read-back and counter selections are in scope and load. -/
theorem pilot_ready :
    [(twoCounters, "m"), (initOrder, "m"), (keyedLog, "mem"), (keyedLog, "tail"),
     (writeRead, "mem"), (writeRead, "tail"), (writeRead, "zero"),
     (countersPilot, "good"), (countersPilot, "swapped")].all
      (fun (g, m) => inAdmissionFragment g m &&
        match load g m with | .ready .. => true | _ => false) = true := by
  decide +kernel

end SourceSem.EffectControls

#print axioms SourceSem.EffectControls.mem_safe
#print axioms SourceSem.EffectControls.tail_safe
#print axioms SourceSem.EffectControls.zero_violation
#print axioms SourceSem.EffectControls.counters_safe
#print axioms SourceSem.EffectControls.swapped_violation
#print axioms SourceSem.EffectControls.handle_refusals
#print axioms SourceSem.EffectControls.handle_boundary
#print axioms SourceSem.EffectControls.probe_refusals
#print axioms SourceSem.EffectControls.variant_refusals
#print axioms SourceSem.EffectControls.commit_refusals
#print axioms SourceSem.EffectControls.conformance_refusals
#print axioms SourceSem.EffectControls.trait_refusals
#print axioms SourceSem.stored_interfaces_bound
#print axioms SourceSem.EffectControls.admission_refusals
#print axioms SourceSem.EffectControls.keyed_caller_refusals
#print axioms SourceSem.EffectControls.expression_root_admission
#print axioms SourceSem.EffectControls.pure_self_calls
#print axioms SourceSem.EffectControls.admitted_traits_law_free
#print axioms SourceSem.EffectControls.effect_law_admission
#print axioms SourceSem.EffectControls.callable_keys_unique
#print axioms SourceSem.EffectControls.declaration_names_unique
#print axioms SourceSem.EffectControls.declaration_name_admission
#print axioms SourceSem.EffectControls.callable_admission
#print axioms SourceSem.EffectControls.free_callables_receiverless
#print axioms SourceSem.EffectControls.free_receiver_admission
#print axioms SourceSem.EffectControls.default_feature_boundary
#print axioms SourceSem.EffectControls.default_feature_admission
#print axioms SourceSem.EffectControls.behavior_signature
#print axioms SourceSem.EffectControls.body_receiver_scope
#print axioms SourceSem.EffectControls.receiver_admission
#print axioms SourceSem.EffectControls.interface_lookup_agrees
#print axioms SourceSem.EffectControls.generic_effect_names_unique
#print axioms SourceSem.EffectControls.interface_admission
#print axioms SourceSem.EffectControls.fixed_width_precedence
#print axioms SourceSem.EffectControls.fixed_width_admission
#print axioms SourceSem.EffectControls.implementation_paths
#print axioms SourceSem.EffectControls.concrete_impl_owner
#print axioms SourceSem.EffectControls.implementation_admission
#print axioms SourceSem.EffectControls.admitted_storage
#print axioms SourceSem.EffectControls.stored_trait_request
#print axioms SourceSem.EffectControls.stored_request_admission
#print axioms SourceSem.EffectControls.builtin_owner_admission
#print axioms SourceSem.EffectControls.action_arguments
#print axioms SourceSem.EffectControls.action_results
#print axioms SourceSem.EffectControls.admitted_actions
#print axioms SourceSem.EffectControls.inventory_exact
#print axioms SourceSem.EffectControls.admitted_passes
#print axioms SourceSem.EffectControls.plain_binder_only
#print axioms SourceSem.EffectControls.source_binder_admission
#print axioms SourceSem.EffectControls.shared_binder_controls
#print axioms SourceSem.EffectControls.source_declaration_bounds
#print axioms SourceSem.EffectControls.type_and_key_controls
#print axioms SourceSem.EffectControls.template_domain_controls
#print axioms SourceSem.EffectControls.template_containment_controls
#print axioms SourceSem.EffectControls.admitted_fragment
#print axioms SourceSem.EffectControls.monomorphic_declarations
#print axioms SourceSem.EffectControls.every_body_concrete
#print axioms SourceSem.EffectControls.fragment_controls
#print axioms SourceSem.EffectControls.fragment_scope
#print axioms SourceSem.EffectControls.callable_context
#print axioms SourceSem.EffectControls.source_body_admission
#print axioms SourceSem.EffectControls.source_method_admission
#print axioms SourceSem.EffectControls.callable_site_controls
#print axioms SourceSem.EffectControls.action_type_admission
#print axioms SourceSem.EffectControls.value_call_is_function
#print axioms SourceSem.EffectControls.pair_shadows_left
#print axioms SourceSem.EffectControls.call_position_admission
#print axioms SourceSem.EffectControls.choice_binds_name
#print axioms SourceSem.EffectControls.require_in_step
#print axioms SourceSem.EffectControls.quantifier_not_step
#print axioms SourceSem.EffectControls.guard_position_admission
#print axioms SourceSem.EffectControls.wildcard_not_binder
#print axioms SourceSem.EffectControls.admitted_type_domain
#print axioms SourceSem.EffectControls.self_domain_owner
#print axioms SourceSem.EffectControls.domain_part_hidden
#print axioms SourceSem.EffectControls.binder_admission
#print axioms SourceSem.EffectControls.pilot_ready
#print axioms SourceSem.EffectControls.bounded_keys
#print axioms SourceSem.EffectControls.keyed_log_counts
#print axioms SourceSem.EffectControls.keyed_isolation
