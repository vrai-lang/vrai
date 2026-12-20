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

def bn (round : Int) (ms : List Val) : Val := .record "State" ["round", "s"] (.ofList [.int round, .seq (.ofList ms)])

def bh (round : Int) (ks : List Int) : Val :=
  .record "State" ["round", "t"] (.ofList [.int round, .record "Marks" ["m"] (.ofList [intMap ks 0])])

/-- **Bounded keys inside other types.** A table in a sequence (`bounded_nested`) and a table in
a handler instance's field (`bounded_handler`) are checked key by key, as Rust checks them:
each `within` model is safe over the 3 states Rust reports, and key 2 fails the check on
Rust's two-state trace, in the sequence's second table (`seq_key`) and in the instance
(`handler_key`). -/
theorem bounded_nested_keys :
    Safe boundedNested "within" ∧ (closureOf boundedNested "within" 32).length = 3 ∧
    Safe boundedHandler "within" ∧ (closureOf boundedHandler "within" 32).length = 3 ∧
    checkReported boundedNested "seq_key" [bn 0 [intMap [0, 1] 0], bn 1 [intMap [0, 1] 0, intMap [0, 1, 2] 0]]
      (.predicateFalse 0) = true ∧
    checkReported boundedHandler "handler_key" [bh 0 [0, 1], bh 1 [0, 1, 2]] (.predicateFalse 0) = true :=
  ⟨checkSafe_sound (S := closureOf boundedNested "within" 32) (by decide +kernel), by decide +kernel,
    checkSafe_sound (S := closureOf boundedHandler "within" 32) (by decide +kernel), by decide +kernel⟩

def pairMap (es : List ((Int × Int) × Int)) : Val :=
  .map (.ofList (es.map fun ((a, b), _) => pairVal (.int a) (.int b))) (.ofList (es.map fun (_, v) => .int v))

def bp (round : Int) (es : List ((Int × Int) × Int)) : Val :=
  .record "State" ["round", "p"] (.ofList [.int round, pairMap es])

def bp0 : Val := bp 0 [((0, 0), 0), ((0, 1), 0), ((1, 0), 0), ((1, 1), 0)]

/-- **Tables keyed by pairs.** `bounded_pairs` keys a table by `(Node, Node)`, built over a pair
pattern `(a, b)`. `within` is safe over the 15 states Rust reports; a step that builds the
table over `(Wide, Node)` with a name bound to pairs (`name_key`), or over `(Node, Wide)` with
a pair pattern (`pattern_key`), fails the check on Rust's trace. Pairs are in lexicographic
order, as Rust lays them out. -/
theorem bounded_pair_keys :
    Safe boundedPairs "within" ∧ (closureOf boundedPairs "within" 64).length = 15 ∧
    checkReported boundedPairs "name_key"
      [bp0, bp 1 [((0, 0), 0), ((0, 1), 0), ((1, 0), 0), ((1, 1), 0), ((2, 0), 0), ((2, 1), 0)]]
      (.predicateFalse 0) = true ∧
    checkReported boundedPairs "pattern_key"
      [bp0, bp 1 [((0, 0), 0), ((0, 1), 1), ((0, 2), 2), ((1, 0), 1), ((1, 1), 2), ((1, 2), 3)]]
      (.predicateFalse 0) = true :=
  ⟨checkSafe_sound (S := closureOf boundedPairs "within" 64) (by decide +kernel), by decide +kernel⟩

/-- The rule of the construct gap that `load` stops at, if there is one. -/
def loadRule (g : Surface.Graph) (m : String) : Option String :=
  match load g m with
  | .gap (.construct r _) => some r
  | _ => none

/-- **Pair patterns are read only where Rust agrees.** A table over a pair pattern is read when
its key names the pattern's two distinct names in order. Rust rejects a key in the other order
(`pair_key_order`, `(b, a)` over `(a, b)`) and a key that names a variable the pattern does not
bind (`pair_key_name`, `(a, c)`), so each is a gap at load, at the `support` guard on the key.
A repeated name (`pair_key_repeat`, `(a, a)`) is accepted by Rust, and refused here on purpose:
the pattern is not a pair binder, a conservative gap at the binder. -/
theorem pair_pattern_refusals :
    loadRule pairKeyOrder "m" = some "table key" ∧
    loadRule pairKeyName "m" = some "table key" ∧
    loadRule pairKeyRepeat "m" = some "table binder" := by
  decide +kernel

/-- A pair pattern in a quantifier binder is a gap, whether or not Rust accepts it (it does,
`pair_quant`): the model loads, and its step is the gap. -/
theorem pair_quant_gap :
    (match load pairQuant "m" with | .ready _ starts => decide (bp0 ∈ starts) | _ => false) = true ∧
    diagnoseAt pairQuant "m" bp0 = some (.gap (.frame "binder pattern")) := by
  decide +kernel

/-- **`checks_keys_in_range` on a real model.** In `bounded_keys`, `within` is safe, and the
table `m` (`Map<Node, 0..=2>`, `Node = 0..2`) holds only keys 0 and 1 at every reachable state.
The hypotheses of `checks_keys_in_range` are discharged on the loaded model: `m` is a declared
state field, its type states a bound, and its type is a table keyed by the range `0..=1`; the
checks at a reachable state come from `closure_mandatory` on the checked closure. -/
theorem bounded_keys_in_range {ctx : Ctx} {starts : List Val}
    (hl : load boundedKeys "within" = .ready ctx starts) {v : Val} (r : Reachable ctx starts v)
    {nm : String} {ns : List String} {vs ks ws : Vals}
    (hv : v = .record nm ns vs) (hw : field "m" ns vs.toList = some (.map ks ws)) :
    ∀ k ∈ ks.toList, ∃ z, k = .int z ∧ 0 ≤ z ∧ z ≤ 1 := by
  have hc : checkSafe boundedKeys "within" (closureOf boundedKeys "within" 32) = true := by
    decide +kernel
  have hf : (match load boundedKeys "within" with
      | .ready ctx _ => decide (∃ d ∈ ctx.frame.state.fields, d.name.text = "m" ∧
          typeBound ctx.frame bodyDepth d.ty = .ok true ∧
          ofType ⟨ctx.frame, []⟩ d.ty = some (.map (.range 0 1) (.range 0 2)))
      | _ => false) = true := by
    decide +kernel
  unfold checkSafe at hc
  rw [hl] at hc hf
  obtain ⟨d, hd, hn, hb, ht⟩ := of_decide_eq_true hf
  have hw' : field d.name.text ns vs.toList = some (.map ks ws) := by rw [hn]; exact hw
  exact checks_keys_in_range (closure_mandatory (closedSafe_closure hc) r) hd hb ht hv hw'

theorem keyed_log_mem_closed : checkSafe keyedLog "mem" (closureOf keyedLog "mem" 400) = true := by
  decide +kernel

theorem keyed_log_mem_count : (closureOf keyedLog "mem" 400).length = 103 := by decide +kernel

theorem keyed_log_tail_closed : checkSafe keyedLog "tail" (closureOf keyedLog "tail" 400) = true := by
  decide +kernel

theorem keyed_log_tail_count : (closureOf keyedLog "tail" 400).length = 83 := by decide +kernel

/-- The corpus `keyed_log` models keep their properties over the 103 and 83 states Rust
reports. Their state types bound the table keys (`Map<Node, ...>` with `Node = 0..2`), so the
generated check is read at every state, and `checkSafe` checks that the explored lists are
closed. -/
theorem keyed_log_safe :
    Safe keyedLog "mem" ∧ (closureOf keyedLog "mem" 400).length = 103 ∧
    Safe keyedLog "tail" ∧ (closureOf keyedLog "tail" 400).length = 83 :=
  ⟨checkSafe_sound keyed_log_mem_closed, keyed_log_mem_count,
    checkSafe_sound keyed_log_tail_closed, keyed_log_tail_count⟩

/-- At load, the generated check is present and holds at every start. -/
def startsChecked (g : Surface.Graph) (m : String) : Bool :=
  match load g m with
  | .ready ctx starts =>
    ctx.frame.bounded == .ok true &&
      starts.all fun v => generated ctx.frame v == .ok (some (.verdict .holds))
  | _ => false

/-- **The corpus effect models, accounted.** Each of the three corpus effect models bounds a
table key (`Map<Node, ...>`, `Node = 0..2`), so each has the generated check, and it holds at
every start. `keyed_log_safe` checks the two `keyed_log` closures; the 625-state
`two_counters` closure is not checked here. -/
theorem corpus_bounded_keys :
    startsChecked keyedLog "mem" = true ∧ startsChecked keyedLog "tail" = true ∧
    startsChecked twoCounters "m" = true := by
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
#print axioms SourceSem.EffectControls.bounded_keys
#print axioms SourceSem.checks_keys_in_range
#print axioms SourceSem.EffectControls.bounded_nested_keys
#print axioms SourceSem.EffectControls.bounded_pair_keys
#print axioms SourceSem.EffectControls.pair_pattern_refusals
#print axioms SourceSem.EffectControls.pair_quant_gap
#print axioms SourceSem.EffectControls.bounded_keys_in_range
#print axioms SourceSem.EffectControls.keyed_log_safe
#print axioms SourceSem.EffectControls.corpus_bounded_keys
#print axioms SourceSem.EffectControls.keyed_isolation
