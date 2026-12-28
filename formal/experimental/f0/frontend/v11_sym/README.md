# Symbolic induction on v1.1

Safety by an inductive invariant over symbolic states. No state is listed, and neither is any start.
The claims are those of `SourceStatementV11`, of `StepStatementV11` for a model whose step properties are
covered, and of `RefineStatementV11` for one whose refinements are. Everything here is on the proof side: `V11Core` and the
statement do not change, and the audit refuses a root that falls back on a state set.

`SymHint` proposes a certificate for each model of `targets.tsv` and `prove.py` has the kernel check it.
`results.tsv` is what the last run of each target said.
The toy model in `controls/` has a certificate written by hand.

`targets.tsv`, `hints/`, `templates/` and `models/` are fixtures for the tests of this proof engine. The CLI never reads them,
and a proof that needs a hint, a template or a setting of its own does not count as coverage. The CLI makes
[one attempt](../cli/README.md#symbolic-proofs) from the source alone, with the same settings for every model.

| Module | What it has |
|---|---|
| `SymValue` | Terms over cells, cubes (a domain for each cell, and linear facts), new cells |
| `SymLinear` | Linear forms, bounds with overflow, `entails_sound`, `farkas` |
| `SymEval` | `sev`, which follows `interp` on terms and says which cell or bound it needs. Set operations, including removal of symbolic elements |
| `SymSound` | `sev_ok`, `sev_fault`, and `eval_mono`, `run_mono` for more fuel |
| `SymTotal` | The three tables, hypotheses, case splits (`open_sound`), `Total` (`total_sound`) |
| `SymFrame` | `frame_sound`, and why a predicate holds of a term (`why_sound`) |
| `SymCover` | `cover`: the kinds of element of a set that a function builds, `cover_sound` |
| `SymCert` | The checker of actions, `check_sound`, `maps_cells` |
| `SymStart` | `Hint.Inv`, `Enters`, `init_sound`, `contextStub%` |
| `SymInduct` | `stepCheck`, `inductionC`, `Sym.safe`, and `covers`: the invariant holds within the constraints |
| `SymEdge` | Step properties: `edgeCheck`, `edge_sound`, `AroundS`, `boundS`, `Sym.safeS`, `judged%` |
| `SymRefine` | Refinement maps: `MapCheck`, `AroundR`, `boundR`, `Sym.safeR`, `Sym.safeSR` |
| `SymHint` | Untrusted. Finds a certificate and writes it as JSON. No proof may import it |
| `SymRead` | `sym%`, which reads that JSON back as a term |
| `SymGeneral` | `auditGeneral`: is the proof general, or does it go through the states in some disguise? Runs `auditSym` first |
| `SymGrammar` | The predicates that `auditGeneral` knows, and nothing else |
| `SymSpan` | The bounds of the cells of a cube, for the audit |
| `SymTerm` | Reads certificates from a proof term by the kernel |
| `SymAudit` | `auditSym`: `auditRoot`, no writer below the root, no state sets, and the theorems a root must use |

## What a reviewer should look at

- `Sym.safe`, `Sym.safeS`, `Sym.safeR` and `Sym.safeSR` are the only ways from here to a claim. Their certificate arguments are untrusted.
- `tables` binds the table `.model` to the program under proof, `.hint` to the hint's own, and `.steps` to what
  the hint says the step properties run on. `Sym.safeS` asks that this is the table of the source. A
  hypothesis is reused only for the same table and function, at no more fuel (`Hyp.says`).
  The arguments must be equal or the reader must prove that the predicate evaluates identically on
  them (`sameInput_sound`). For example, a quantifier over an unchanged sequence can reuse the source
  hypothesis if the body only reads the element. For a helper called with different arguments, the
  reader can also compare the reads in its body when both argument lists evaluate symbolically.
  It uses the actual argument order and fuel, checks guards and match arms, and stops expanding
  calls inside the helper.
  It compares the entire result, including faults and gaps, without deciding the predicate on each input.
- A hypothesis is the invariant or a constraint on the *source* state, or a guard that this branch has
  passed. `init` starts with none. The checker hands them down a branch, never up or across.
- `Total` proves that a term gives a Boolean, or a given Boolean. `Why.parts` uses the second to prove a
  predicate conjunct by conjunct. `know` takes one branch only after it has proved the condition.
- In `Total` a condition that failed is recorded as itself with the value `false`, at the fuel of the
  parts, not as a negation.
- `Enters` and `inductionC` are about `Context.lets`, so about both kinds of constraint. See Step constraints.

- A certificate may have holes, in two levels: groups, and the parts of a group. `filled` checks a range of
  both and only looks the others up. `filled_sound` needs all of them, and `startCheck_of` and
  `stepCheck_of` ask for ranges that cover everything. Every piece is a theorem of its own, because the
  kernel's memory grows with the certificate that one theorem checks.
- Fixed-width `saturating_add` and `saturating_sub` work on linear operands. For `saturating_mul`, one
  factor must be constant for this rule to apply. `sClamp` splits at the signed or unsigned bounds and
  keeps the linear result between them. `saturating_agrees` checks this against the canonical evaluator.
  The CLI exercise `saturation` checks a [counter](../cli/saturation.spock) over all 65,536 levels.
- For `wrapping_add`, `wrapping_sub` and multiplication by a constant (`wrapping_mul`), `sWrap`
  takes the low bits of the linear result as a Euclidean remainder modulo `2^w`. A signed result
  with its high bit set loses one modulus. `wrapping_agrees` proves agreement with `wrap`.
  The CLI exercise `wrapping` compares a [16-bit sequence counter](../cli/wrapping.spock) with
  the Rust engine through a full cycle, including the transition from 65,535 to zero.
- `Sv.pick` is a list of known elements, each with a Boolean that says whether it is there. As a set it needs
  elements in strictly ascending order (`setOf`), and every bit must be known to be a Boolean. `union_agrees`,
  `diff_agrees`, `sInter_agrees`, `disjoint_agrees`, `subset_agrees`, `mem_agrees` and `sameSet_tells` check
  those operations against the canonical evaluator, using linear bounds on Boolean cells (`i + j <= 1` for
  disjointness and intersection, `i <= j` for subset, and `countBits` for `isEmpty`) when bits are not yet split.
  A singleton already has canonical order even if its element is symbolic. For a comprehension or union
  with symbolic integer keys, `ordered_agrees` and `sUnion_agrees` check the same insertion order and
  duplicate removal as the canonical evaluator. An undecided comparison asks for a case split. A minimum
  or maximum can still be computed without sorting the remaining keys (`least_agrees`, `greatest_agrees`).
  When the right side of a difference, intersection, or subset has symbolic elements, `sDiff_agrees`,
  `sInter_agrees`, and `subset_agrees` prove that comparing against the right side preserves canonical order
  and the membership bits of surviving elements. An unresolved equality still needs a case split.
- Once a map's entries are exposed, lookup, membership and update use `keyOrder` to compare keys, and
  key removal (`sRemove`, `remove_agrees`) filters entries by proved equality while preserving symbolic
  values and membership bits on remaining entries. For symbolic integers, including remainders,
  `intOrder_agrees` proves the comparison from the same bounds used for set insertion. A missing key faults
  on lookup and inserts in order on update. Replacement keeps the existing key by proved equality.
  `just symbolic-keys` checks these cases.
- For a finite cell, `Cube.inDom` first checks the term's listed values. For a symbolic integer,
  including one wrapped in unary constructors, `slotBounds_sound` proves membership from two bounds.
  Each constructor keeps only alternatives with its tag and arity. The remaining list must contain
  the entire integer interval in order. `just controls` tests gaps and `just diagnose` checks a
  bounded payload and an overflowing expression from source.
- What the source state owes (range, invariants, no deadlock) is a run as well: `owns`, for the action `duties`.
  When splitting a declaration leaves its body intact and the compiled programs agree, the writer
  uses the original model predicate for induction. If the writer proves
  preservation of split clauses but cannot derive their source assertion, it can try induction
  again with the original declarations alongside their clauses. The kernel checks those declarations
  at starts and successors before `owns` can use them as hypotheses. The ranking writer reconstructs
  the same predicates. A weaker predicate in another program still has to imply the original
  assertion (`just diagnose`).
- `Why.full` puts the cells of a landing into a `same` that lists none. It is applied before the check, so
  soundness does not depend on it.
- `begun` is the result about the starts alone: they are those of the source, there is one, and each
  enters the invariant or is excluded.

## Checking a returned map one key at a time

A direct return can build a Boolean map over known keys, possibly inside single-field
constructors. Splitting on every input bit to learn the whole map can produce `2^n`
cases for `n` bits. When the ordinary evaluator asks for a split, `tabulatedStep`
tries one certificate for all settings of the output bits. It uses the same invariant,
constraints and landing check. If these need a relation between bits that this loses,
the writer can still split as usual.

- `boolResult_sound` proves that the value at **each** key evaluates to a Boolean. It
  checks both branches of a conditional and both operands of an equality at their
  original fuel. A filter can use a Boolean cell as its own indicator only if the
  filter agrees with that bit throughout the cell's domain (`bitFor_sound`).
- `rows_total` collects the actual values for any assignment to the input. In
  `tabMap_sound`, those values fill fresh cells without changing the old hypotheses.
  `build_agrees` checks ordering and duplicate keys against the concrete map builder.
  Thus the result really is one of the maps accepted by the landing. This rule
  applies only at a final return with no pending action.
- `returns_nonempty` uses the step proof's premise that the return succeeded without
  a fault or a gap. Such a return has one result, so the empty path suffices for
  deadlock checking. The CLI exercise `tabulated_return` replays a valid certificate
  against a return with a fault in one row. The kernel must reject the step.

The separate proof form audit follows exact symbolic returns. It cannot follow this
fresh-cell rule. A successful CLI audit alone earns no general proof credit.

## Is a proof general?

A certificate can go through the states of a model and still pass every check above, because the claim is true.
`auditGeneral` reads an audited root and prints one line of JSON after the word GENERALITY. It is experimental: no gate
and no table reads it. It classifies the form of a proof and nothing else. It changes no verdict about the claim, and it is
no credit: a coverage count also has to know where the proof came from, which nothing here looks at. In the JSON
`form_general` is true for the verdict `general` and false for every other.

| Verdict | Meaning |
|---|---|
| `general` | Every part of the proof is of a form that the audit knows, and no rule objects. **It does not mean automatic**: the audit does not know who wrote the hint, and a hint or a template written by hand can be general |
| `enumerated` | At least one rule finds that the proof goes through the states. `reasons` lists them |
| `mixed`, `finite` | A duty, or the whole claim, is proved by a list of states or orbits |
| `unclassified` | Something is not known to be good: a predicate outside the grammar, a module with more than a proof in it, a claim that is not covered, bounds that do not settle, or a proof that the audit cannot follow |

Only what is recognised is `general`. A form that nobody has thought of is `unclassified`.

Only the claims of `SourceStatementV11`, `StepStatementV11` and `RefineStatementV11` can be `general`. Progress and rankings
rest on a region, a rank and a helper as well. Those can list states like an invariant can, and nothing here looks at
them. So every such proof is `unclassified`, and so is any claim that is added later.

### The root

- The root must be one of the `Sym.safe` theorems. Its certificates are read from the term by the kernel (`SymTerm`), and no
  code of the proof runs. An attribute that replaces code (`csimp`, `implemented_by`, `extern`) changes nothing here.
- Outside the library that the audit itself imports, a module may only have theorems and definitions of the types of a
  certificate. A function, an instance, an attribute, a notation or a macro refuses the proof. A definition may be marked
  `noncomputable`. The mark holds only its name and says that Lean made no code for it. The kernel reads the value as before,
  so a list of states with the mark is still found.
- `auditGeneralOf` loads the module of a proof without its extensions and never imports it, so no syntax of the proof is in
  force where the audit runs.

### The grammar

`SymGrammar` evaluates each predicate of the hint over the cells of the state. Helpers, `let`, `match`, conditions and
quantifiers are gone then, linear terms are in one form, and what is left is a formula in clauses. The facts of the skeleton
go the same way. A predicate is known if all of this holds:

- It is made of linear comparisons between cells, tests for a constructor, membership in a set that is a cell or that the
  source declares, quantifiers over a range, a type or such a set, sums and counts over them, and Boolean combinations.
- A list or a table in its text is a range, a whole type, or one that the source has in its own text.
- A clause has at most one comparison of numbers and speaks of at most two parts of the state. A complete family (the cells
  that differ only in their key) counts as one part under `exists` and in a count.
- No number is only said not to be a constant.
- The factors of a form have one size, and each cell that is no number adds one of two numbers to it. So a sum of conditions
  is a count and not a table.
- At most one part of the state has a single value in all states, and no number has a single value or a block of a few in a
  case of another part. A sum that counts a flag is looked at for each value of the flag. The equations are solved
  together, so it does not matter how they are written.

What costs too much to check is unknown as well.

### The branches

- Starts are symbolic, and no `Move.pin` is used. Each split and question is about a cell that the source reads, and
  something below it needs the answer.
- A branch must not fix every cell that the claim depends on, nor every cell that the steps depend on. This holds for one
  cell alone too, if it is an enum with more than two values (`round` of `controls/window.spock`). For each duty (a conjunct of a promise, or of a predicate)
  it must also leave more than 16 states of the cells that this duty depends on, and more than one cell if there are
  three or more. Dependence goes backwards over what the steps change, so a counter that has nothing to do with a duty
  does not hide that the rest is enumerated.
- What the source asks for besides its promises is a duty too: the range of each number, the constraints, where a run may
  end, and the steps themselves, which depend on all that the source reads. So no cell that is split is without a duty.
- A number may not be taken in blocks. A block is at most a third of the values that the number can have, and any finite part
  of a number without a bound. However a range is cut into three parts or more, one of them is a block. This goes for the
  numbers that a step or a start picks as well. A form of several cells may be cut at two places, for less, equal and more.
- Every frame is held to the same rules, those of the starts too.
- Starts may not be tried one by one: no case for each value that a start picks from (`.any`), nor for each kind of element
  (`.cover`), however many starts each case has. Any other case at a start may not leave 16 starts or fewer. In a step, more
  than two numbers or kinds of number may not be tried one by one.
- What is proved of a start, of a start of a refinement, or in a frame of the starts may look at a flag both ways if the rule
  that it proves asks for the flag. It may not split a number or a cell with more than two values, nor split anything that
  the rule does not ask for, however many starts that leaves.
- It may not ask where a number is, not even if a condition of the source asks the same. Only the source itself may ask that,
  while it picks the start, as `coffee_can` does in a `require`. Those questions count towards the two places where a form may
  be cut. Otherwise `x <= 0 || x <= 1 || ...` in the source would let a proof take `x` value by value.
- A split that a guard of the source asks for in the same branch does not count, except for the rule on every cell.
  To show that a step exists, a live pick may use one comparison that the deterministic prefix of the next
  action requests, including a condition inside its return value. Undoing that cut must expose the same question
  or its complement before any witness choice. The proof of `dial` uses one such comparison. A proof that visits
  each tick still fails. In `nearby` the proof isolates zero where the source allows zero and one. In
  `chosen_guard` the comparison belongs to a chosen arm. Neither comparison earns credit.

### What it costs and what it misses

The rules cannot always tell a relation from an enumeration, and then they refuse. This hits relational proofs too: of models with a small state, of models where one step fixes the state by its guards, of promises about two or more
flags and one other cell where the proof looks at all the flags (`lights`, `filled`, `dimmed_small` and `signs` of
`controls/window.spock`), and of invariants with wide clauses, such as "if this process is here and that one there, then
one of these numbers is smaller". No rule may be widened for the sake of one model.

Known limits, which are so by design. Nobody has shown that a certificate cannot reach them:

- **The threshold is 16.** A branch is refused if it leaves at most `small = 16` states of what a duty depends on. Flags that are
  enumerated while two or more other cells of the same duty stay open are not found.
- **Lists of the source.** A list or table that the source has in its own text is allowed in a predicate.
- **Clauses of two parts.** A clause about more than two parts of the state is refused, also where it is a relation. Within two
  parts, a list of the values of one pair of flags passes, since every relation over two flags is such a list. So does an
  equation between two numbers for each value of a flag.
- **Two blocks.** A number that is cut once, into two parts of more than a third each, and a form that is cut at two places.
- **Flags of a start.** Where the promise asks for several flags that a start picks, its proof may look at each of them, so it may go
  through all their combinations. The start itself must still take them as unknowns.
- **Two questions of the source at a start.** A `require` that always holds, such as `x <= 0 || x <= 1 || true`, still lets a
  proof cut `x` at two places. That isolates up to 2 values for each linear form (`can_asked` of `controls/window.spock`).
- **Questions of the source in a step.** The limit of two places counts only the questions that a certificate adds by itself.
  A step or a promise that asks for each value of a number in its own text may be followed value by value.
- **One cell of a larger state.** Where the source itself asks for the value of an enum, a proof may go through its values if
  the claim depends on another cell that stays open, even one that has nothing to do with the enum (`ring_load`).
- **The start of the spec.** That the `init` of the spec in a refinement has a value (`image start`) is held to the rules for
  steps, not to those for starts.
- **The author.** Whether a person or a program wrote the hint.

`leaves` and `live` in the report are for a reviewer. No rule reads them.

`just general` proves disguised certificates to a claim. Among them is one list of states in several hundred forms
(`controls/Disguise.lean`), and none may be called general, while the relation that the list is the same as is general in most
of those forms. It takes each rule out in turn to show that it is needed.

`auditSym` finds a writer below a root without a list: it is a module that has a program (`main`, or a function from the
words of a command line to `IO`), or whose name ends like that of a writer (`Hint`, `Search`, `Propose`, `Proposer`,
`Writer`). Only the modules that the audit itself is made of and the files of the toolchain are left out, and none for its name. A module that proposes something, is no program and has another name is not found.

## Marks: counting without states

`Dom.mark i vs` is a cell that nothing in the state holds. Its value is whether cell `i` has one of the values
`vs`, so it is known once cell `i` is, and a certificate cannot choose it (`Dom.Has`, `Cube.seats`).

- A Boolean cell counts as 0 or 1 in a linear form. So `{p for p in Proc if self.pc[p] in S}.len()` is the
  sum of one mark for each process, and a step that changes one `pc` changes one term of the sum.
- `overAll` bounds the marks of one cell together: exactly one value holds. That gives a partition (the marks of
  all the values sum to 1) and that two marks without a common value are not both true.
- `Move.split` on a mark leaves the cell with the values that the mark allows (`Cube.casesOf`).
- `Bit.any is` is the disjunction of the marks `is`. `toSet` of a list with unknown elements (`toSet_agrees`) gives each
  possible element such a bit, so an element that is there twice is in the set once.
- A comprehension evaluates its condition once for each element (`sTest`, `test_splits`), and then takes the cases
  of the bit. `gather_agrees` says that this agrees with `interp`.
- A `Frame` may have linear facts about its cells. `Frame.facts` is checked where the frame is used, like its domains.
- `duties` returns the source state once for each thing that it owes, with a number, so that each can be a
  theorem of its own. `owed_stands` needs all of them.

The writer decides which marks there are. It looks for a refutation with floating-point numbers and then finds exact
weights for the facts that it used. The kernel sees only the weights.

`just mutants` breaks a gate of `barriers` in two ways and the guard of the writer in `readers_writers`. For each the
kernel proves that no certificate for the steps passes with the hint, and replays a trace of a small model to a
state that fails an invariant. The small model of the source as it stands has none. `controls/queue.spock` lets a
request wait twice and an actor wait with both kinds.

For `binary_search` it reads the value at another place than the midpoint, and lets the lower end pass over an element. The
kernel also refuses the certificate of the starts without any one of its 8 kinds, and the whole one for a source that starts
from sequences in any order.

## Quotients, places and ranges

These are for an index that a proof does not know, such as the midpoint of a search.

- `x / d` and `x % d`, for a linear form `x` and a constant `d ≥ 1`, use a cell `q` with `d * q <= x <= d * q + d - 1`
  for nonnegative dividends. For negative dividends, `sQuot` asks for the quotient of `-x` and negates it.
  This rounds toward zero and gives the remainder `x - d * q` the sign of the dividend when nonzero.
  The magnitude is a mathematical expression, so the least signed input is allowed. The result still
  has to fit its source width. `sQuot_agrees` proves agreement with `tdiv` and `tmod`.
- `Hint.quots` lists the forms that get such a cell in the source state. `Hint.room` adds the cells and their facts, and
  `room_sat` shows that every state of the hint has them, so this assumes nothing.
- The quotient of a form that differs from the listed one may be the same cell or one more. The facts decide
  which, and otherwise the writer splits. So the parity of `white - 2` follows from that of `white`.
- A zero, negative or unknown divisor falls back to evaluation on known values only. A zero divisor faults.
  For the least signed number and -1, `rem` faults and `intRem` gives 0.
- An element at an unknown place (`sPlace`) asks for `0 <= i`, then `i <= 0`, `i <= 1` and so on. An index below zero or
  past the end is a fault, as in `interp`.
- A quantifier over `a..=b` with unknown ends (`sOver`, `sSpan`) goes through the integers from the least `a` to the greatest
  `b`, at most 64. Whether an integer is in the range matters only where the body would end the quantifier.
  `span_agrees` compares this with the list that `rangeSet` makes.

## Sets by kinds of element

`cover` (`SymCover`) follows an expression that builds a set, such as the recursive `sorted_seqs`, and lists its kinds of
element: terms over cells of their own, with domains and linear facts. The 1,286 sorted sequences up to length 8 are
8 kinds, one for each length, and with the value they give 6,430 starts that nothing lists.

- `cover_sound`: at this fuel the evaluation gives a list, every element is of one of the kinds, and the elements in `has`
  are there. A kind may allow more than the set has, which makes a proof harder and not wrong.
- `tidy` renames the cells of a kind and drops facts, so that the same kind found twice counts once. It checks its result by
  `Cube.seats` and `Cube.fits`.
- `Cert.cover` has one certificate for each kind. The checker computes the kinds itself, so one that is left out is
  refused. It works only where there are no cells yet, which is so in `init`.
- `Pick.member` names one of the elements in `has`. That is how the path to a start goes through such a set.

## Choices from a range with unknown ends

- `Cert.range` follows `any x in lo..=hi` where an end is a term. It adds one cell for an integer, with the facts `lo <= x` and `x <= hi`.
  The ends are evaluated with one unit of fuel less, as the source does, and one that may fault, is unknown or is no integer is refused.
- `Pick.within` names one value of such a range on the path to a start. The kernel checks that the facts so far put it between the ends, so a
  range that may be empty is no start and hides no deadlock.
- `auditGeneral` does not know the rule yet, so a proof with it is `unclassified`.

## Binding the minimum of a set

In an action, a `let` binding can ask for the minimum or maximum of a set of symbolic integers.
With a right-to-left fold, each comparison can double the number of copies of the rest of the proof.
When the evaluator asks for a comparison, the writer can instead use `Cert.any` with one child
per element of the input list.

- `minimumCases` evaluates the entire operand of `toSet` at its original fuel for both `.min` and `.max`.
  The list must be nonempty and every element must have an integer linear form. A fault or gap supplies no cases.
- For candidate `a`, bind `a` and add `a <= b` (for `.min`) or `b <= a` (for `.max`) for every input `b` in that child only.
  `minimumCases_sound` shows that the first or last element of the ordered set belongs to the original
  list and satisfies all the inequalities. At least one child therefore covers the actual value,
  including ties. The checker requires a proof for every child, even for repeated entries.
- The ordinary evaluator and existing comparison certificates still work. `auditGeneral` does not
  follow the new binding cases, so a proof that uses them is unclassified.

## Step properties

A row with the option `edges=N` claims the `step_properties` at entry N of the model, by
`StepStatementV11.Claim`. The row does not list the setting as left out.

- `SafeS` asks that every raw step from a state within the constraints satisfies the properties or changes
  nothing. That includes a step to a state that a constraint excludes.
- `edgeCheck` follows `next` a second time from the state of the invariant, as the action `paired`, which returns
  each successor with its source. The certificates for the starts and the steps stay as they were. For a pair
  there are two reasons: `Keep.same`, both states are equal, or `Keep.all`, one `Total` for each property.
- The loader links the properties into a table of its own, with other places for the functions. `AroundS` says
  that the source gives this table, this listing and these places, for any run of `init`.
- `readS` also runs `init` on that table, and fails if it faults. So `Sym.safeS` needs a `startCheck` for the
  table too. Its hint is `anything`, which allows every state.
- Neither set of starts is listed. `readS_of`, `StepContext.judge_starts` and `StepContext.holds_within` of
  `v11/` carry the result over to the context with the real starts.

`just edges` has the controls. It breaks the properties or a step of `coffee_can::thousand_beans` in four ways, and for
each the kernel proves that no certificate passes for that hint (`never`). It also runs small models
of `v11/controls/step_props.spock` against what the Rust engine reports.

## Step constraints

A landing under `step_constraints` is judged as a pair, the source and the successor, in the order of `Context.lets`:
the state constraints on the successor first, then the step constraints one after the other.

- `Landing.cross` keeps the pair: every constraint gives `true`, and the successor is in the invariant.
- `Landing.bar` leaves it out: the constraints before one give `true` and that one gives `false`. A later one is not
  evaluated, so its fault does not count. The successor still owes its range and the invariants of the model.
- A constraint that faults or has no result is neither, so the proof fails.
- A start has no step, so only the state constraints judge it. `begun` still needs a start that they admit.
- Deadlock is about the raw successors, before any constraint.

`just constraints` proves small models here and again by their state sets, as the same statement, and compares the refused
ones with the search. They have a state that is reached by an admitted step and by one that is not, a filter that
hides the fault of the next, and a fault and a gap. `controls/tcp_opens.spock` is a small model with
`State::single_active_open` of `tcp::two_peers`. That model itself has no proof here.

## Refinements

A row with the option `maps=N` claims the `refines` at entry N. The route is `.finite`, which selects the requests that
the statement can judge. With `placed .states` they would count as not asked.

- `AroundR` says what the source gives without its starts: which requests stand, and for each its map, its linked table and
  the `init` and `next` of the spec. `boundR` adds the binding of the model and gives `BoundR`. No start is evaluated.
- An `Image` is a term with cells for the abstract state. `MapCheck.answers` shows that `init` and `next` of the spec
  have a result for each of its instances, so also for an abstract state that no source state maps to.
- `MapCheck.looks`: the map has a value of that form at every state within the constraints. `opens`: the image of every raw
  start is a start of the spec. `moves`: for every raw successor, also one that a constraint leaves out, both images are
  equal or the spec has that step.
- Each request has its own certificate, table and image. A map on one table proves nothing for another.
- `none_open` in the generated proof shows that no request is left, and the claim then says `[]` for them.

The writer restarts a case when the two images have no step between them, with the source cells that decided it split.
`just refines` has the controls. `controls/ring.spock` has 192 starts and a map to a spec with several, like
`ewd998`, and its proof names none of them. A broken map, gate or start has a theorem that no certificate passes for
that hint and image, or is refused by the writer. A proof about another map, table, start or order of requests does not compile.

## Hints

A row of `targets.tsv` names the entry, text of this lane that is added to it (`models/`), the model, what the
claim leaves out, the constraints, the number of states where an engine counted them, and a model of
`hints/` whose invariants are the hint. The graph that a claim is about comes from the entry and `models/` only.

A hint costs least when it is a conjunction of small clauses, because a case then cites one of them. In
`ewd998` Safra's invariant is one clause for each place of the token. That took `small` from 506 CPU
seconds to 64. `pin=N` lets the writer take a cell value by value, up to N of them, where an operator has no rule. Other options (`edges` and `maps` are above): `span` is the longest range whose values are listed, and `piece` the weight of one
theorem. `single` has one bit for each number of the state with a range, in the order of the skeleton, and lists the values of those whose bit is set. With
`drawn=1` an integer from a domain that is not the range of a key is one new cell. `images` is `span` for the images of a refinement. `each` is the least number of theorems in a process: neighbours share one while their parts of the
certificate have at most `GROUP` nodes together, and a group that reaches the memory limit is checked again piece by piece. `cap` is the most values that a cell lists: a set with
more gets a bit for each possible element. Without an explicit `cap`, the safety writer can also list
a multi-constructor field with an exact domain of up to 128 values, the automatic proposer's ceiling.
This fallback never guesses integer bounds from constants. `seq` is the length of the longest sequence in a kept state. `marks` is the most marks that the writer
may add, and 0 without it. `ints=N` says that a sequence holds integers from 1 to N. With `own=N` a
clause of an invariant of the model is tried in up to N cases, and the writer first asks what the hypotheses
answer, which makes the answers facts. `sets=1` follows the starts by kinds of element.

A file in `templates/` has predicates and no model. Its first line names them, and a row asks for them with
`::template`. `prove.py` then makes the hint model from the model of the row, so another target of the same
shape needs a row and nothing else. `two_phase_commit` serves all four models of `voucher_transaction`.
Its predicates never say that the vouchers have changed after a commit, because in `transfer` BEFORE and
AFTER are the same and `before()` still holds.

## When a proof fails

The model is `open`. The writer leaves `cert.json.failure`: the phase (`start`, `step`, or `own` for the
source state, `table` or `edges` for the step properties, `image`, `seen`, `opened` or `moved` for a refinement), the choices that lead to the first branch it could not close, the predicate that is lost,
and what is known there. If a short search finds one, it adds a counterexample to induction (CTI): a state that
the hint allows and a step from it that leaves the hint, computed by the canonical evaluator.

**A CTI never refutes a model.** Nobody has shown that its state is reachable. It says that the hint is not
inductive. Only a trace from a start that is replayed refutes a model, and nothing here looks for one.
`just diagnose` has the controls: for two safe models the kernel proves that the state of the CTI is outside the
full invariant.

## Receipts

`prove.py` does not check a piece again while nothing that it depends on has changed. A receipt is the `.olean` of a
module in the shared cache. Its key has the text of the module, the flags, the whole toolchain, the files that it reads
and the keys of its imports, down to the sources of the checker. Lean runs in a directory with only those files, so an
input that the key leaves out is an error. The certificate is searched for, `Data` is compiled and the audit runs every time.

A receipt is worth what its writer is worth, because Lean does not check an imported `.olean` again. So reuse is
feedback and **no evidence for a merge**. `RECEIPTS` says whether `just build` and the `prove` recipes reuse:
`lane`, the default outside CI, takes any receipt that is intact and writes new ones. `off`, the default in CI,
reads and writes none.

`cpu_s` and `peak_mb` in `results.tsv` are what the proof cost when its pieces were checked. A group that reached the
memory limit adds its time and not its peak. `receipts.tsv` beside a proof
says which pieces this run checked, and the last line of the output what it spent. `just receipts` has the controls.

## What the claims say

- `acp_sb`: Projected, and thin. The models have no invariants, so the claim is that no reachable state faults.
  The temporal properties are left out.
- `ewd998`: Projected, within the state constraint. Liveness and the refinement are left out or pending. The 219
  million states of `four` are the figure in the notes of the spec, not a count of ours. Nobody counted those of `five`.
- `chameneos`, `simple_regular`, `bakery`: Full.
- `voucher_transaction`: all four are Full. `issue` includes its refinement of `voucher_life_cycle` by `as_life_cycle`.
- `nbacc_ray97::two`: Full. The model has no invariants and does not select `validity`, so the claim is that
  no reachable state faults or deadlocks.
- `fifo::three_messages`: Full, within the constraint on the length of the queue. The model has no invariant
  about the order of the messages, so the claim does not say that the queue is first in, first out.
- `coffee_can`: Projected. The two step properties are covered: each step takes a bean out or changes nothing,
  and the number of white beans keeps its parity. Fairness and the temporal properties are left out, so nothing
  is said about termination. Every state of the model is a start.
- `barriers::six`: Full. Deadlock is checked, so the claim includes that some process can always move. It also includes the
  refinement of `barrier` by `as_barrier`.
- `readers_writers::three`: Projected. Fairness and liveness are left out, so nothing is said about whether a
  request is ever served. Neither `safety` nor the claim says that the queue is bounded. The hint does, by
  `once`: no request waits twice.
- `binary_search::five_values`: Projected. `result_correct`, `type_ok` and `inv` hold for every sorted sequence of 1 to 8 values
  from 1 to 5. Fairness and `termination` are left out, so nothing is said about whether the search ends.
- `stock_ledger::large` and `simple::eight` are not in the corpus. Their models are in `models/`.

## Open

`open.tsv` has three models that are not in `targets.tsv`. The limit for a target is 30 CPU minutes, which no code checks.
For one process the code enforces 8,000 MB, as Lean's `-M` and in the summary of a hosted run, and 1,800 s of wall
time.

| Model | What is known |
|---|---|
| `boulanger::three_procs` | No certificate. The writer finds the one for the starts in 2 s and then reaches its limit of 1,800 s in the steps, so the first open obligation is `stepCheck`. An earlier version of this page said that the search took 290 s and that a sample projected 1,738 CPU s. The writer of that commit (`d5fcf8d68`) did not end within 15 CPU minutes on the same input either, so do not count on those figures |
| `ewd998::six` | Proved and audited within its constraint. At `piece=1500` two hosted runs took 1,761.7 and 1,675.7 CPU s, only 38 and 124 under the limit, with a peak of 4,886 MB for one process (runs 51728775187 and 51730904615; [`cost/`](cost/README.md)). The runners had different CPUs. It has no row in `results.tsv` |
| `voting::three_acceptors` | Proved and audited from the invariant that the source declares, with `refines` and `symmetry` left out, so the claim is Projected. An assisted benchmark for quorums that share a member, and no coverage |

## Limits

- A refinement is about steps. Fairness, temporal properties and rankings have no symbolic proof here.
- An operator without a rule of its own is evaluated only on known arguments, or on the values of a cell with
  `pin`. Elsewhere `sev` asks
  for a split or is stuck, and then the proof fails.
- The checks are sound and not complete. A control that ends in `false` shows that this certificate
  is refused, not that no other one exists.

## Hosted runs

Run proofs and controls on GitHub's runners, not on a developer machine. Push the branch, then

```
just hosted <branch> "<items>" [full-sha]
```

An item is a `file::model` of `targets.tsv` or `open.tsv`, a suite (`toy`, `controls`, `weak`, `diagnose`, `edges`,
`constraints`, `refines`, `mutants`, and `progress`, `progress_controls` of [`v11_progress`](../v11_progress/README.md), and `past`,
`past_controls` of [`v11_past`](../v11_past/README.md), `branch`, `branch_controls` of
[`v11_branch`](../v11_branch/README.md), `prob`, `prob_controls` of [`v11_prob`](../v11_prob/README.md), `confined`, `confined_controls` of
[`v11_confined`](../v11_confined/README.md), `number` of [`v11_number`](../v11_number/README.md), and `generic`, `assume`, `handle`, `imports`, `library`, `compose` of
[`v11/controls`](../v11/controls), which compare Lean with the Rust engine), `mutants:file::model`,
`general:file::model` (what `auditGeneral` says of it), `auto` and `auto:PATH.spock::model` of the
[automatic proposer](auto/README.md), `origin`, `cost` (the [assisted benchmark](cost/README.md), which `suites` leaves out),
`all` (every target) or `suites` (every suite). A run of `record:PATH.spock::model` takes nothing else and
[records where each proof comes from](origin/README.md). With a
SHA the run fails unless that commit is the head of the branch. The workflow is `.github/workflows/f0-proofs.yml`.
It is not part of Gate and blocks no merge. Every four hours (00:17 UTC and every four hours after),
the workflow runs `all suites` for main if the inputs changed since the previous schedule. It checks both
names of a rename and runs on an inconclusive comparison. The separate [smoke check](../cli/README.md#smoke-on-main)
still runs on pushes. Start one large run at a time. A dispatch holds up to 30 concurrent jobs, a scheduled run up to 8.

Register a feedback suite in [suites/](suites/) with one `NNN-name.json` file. The three digits order jobs.
Use a unique lowercase name starting with a letter, followed by letters, digits or underscores. The prefix `record`
and the names `all`, `suites`, `baseline` and `cli` are reserved. Every entry must be a valid file.
Set `script` relative to `frontend/`, `writer` to a boolean and `schedule` to `suites` or, for an explicit
measurement like `cost`, `manual`. Optional fields select `strace`, a `build` directory under `v11/controls`
with its ordered `engines`, or `models` (`batch`, `separate` or `source`). Check the jobs with `just hosted-test`
and `just hosted-plan` with `RUN` set to `all suites`. Record planning and summary never load these files.
The ledger still checks the entire workflow and planner against the record commit.

A newer dispatch can cancel an earlier first attempt on the same branch with exactly the same `run` text.
The optional SHA must match the head before cancellation. Tags, reruns and `record:` runs stay separate.

Feedback jobs verify the Lean release download and can reuse model-independent Rust tools, Lean libraries
and writers. The cache key binds the build inputs and the SHA-256 of the archive. This detects corruption
but still trusts the cache writer. Lean does not recheck imported modules. Treat reuse as feedback only.
The workflow builds every requested proof anew. A `record:` run reads and writes no Actions cache,
builds its own tools and library, and is the only route to the [general ledger](../ledger/README.md).

The run's summary holds each target to `results.tsv` and fails on a different claim, a missing result or a process
of 8,000 MB. A run does not change `results.tsv`. Artifacts: `f0-summary` (the table and the joined results) and
one `f0-result-<file>_<model>` or `f0-result-<suite>` with the logs, `stages.tsv`, the audit output
(`ProofAudit.log`), the commit and the runner. CPU seconds are those of hosted threads and are not comparable with
a run on another machine.

A heavy target is cut into jobs (`hosted.py`), with about the same weight of the certificate in each share. Its
assembly imports the `.olean` files of the other jobs of the same run, which Lean does not check again. If a group
reaches the memory limit in its job, that job checks its pieces alone and the assembly takes those. Hosted runs use no receipts.

One Lean process may use 8,000 MB. Of the processes that one script starts, only as many run at once as fit in the
memory of the machine at that cap (`slots.py`), whatever `JOBS` says. A 16 GB runner has one such slot.
In the hosted `general` controls, two independent Lean processes can share it at 4,000 MB each.
A control that exhausts its half runs again alone with the original 8,000 MB and the time left.
The proofs of the source models still run at the full cap. `JOBS` in the environment is an upper limit for
the workers of every script here and in the other directories of `frontend` ([`worker_limit.py`](../worker_limit.py)).
It covers builds and certificate writers, which `slots.py` does not count.

## Commands

`just build` and `just native`, then `just toy`, `just controls`, `just weak`, `just diagnose`, `just edges`,
`just constraints`, `just refines`, `just mutants`, `just general` and `just prove`. The justfile says what
each takes. The toy model is
`controls/relay.spock`, and its certificate `controls/Relay.lean`. The same certificate, up to one
number, proves the model with a limit of 10 and of 1,000,000.
