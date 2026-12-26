# Experimental induction for quantified properties

Run `just build BUILD LEAN`, then `just prove BUILD OUT LEAN DUMP SOURCE MODEL` here.
Use absolute paths for the build directory, a new output directory, stock Lean 4.37.0
and Spock's `surface_ast_dump`. SOURCE is relative to the repository root.
`just controls BUILD OUT LEAN DUMP SPOCK` takes a fresh output directory and the
absolute path of the engine. The experiment contributes no CLI or ledger verdict.

## What passes

For each selected occurrence, the kernel checks the equation from the exported graph
to the program, fairness and property. The statement is `QInd.Holds` in
[QRead](QRead.lean). It uses the existing behavior reader to expand fairness and
the two-state reader for property binders. Constraints, symmetry, watched views,
vacant fairness binders and unreadable fairness cannot be dropped. The action
and property binders can range over different values.

[QActions](QActions.lean) shows that splitting choices into jobs gives exactly
the original action, including faults. [QCheck](QCheck.lean) checks one symbolic
state shape for all starts and all successor branches. Each job splits only cells
demanded by the evaluator. The generated proof checks separate jobs in separate
declarations and must consume the entire job list. Its last theorem depends on
the graph equation and [QProof](QProof.lean), with the existing root audit.

For a response P leads to Q, every step from P and not Q must preserve P or reach
Q. A single clause must stay enabled there and every outcome must establish Q.
The clause can differ by conjunct. Indefinite stuttering cannot evade it. The fair
scheduler constructs a continuation from every reachable state. All changes of
every fairness clause must be genuine next steps. The proof covers every fair
behavior, including stutters, and requires defined atoms and fair actions. It
does not establish safety, deadlock freedom or any other property slot.

The untrusted writer uses the ordinary symbolic skeleton of the state type and
a start. No model name, reference answer or corpus list selects a rule. The
same search and replay budgets as the two-state sweep apply (90 seconds per
model, 240 per proof, 8000 MB per Lean process). An open request is inconclusive.

## Evidence

* `spock/specs/simple_allocator.spock`, `three_clients`, occurrence 6.0
  (`clients_will_return`). Spock reports success with 400 distinct states and
  nothing unchecked. The response proof uses six cells, 36 next jobs and 15
  fairness jobs, without listing reachable states.
* [Two independent signals](controls/pair.spock) exercise weak and strong
  fairness. Spock finds a violation and the kernel refuses the proof with no
  fairness, fairness for only one signal, or a disabled helper. A fair change
  missing from next also fails the kernel check.

The intended consumer is the experimental f0 temporal driver. Integration
requires accepting the source binding and proof form independently, with
the other model obligations discharged separately.
