# Production correspondence for generated record proofs

## Checkpoints 1 to 4

The first input is the sealed `lockage` export from the
[independent variation](f0029-record-generator.md#independent-variation-first-sealed-run).
The input SHA-256 is `e82112ec9e5979ea8a87b7a33c1b5c94619ebfa12139aa4027efe1feecef7312`.
The original host receipt stays read-only. The `stage` recipe in the
generator justfile takes the retained check directory and a fresh family
directory. Rebuild the structural leaves through `DriverUniversal` there.
The [realized justfile](../../formal/experimental/f0029/realized/justfile)
then stages the family, generator and shared module paths in a fresh
directory. Its `leaf` recipe emits each direct guarded invocation.

1. The structural proof and production request agreement recompiled on
   this input, including the original two-boat anchor. Neither implies
   successful production translation.
2. Unchanged `FamilyTemplate`, `ReceiptPattern` and `ReceiptGenerated`
   passed in sequence with cached shared dependencies. The eight printed
   axiom reports used only `propext`, `Classical.choice` and `Quot.sound`.
   The largest leaf peak was 1311.9 MiB. The production run at size two
   proposes data. The kernel checks the template comparison and
   `Generated.correspondence` proves `OutcomesAgree` for every positive
   size, covering ordered initial states, successors with multiplicity,
   predicate evaluations, faults and the deadlock policy.
3. The remaining premise of `Generated.production` is
   `∃ t, Tr.accept (graphAt n) request.2 = .ok t ∧ t.meaning.model = candidate n`.
   A successful anchor run alone cannot supply this premise.
4. The table identifies which derivations can come from the source
   and which dependencies must be removed from the old production path.

| Stage | Existing proof inputs | Plan for the resized graph |
| --- | --- | --- |
| Declarations | `FamilyPasses` computes the schema and ordered method headers | Apply the existing compositional declaration rules to arbitrary labels. |
| Bodies and effects | `FamilyDispatcher`, `FamilyInit`, `FamilyActions` follow the selected syntax with checker introduction rules | Elaborate their derivations against this export. Use `FamilyChecked` to join segments in source order, check pending work and recursion. |
| Recording | `FamilyRoute` and `FamilyAnnotations` replay the same program | Extract type and resolution notes and the selected behavior from the successful checker state. |
| Translation | Existing examples supply hand-written typed terms, branch indices and scoped names | Infer terms from applications of the production translation rules at the recorded sites. Check the resulting actions and ordered requests against the candidate. |
| Endpoint | `FamilyComponents` through `FamilyFrontend` use the translated pieces | Reuse the plain-model assembly, prove successful acceptance and model equality, then apply `Generated.production`. |

The first three stages can be tested without supplying expected core
terms. The typed translation derivations remain to be generated.
