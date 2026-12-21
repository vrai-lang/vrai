# F0029 private B1 single-input provider

This is the Lean side of the isolated #602 search experiment at Block 12.
The consumer is the private strict parent. Neither module performs
dispatch, changes an installation, signs a statement or writes a receipt.

## One attempt

The parent retains a single search, the independently reconstructed
invocation, the exact packet bytes and their SHA-256. In a fresh private
directory it supplies three files.

| Input | Meaning |
|---|---|
| `packet.json` | Full UTF-8 search packet using the unfrozen /3 format |
| `expected.json` | Exact parent `CertifiedRun.Identity` object independent of the packet |
| `input` | SHA-256 of the retained packet as lowercase hex without a newline |

1. Compile the fixed `B1Provider.lean` with only the isolated scalar
   library. Each `stageRead%` reopens all inputs and quotes the entire
   stage, including the unnormalized packet string. The existing /3
   reader checks the shape, fixed issuer and proposal. The first
   confirmation recomputes components by kernel reduction. The second
   stage must equal the first, and `b1_ordinary` proves ordinary
   acceptance of its own graph and invocation. `Kernel.establish` and
   `Verified.verdict` close the two-read gate and its source conclusion.
2. Only after successful process exit, import that fresh object in
   `B1Emit.lean`. This phase audits the actual verdict proof and reads no
   new input. It returns `checked.packet` from the second quote and
   `proposal.json` with the /3 claim schema, fixed contract, input digest,
   run, model and complete typed result. An error ends the attempt.

The parent must pin both leaves and the library, isolate the fresh object,
check both process exits and compare the echoed bytes, input digest,
reply digest, assigned provider and full reply to the same retained run.
The kernel checks equality and the typed source result. It does not
prove the external hash computation, authenticity of the parent inputs,
quotation, compiler process or filesystem custody. The fixed template
can fail closed on proof or resource limits.

## Provider checks

A single-process prototype could execute an output command after an
unrelated proof error. Separating compilation from rendering prevents
that leak. A deliberately false equality appended after both quotations
and the verdict now fails compilation with no object or output. A forced
failure in the ordinary proof does too. Adding only trailing whitespace
between reads passes the individual parser checks and fails kernel
equality. Coherently replacing both run identifiers while keeping the
independent pin fails strict observation.

The first local smoke checks used previously saved test envelopes only
to exercise both reply shapes. They establish no fresh search result.
The provider imports the reusable reader, kernel and ordinary tactic.
It has no example dependency, model list or expected verdict.
