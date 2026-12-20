# Independent source closure for the 625-state effects models (#553)

## Inputs and trust boundary (CP1–3)

This experiment checks the two original corpus graphs under the source
semantics at `b087e4eef`. Admission is under separate review. These are
neither installed effects receipts nor claims of correspondence with Rust.
No substitution theorem, production checker, lowering or search certificate
enters the proof.

The merge has scaling `ee5f061bf` as its first parent and the effects
pilot as its second. `formal/experimental/chunks/effects.rev` selects that
second parent. Staging reads its exact source modules from Git in a fresh
directory. This requires the merged history locally. It keeps the installed
B3 source pins and checker on the reviewed scaling baseline. The original
import firewall and its self-tests run before compilation. The only external
input tool is `surface_ast_dump`. Each corpus file must match the merged
source, and the canonical export must reproduce the corresponding
`source_graph%` definition byte for byte. The two definitions are extracted
without importing the admission fixtures. As in the earlier pilot, the
theorems are about the decoded graphs. Export and decoding identify the
input, and are outside the kernel proof.

Use `just experimental-effects-inputs RUNNER EXPORTER OUT` in
`formal/experimental/chunks` with absolute paths to the fleet lane runner,
exporter and a fresh output directory under `/private/tmp`. Lean is stock
4.37.0, one guarded process at a time. The exporter used here had SHA-256
`7bf50b2076c23b486ae1d55edbebd0102d64389804ef8d6ec73949e9b63160eb`.

| Model | SHA-256 of canonical graph |
| --- | --- |
| `two_counters.m` | `2eae0e01ea7900c77bc51c38cab9bd8029610a1a4835ca668d0f720bdc6f8f0a` |
| `init_order.m` | `5d0e3b8206bdc7c0bf52ebaf37ccdb440059dbbc1e27d9b11b337db9c15181ab` |

`SemChunks` and `ChunkPlan` are unchanged from `7e5c25050`.
`check_eq` splits off the starts, and `parts` splits the remaining
conjunction without narrowing the successor cover. The original
`diagnose` still evaluates step faults and predicates. Bounded keys now
contribute to the generated check. For each graph the kernel proved that
loading gives exactly the singleton all-zero start, with the two cells
keyed by 0 and 1, the only slot is generated, that slot holds at the
start, and diagnosis is clean. All four printed axiom sets contained only
`propext`, `Classical.choice` and `Quot.sound`.

Executable preflight found identical counts for both models. Each had
625 rows, 3,750 raw step candidates, 3,125 edges after per-state
deduplication and 2,484 edges crossing the 79 blocks proposed at budget
112. The raw count excludes the one start. Each of the 625 generated
checks held and executable `checkSafe` returned true. This probe is not
imported by the proofs. The 16 sequential runner calls including this
probe took 38.9 s of summed process wall time, peaking at 636 MiB RSS.
These are development measurements, with changing host load.
