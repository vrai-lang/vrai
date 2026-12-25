# Phase 3 field boundary (#557)

Run the parent directory's `phase3 out lane lean dump` recipe with the same
arguments as `probe`. It adds three checks to the reviewed pilot at
`6899026f9`. The reviewed reader and proofs are unchanged.

* The scalar control requests `x ≥ 0` with separate candidate `x = 0`.
  The automatic tactic proves safety.
* Adding only `y : Bool`, set to false in both record writes, produces
  `pair.spock`. Source loading succeeds with fields [x, y].
* The unchanged corpus model `spock/specs/two_phase_handshake.spock`,
  selection `mc`, loads with fields [p, c, x].

Both multi-field inputs return none at the singleton pattern in
`F0Fragment.lean:71`. The candidate is applied only after extraction
(lines 94–98). The scalar candidate therefore never reaches obligation
generation. It does not express the handshake's bit invariant.

The experiment stops before reasoning about actions or predicates. A future
extension would need to relate a multi-field record to symbolic variables
and preserve field order in the source equations. The current `row` in
`F0Input.lean:7` and record reader in `F0Fragment.lean:29–32` each represent
only one field. Neither refusal establishes a violation or safety result.
