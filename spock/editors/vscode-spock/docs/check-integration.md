# Running the checker from VS Code

**Spock: Check model** is experimental and off by default. Set
`spock.experimental.check` and point `spock.server.path` at a binary built with
`experimental-diagnostics`. Save the entry and imports before checking. The command
runs the local checker on the active file, even with a saved cloud default.
Set `spock.experimental.checkModel` to select one model. Otherwise the command
checks every model in the file.

## What the editor accepts

The extension runs the executable directly in the entry's directory, disables
the cache and requests JSON reports and a fresh diagnostics file in a private
temporary directory. It removes the directory after the run. See the
[publication contract](../../../docs/rfds/RFD0021-unified-suites-and-proof-progress.md#experimental-diagnostics-publication-559).

1. Read the final complete receipt from this process's stderr. Require a published
   outcome, the requested destination and the actual process exit. Reject a
   signal, cancellation, timeout or missing receipt. Older binaries that lack
   the receipt cannot supply findings.
2. Verify the entire artifact, including line endings and count. Bind each
   report in order to its exact stdout line, spec, model, raw outcome and status.
   Check each finding's invocation and report index, evidence digest and
   pointer to the final recorded state (or outcome for an empty trace).
   The extension keeps integers exact through parsing.
3. Check each loaded file against its digest and rebuild the sorted source graph
   digest. Resolve names under the enclosing `spec` root or the entry directory.
   Reject changed sources and dirty or mismatched open buffers. An imported
   invariant's `claim.declaration` points into its own module. For a local
   invariant, use `span`. Require the full qualifier to match the module path
   (`pkg::lib::State::ok` belongs to `pkg/lib.spock`). Reject a claimed location
   when its module cannot be verified. Check the owner, member and selected
   bytes before converting UTF-8 byte offsets to VS Code's UTF-16 positions.
4. Publish results together. Each checked entry owns its diagnostics collection,
   separate from other entries and the language server. Editing an entry or
   import clears dependent diagnostics and trace navigation. Saving reruns
   affected checks. After cleanup, the extension watches each source path
   and any symlink target, then compares every file with its verified bytes.
   Watchers cover closed imports even without an open workspace folder.
   A create, change or delete event cancels verification or clears the
   published result. Replacing or clearing the result releases its watchers.
   A superseded run cannot reinstall older findings.

## Reading results

An expected invariant violation can exit zero. It still has a counterexample,
shown as information. An unexpected violation is an error. The checker may also
report unsupported categories, unfinished checks or execution errors without
findings. Only a verified successful report with no unchecked claims gives a
clean engine result. This does not certify a model.

**Show Counterexample States**, **Next** and **Previous** display recorded
actions, arguments, values and changed fields. Only the failing state links to
the verified declaration. Before following the link, the extension compares
the target's SHA-256 with the verified snapshot and checks the reopened
document text. A mismatch clears the result even if a filesystem notification
has yet to arrive. The trace supplies no source location for actions.

## Acceptance

The repository recipe `just diagnostics-vscode` runs the Node tests and launches
isolated Extension Hosts with and without a workspace folder. Set `SPOCK` to the
absolute path of a diagnostics-enabled executable and `CODE` to the VS Code
executable if needed. The host checks an imported invariant beside a local
namesake, rejects stale markers and navigation after a repair during cleanup,
follows a current trace, repairs the import and breaks it again. The standalone
test also repairs a closed import after publication and changes a linked
target immediately before navigation. The language server and an independent diagnostic on the import retain their
own findings. The manual `tree-sitter` workflow builds the publisher and runs this test under Xvfb.
