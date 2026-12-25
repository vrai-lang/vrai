# Where an automatic proof comes from

A proof may be counted as an automatic general proof only if two things hold, both shown by one clean hosted run:

- **Origin**: the proposer of [`auto/`](../auto/README.md) made it in that run, from the requested source and its imports, and
  nothing else was read. No hint, certificate, table of models or directory came from outside.
- **Form**: the audit of the form says that the proof is general and not a list of states.

Whether a proof is true is for Lean to decide, and nothing here touches that. This directory writes a record of the origin and
can only withhold. **It counts nothing, gives no credit and changes no ledger.**

```
just hosted <branch> "record:PATH.spock::model record:..." [full-sha]
```

A run of `record:` takes nothing else. `auto:` stays the word for development: it runs the same proposer and leaves no record, and
`verify.py` refuses every run that has such an item.

## What a job does

1. `record.py` takes up to 12 requests. It has no option for a hint, a certificate, a directory or a library. The tools (the
   library, the proposer's native programs and `surface_ast_dump`) are built from the checkout, with receipts off and under
   `strace`, and sealed with one digest.
2. Each request runs alone, one after the other, in a new directory and with a trace of its own. `make.py` dumps the graph of the
   source, calls the proposer, seals its files with a digest, asks Lean what the root claims, and writes `origin.json`.
3. After the last request, `verify.py` runs once for each record, in a process of its own. It finds again what can be found again:
   the commit and that the checkout is clean, the graph, the policy, the digest of the tools and of the proof, the trace, the
   claim, the ordinary audit and the form. A record that holds is copied to `verified.json`.

`records.tsv` has a line for each request: `verified`, or `withheld` and why. The job is green if every request has its line, so
a green job says nothing about a proof.

## The record

| Field | What it has to be |
|---|---|
| `commit`, `run_id`, `run_attempt` | those of the job that verifies |
| `receipts` | `off` |
| `entry`, `model` | the request, which the run has to have asked for |
| `graph_sha256` | the digest of the source with all its imports, as in `census/files.tsv` |
| `policy_sha256` | the digest of the files that decide what the proposer does |
| `outcome` | `safe` |
| `scope`, `constraints` | `full` and empty. Both are read from the type of the root, because the proposer calls a proof full that assumes a constraint |
| `pinned` | `no` |
| `audit_passed` | `true` |
| `form_general` | `true`. It is `null` on a commit without the audit of the form (#731), and then nothing is verified |
| `proof_sha256` | the digest of all files that the proposer left |

A field that is missing, unknown, there twice or of another type withholds the record. So does a claim of a kind that
`Claimed.lean` does not follow, such as a ranking.

## The trace

`opened.py` has a list of what may be opened, for every process and for native programs too. For a request that is its own
directory, the tools of the job, Lean, Python, the system, the code of the route, and the source with its imports. A hint, a
table of models, or a file of another request is not on the list. Other names for a file from elsewhere and connections are
refused as well, since a log of opened files does not show what is read through them. So is a path from the working directory in a
call that gives a name, starts a program or changes the directory, because the log does not say which directory that is. The one
exception is a new name in the same directory, which is how Lean writes a file. What is read through an `io_uring` is not in the
log either, so `strace` tells every process that the kernel has none. A request may write only in its own directory, or a later
one could read what it left. A log that is missing, cut, or does not follow every process to its end is refused.

One file on the list needs a reason: `census/files.tsv`. `prove.py` reads it when it is loaded, to hold its own targets to it. It has
names and digests of sources and no hint.

## Several requests in one job

A job builds once, because a build for each of 294 models would take about 17 hours of runners. The origin is no weaker for it:
no process of a request can open the directory of another without the trace showing it, the tools have to have the same digest
after all requests as before the first, and all records are verified after the last request, so a later request that changed
an earlier proof is found. `controls.py` puts an earlier proof in the place of a later one, and has a native program read an
earlier certificate.

## What whoever counts must require

The record is made by the job that it is about, so a file `verified.json` alone proves nothing: anybody can write one. A ledger
that counts has to ask, for each proof:

1. The commit is on `main`. On a branch the code of this directory can be anything.
2. GitHub itself says, through its API, that `run_id` and `run_attempt` are of `f0-proofs.yml` at `commit`, and that the attempt
   succeeded. The artifact is downloaded from that run and not taken from anywhere else.
3. All of the items of the run were `record:`, and `records.tsv` of the same artifact says `verified` for the request.
4. `graph_sha256` is what `census/files.tsv` has for `entry` at the commit, and the census has the model.
5. All counted proofs have the same `policy_sha256`. A number that joins several policies is another number.
6. Every request of the denominator has a line, and those that are withheld count as not proved.

Nothing here does that yet.

## What it does not show

- That the policy is not made for the models that it is measured on. A rule can be added because of one model, and the record
  says only which policy ran. Blind models answer that ([`auto/`](../auto/README.md)).
- That the source has no help in it. Whoever writes a source can write an invariant that is easy to prove.
- That the form is general beyond what the audit of the form can tell.
- That the code of the route does not set out to deceive. The trace is for mistakes and for programs that read more than they say.
  It does not follow, for example, messages over a socket that was never connected. The code is reviewed when it goes to `main`.
- That Lean, Rust, the packages of Cargo, the runner and `strace` are what they should be. They are pinned or come from GitHub.

## Commands

`just record TOOLS OUT LEAN record:PATH.spock::model ...` and `just controls` need Linux and `strace`, and belong on a hosted
runner: `just hosted <branch> origin` in the directory above runs the controls. `just test` reads made-up logs and runs anywhere.
