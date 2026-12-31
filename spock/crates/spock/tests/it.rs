//! This crate's integration tests as one program, so a change links them once, not once a file.
//! Each file here is a module: `cargo test -p spock-cli --test it <file>::` runs one.
//! Files that test a feature or change the process's state stay programs of their own, listed
//! in Cargo.toml. `ci/test_it_modules.py` checks that every file is one or the other.

mod arms;
mod bitvec;
mod branching;
mod check_suite;
mod cloud;
mod config;
mod contracts;
mod daemon_trace_mcp;
mod ddmin_conformance;
mod derived;
mod diagnostics_cli;
mod discovery;
mod docs_workflows;
mod empty_init;
mod fair_past;
mod fmt;
mod generate;
mod generics;
mod golden;
mod history_case_export;
mod init_nonempty;
mod json_streams;
mod lint;
mod lsp;
mod mesh;
mod probability;
mod project_workflow;
mod proof_progress;
mod prove;
mod pure_traits;
mod reach;
mod replay;
mod rfd0019;
mod skill;
mod suites;
mod test_cmd;
mod trace;
mod trace_drive;
mod trace_ewd998;
mod trace_golden;
mod trace_log;
mod trace_logs;
mod trace_ops;
mod trace_session;
mod trace_strict;
mod trace_unchecked;
mod traits;
mod types_cmd;
mod walk;
mod walk_goals;
