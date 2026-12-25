//! This crate's integration tests as one program, so a change links them once, not once a file.
//! Each file here is a module: `cargo test -p spock_engine --test it <file>::` runs one.
//! Files that test a feature or change the process's state stay programs of their own, listed
//! in Cargo.toml. `ci/test_it_modules.py` checks that every file is one or the other.

mod common;

mod any_arms;
mod assumptions;
mod backends;
mod bitvec;
mod branching;
mod build_limit;
mod calls;
mod coi_por_soundness;
mod constraints;
mod cover;
mod defined;
mod effects;
mod empty_init;
mod fair_reachability;
mod fairness_scope;
mod first_problem;
mod folds;
mod generics;
mod impl_scope;
mod initial;
mod layout;
mod literals;
mod liveness;
mod loops;
mod lost_update;
mod membership;
mod nat;
mod negated_guards;
mod nonvacuity;
mod owes;
mod past;
mod probability;
mod probe;
mod properties;
mod reads;
mod seen_growth;
mod seq_sum;
mod sets;
mod specs;
mod symmetry;
mod symmetry_verdict;
mod terminal;
mod trace;
mod trace_final_closure;
mod trace_logs;
mod traces;
mod traits;
mod types;
mod view;
