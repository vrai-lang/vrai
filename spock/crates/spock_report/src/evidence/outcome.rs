//! Typed outcomes for graduated finite certification (#582, docs/research/outcome-contract.md).
//!
//! Exhaustion, load failure and refusal share exit 15 but never share a status, and each
//! carries typed fields instead of diagnostic text. A stop has no verification phase, so a
//! failed, killed or stale verifier can only be an [`EvidenceError`] (exit 150).

use serde::{Deserialize, Serialize};

use crate::evidence::{
    EXIT_CERTIFIED, EXIT_INCOMPLETE, EXIT_VIOLATION, EvidenceError, RequestInventory, RequestKey,
    Resolution, Text,
};

/// The typed status of one invocation's conclusion.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    Safe,
    Violation,
    RequiredViolation,
    Unsupported,
    LoadFailure,
    Inconclusive,
}

impl Status {
    pub fn exit_code(self) -> i32 {
        match self {
            Status::Safe => EXIT_CERTIFIED,
            Status::Violation | Status::RequiredViolation => EXIT_VIOLATION,
            Status::Unsupported | Status::LoadFailure | Status::Inconclusive => EXIT_INCOMPLETE,
        }
    }

    /// Only a decisive conclusion is sent to the verifier, so only it can hold a receipt.
    pub fn carries_receipt(self) -> bool {
        matches!(self, Status::Safe | Status::Violation | Status::RequiredViolation)
    }
}

/// Why the model did not load, in load order: constants, assumptions, then initialization.
/// Assumption indices are zero based, repeats included.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum LoadFailure {
    ConstantFault { key: Text },
    AssumptionFault { index: u32 },
    AssumptionRejected { index: u32 },
    // Empty struct variants, so that `deny_unknown_fields` refuses stray fields.
    InitFault {},
    NoInitialState {},
}

impl LoadFailure {
    /// A one-line description for claim rows. Never parsed back.
    pub fn detail(&self) -> Text {
        Text(match self {
            LoadFailure::ConstantFault { key } => format!("constant fault in {}", key.as_str()),
            LoadFailure::AssumptionFault { index } => format!("assumption {index} faulted"),
            LoadFailure::AssumptionRejected { index } => format!("assumption {index} is false"),
            LoadFailure::InitFault {} => "initialization fault".to_owned(),
            LoadFailure::NoInitialState {} => "no initial state".to_owned(),
        })
    }
}

/// Where a cooperative stop happened. There is deliberately no verification phase.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Phase {
    Translation,
    Search,
}

/// Which frontier hit the state cap.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Stage {
    Initial,
    Successor,
}

/// A typed resource stop, with the effective limit and the observed use where available.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "resource", rename_all = "snake_case", deny_unknown_fields)]
pub enum Exhaustion {
    States {
        phase: Phase,
        stage: Stage,
        limit: u64,
        observed: u64,
    },
    Depth {
        phase: Phase,
        limit: u64,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        observed: Option<u64>,
    },
    Memory {
        phase: Phase,
        limit_bytes: u64,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        observed_bytes: Option<u64>,
    },
    /// The cooperative finite-only deadline. Its only producer is the search, which
    /// always reports the elapsed time, so the report reader requires both.
    Time {
        phase: Phase,
        limit_ms: u64,
        observed_ms: u64,
    },
}

/// Why a supported goal stayed open.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Stop {
    Exhausted(Exhaustion),
    /// A proof leaf ended with unsolved goals. Never produced by finite-only mode.
    OpenGoal {},
}

/// Whether the invocation runs graduated finite-only mode or an experimental strategy.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    FiniteOnly,
    Experimental,
}

/// The limits the CLI itself committed in the settings digest. `None` means not limited.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EffectiveLimits {
    pub states: Option<u64>,
    pub depth: Option<u64>,
    pub memory_bytes: Option<u64>,
    pub wall_ms: Option<u64>,
}

fn malformed<T>(detail: &str) -> Result<T, EvidenceError> {
    Err(EvidenceError::Malformed(detail.to_owned()))
}

fn bound(effective: Option<u64>, reported: u64, resource: &str) -> Result<(), EvidenceError> {
    match effective {
        None => malformed(&format!("{resource} stop without an effective {resource} limit")),
        Some(limit) if limit != reported => {
            malformed(&format!("{resource} stop disagrees with the effective limit"))
        }
        Some(_) => Ok(()),
    }
}

impl Exhaustion {
    /// The exhausted resource's wire name.
    pub fn resource(&self) -> Text {
        Text(
            match self {
                Exhaustion::States { .. } => "states",
                Exhaustion::Depth { .. } => "depth",
                Exhaustion::Memory { .. } => "memory",
                Exhaustion::Time { .. } => "time",
            }
            .to_owned(),
        )
    }

    /// Check the stop against the CLI's own limits. A disagreement is malformed evidence,
    /// never an inconclusive result.
    pub fn validate(&self, limits: &EffectiveLimits) -> Result<(), EvidenceError> {
        match *self {
            Exhaustion::States { phase, limit, observed, .. } => {
                if phase != Phase::Search {
                    return malformed("state stop outside search");
                }
                bound(limits.states, limit, "state")?;
                if observed != limit {
                    return malformed("state stop admitted a count other than its limit");
                }
            }
            Exhaustion::Depth { phase, limit, observed } => {
                if phase != Phase::Translation {
                    return malformed("depth stop outside translation");
                }
                bound(limits.depth, limit, "depth")?;
                if observed.is_some_and(|n| n <= limit) {
                    return malformed("depth stop within its limit");
                }
            }
            Exhaustion::Memory { limit_bytes, observed_bytes, .. } => {
                bound(limits.memory_bytes, limit_bytes, "memory")?;
                if observed_bytes.is_some_and(|n| n < limit_bytes) {
                    return malformed("memory stop below its limit");
                }
            }
            Exhaustion::Time { phase, limit_ms, observed_ms } => {
                if phase != Phase::Search {
                    return malformed("time stop outside search");
                }
                bound(limits.wall_ms, limit_ms, "time")?;
                if observed_ms < limit_ms {
                    return malformed("time stop before its limit");
                }
            }
        }
        Ok(())
    }
}

impl Stop {
    pub fn validate(&self, limits: &EffectiveLimits, mode: Mode) -> Result<(), EvidenceError> {
        match self {
            Stop::Exhausted(exhaustion) => exhaustion.validate(limits),
            Stop::OpenGoal {} if mode == Mode::FiniteOnly => {
                malformed("open goal in finite-only mode")
            }
            Stop::OpenGoal {} => Ok(()),
        }
    }
}

/// The three exit-15 conclusions. None holds a receipt.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case", deny_unknown_fields)]
pub enum Incomplete {
    Unsupported { reason: Text, affected: Vec<RequestKey> },
    LoadFailure { failure: LoadFailure },
    Inconclusive { obligation: Text, stop: Stop },
}

impl Incomplete {
    pub fn status(&self) -> Status {
        match self {
            Incomplete::Unsupported { .. } => Status::Unsupported,
            Incomplete::LoadFailure { .. } => Status::LoadFailure,
            Incomplete::Inconclusive { .. } => Status::Inconclusive,
        }
    }

    pub fn exit_code(&self) -> i32 {
        self.status().exit_code()
    }

    pub fn validate(&self, limits: &EffectiveLimits, mode: Mode) -> Result<(), EvidenceError> {
        match self {
            Incomplete::Inconclusive { stop, .. } => stop.validate(limits, mode),
            Incomplete::Unsupported { .. } | Incomplete::LoadFailure { .. } => Ok(()),
        }
    }

    /// Validate, then apply the summary precedence: the first unresolved request prevails
    /// over a load failure and over a stop, and a refusal is kept as it is. Validation comes
    /// first, so a malformed stop stays malformed evidence and is never hidden by a refusal.
    pub fn summarize(
        self,
        inventory: &RequestInventory,
        limits: &EffectiveLimits,
        mode: Mode,
    ) -> Result<Incomplete, EvidenceError> {
        self.validate(limits, mode)?;
        if matches!(self, Incomplete::Unsupported { .. }) {
            return Ok(self);
        }
        Ok(inventory
            .requests()
            .iter()
            .find_map(|request| match &request.resolution {
                Resolution::Unresolved { reason } => Some(Incomplete::Unsupported {
                    reason: reason.clone(),
                    affected: vec![request.key.clone()],
                }),
                Resolution::Resolved => None,
            })
            .unwrap_or(self))
    }
}
