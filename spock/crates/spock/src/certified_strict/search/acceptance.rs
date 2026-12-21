//! Assemble source evidence only after an accepted process and complete custody checks.
use crate::certified_strict::search::{
    Captured,
    checker::{Answer, Claim},
    failure,
};
use crate::certified_strict::{engine_observations, text};
use anyhow::{Context, Result, anyhow, bail, ensure};
use serde_json::{Value, json};
use spock_engine::Outcome;
use spock_report::evidence::{
    CandidateClaim, CertificationCandidate, CertificationSetup, CertifiedScope, CheckerVerdict,
    ClaimResult, DeadlockCandidate, Digest, EngineObservation, ExecutionProfile, Expected,
    Mandatory, MandatoryResult, OmissionReason, Origin, RawExecution, RawViolation, RunIdentity,
    RunScope, StrictVerdict, ToolIdentity, UnknownReason, VerificationReport, accept,
    accept_deadlock, strict, wire::ReportRecord,
};

enum ClaimEvidence {
    Predicate(CandidateClaim),
    Deadlock { trace: Digest, receipt: Digest },
}

impl Captured {
    fn identity(&self) -> Result<RunIdentity> {
        let f = &self.frozen;
        let pin = |name: &str| {
            text(f.pins.get(name).context("missing installation pin")?.as_str()).map_err(failure)
        };
        Ok(RunIdentity {
            model: f.selection.model_key().map_err(failure)?,
            graph: self.observed.identity.graph.clone(),
            settings: self.observed.identity.settings.clone(),
            profile: ExecutionProfile::Standard,
            tools: ToolIdentity {
                spock: pin("spock")?,
                exporter: pin("surface_ast_dump")?,
                checker: Some(pin("checker")?),
            },
            certification: Some(CertificationSetup {
                toolchain: pin("build.txt")?,
                strategy: text(if self.scalar.is_some() {
                    "F0029 experimental B1 source closure or named replay (vrai.b1-source/1)"
                } else if matches!(self.observed.report.outcome, Outcome::Deadlock { .. }) {
                    "F0029 Rust search mandatory deadlock replay"
                } else {
                    "F0029 Rust search closure or named replay"
                }).map_err(failure)?,
                assumptions: [
                    text("Rust process observation and input custody").map_err(failure)?,
                    text("source parsing, export, decoding and quotation").map_err(failure)?,
                    text("source build, installed objects and Lean kernel")
                        .map_err(failure)?,
                    text(if self.scalar.is_some() {
                        "Lean stageRead% quoting packet.json twice against independent expected.json"
                    } else {
                        "Lean compiled rustCapture% reading rust-run.json via Json.parse, decode and ToExpr"
                    }).map_err(failure)?,
                    text(if self.scalar.is_some() {
                        "B1Provider kernel check and B1Emit rendering from the same proof object"
                    } else {
                        "Lean compiled #eval rendering of F0029.RustSearch.response into verified.json"
                    }).map_err(failure)?,
                    text("plain Surface checker and modeled engine priority").map_err(failure)?,
                ]
                .into_iter()
                .collect(),
            }),
            invocation: text(&f.run).map_err(failure)?,
        })
    }

    pub fn accepted(&self, reply: Claim, process: CheckerVerdict) -> Result<(u8, Value)> {
        ensure!(
            reply.contract
                == self
                    .scalar
                    .as_ref()
                    .map(|_| crate::certified_strict::search::b1::Issuer::Scalar),
            "wrong issuing contract"
        );
        let inventory = &self.frozen.inputs.inventory;
        let receipt = reply.input.clone();
        let exit = self.output.status.code().context("engine did not exit")?;
        let (claim, claims, mandatory) = match (&reply.result, &self.observed.report.outcome) {
            (Answer::Closure { entries }, Outcome::Ok) => {
                ensure!(
                    exit == 0
                        && *entries == self.observed.report.distinct
                        && *entries == u64::try_from(self.observed.cover.len())?,
                    "wrong closure count"
                );
                let covered = inventory.requests().iter().map(|r| r.key.clone()).collect();
                let (claims, mandatory) =
                    engine_observations(inventory, &self.public, exit).map_err(failure)?;
                (
                    ClaimEvidence::Predicate(CandidateClaim::Safe {
                        covered,
                        obligations: *entries,
                        receipt,
                    }),
                    claims,
                    mandatory,
                )
            }
            (
                Answer::Invariant { name, occurrence, slot, trace_states },
                Outcome::InvariantViolated { name: actual, trace },
            ) => {
                // B1 fixes the prefix independently of the returned slot. The
                // older checker proves its own layout under its original schema.
                let request = inventory
                    .requests()
                    .get(usize::try_from(*occurrence)?)
                    .context("unrequested occurrence")?;
                let key = &request.key;
                let location = if let Some(scalar) = &self.scalar {
                    scalar.matches_site(
                        inventory.requests().iter().map(|r| &r.key.name),
                        actual,
                        *occurrence,
                        *slot,
                    )?
                } else {
                    matches!(slot.checked_sub(*occurrence), Some(0 | 1))
                };
                ensure!(
                    exit == 12
                        && name == actual
                        && key.name.qualified() == Some(name.as_str())
                        && *trace_states == trace.len()
                        && key.occurrence == *occurrence
                        && matches!(&key.origin, Origin::Setting { position, .. } if position == occurrence)
                        && location,
                    "replay does not identify this request and trace"
                );
                let claim = CandidateClaim::Violation {
                    key: key.clone(),
                    origin: key.model.clone(),
                    trace: self.trace_digest()?,
                    receipt,
                };
                let reported = text(name).map_err(failure)?;
                let stopped = || EngineObservation::unchecked(OmissionReason::StoppedAtFailure);
                let claims = inventory
                    .requests()
                    .iter()
                    .map(|r| {
                        let engine = if r.key == *key {
                            EngineObservation::reported_violation(RawViolation {
                                exit,
                                reported: reported.clone(),
                            })
                        } else {
                            stopped()
                        };
                        ClaimResult::new(r.key.clone(), vec![], engine, None)
                    })
                    .collect();
                let mandatory = inventory
                    .mandatory()
                    .iter()
                    .map(|m| MandatoryResult {
                        obligation: *m,
                        engine: if *m == Mandatory::Initialization {
                            EngineObservation::established()
                        } else {
                            stopped()
                        },
                        lean: None,
                    })
                    .collect();
                (ClaimEvidence::Predicate(claim), claims, mandatory)
            }
            (Answer::Deadlock { trace_states }, Outcome::Deadlock { trace }) => {
                ensure!(
                    exit == 11
                        && !trace.is_empty()
                        && *trace_states == trace.len()
                        && self.observed.cover.is_empty(),
                    "wrong mandatory replay trace"
                );
                ensure!(self.permits_deadlock_replay(), "unapproved mandatory replay");
                let trace = self.trace_digest()?;
                let stopped = || EngineObservation::unchecked(OmissionReason::StoppedAtFailure);
                let claims = inventory
                    .requests()
                    .iter()
                    .map(|r| ClaimResult::new(r.key.clone(), vec![], stopped(), None))
                    .collect();
                let mandatory = inventory
                    .mandatory()
                    .iter()
                    .map(|m| MandatoryResult {
                        obligation: *m,
                        engine: match m {
                            Mandatory::Initialization => EngineObservation::established(),
                            Mandatory::Deadlock => {
                                EngineObservation::unknown(UnknownReason::UnvalidatedDeadlock {
                                    trace: trace.clone(),
                                })
                            }
                            _ => stopped(),
                        },
                        lean: None,
                    })
                    .collect();
                (ClaimEvidence::Deadlock { trace, receipt }, claims, mandatory)
            }
            _ => bail!("checked conclusion contradicts the engine"),
        };
        ensure!(self.check_order(&reply.input)?, crate::certified_strict::order::UNSUPPORTED);
        let identity = self.identity()?;
        let scope = CertifiedScope::SourceModel;
        let expected = Expected { identity: &identity, inventory, scope };
        let certification = match claim {
            ClaimEvidence::Predicate(claim) => accept(
                CertificationCandidate { identity: identity.clone(), scope, claim },
                process,
                &expected,
            ),
            ClaimEvidence::Deadlock { trace, receipt } => accept_deadlock(
                DeadlockCandidate {
                    identity: identity.clone(),
                    origin: identity.model.clone(),
                    trace,
                    receipt,
                },
                process,
                &expected,
            ),
        }
        .map_err(|e| anyhow!("source claim rejected: {e:?}"))?;
        let report = VerificationReport::assemble(
            identity,
            inventory.clone(),
            RunScope::Model,
            RawExecution { exit: Some(exit), cached: false },
            claims,
            mandatory,
            certification,
        )
        .map_err(|e| anyhow!("source report rejected: {e:?}"))?;
        let verdict = strict(Ok(&report), scope);
        let name = match verdict {
            StrictVerdict::Certified => "certified",
            StrictVerdict::CertifiedViolation => "certified_violation",
            other => bail!("source verdict withheld: {other:?}"),
        };
        let code = u8::try_from(verdict.exit_code())?;
        Ok((
            code,
            json!({
                "exit": code, "verdict": name,
                "evidence": ReportRecord::of(&report), "claim": reply, "error": null,
                "engine": {"exit": exit, "report": self.public},
            }),
        ))
    }
}
