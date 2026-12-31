//! One F0031 delivery boundary. There is no public record constructor or
//! independent exit selector. Only the finalized transport can supply a result.
use crate::compiled::transport::{Error, Outcome, Validated};
use serde::Serialize;
use serde_json::{Value, value::RawValue};
use std::{io::Write, process::ExitCode};

const TRUST: &str = "Spock used a prebuilt checker for this fixed-model scope and generated no kernel proof to replay. This result relies on faithful source translation and decoding, accurate delivery, and the checker’s compiler, linker and runtime.";

#[derive(Serialize)]
struct Build<'a> {
    version: &'static str,
    revision: &'static str,
    checker_sha256: &'a str,
}

// The coverage record travels inside the result, never through a second
// writer. Consumers must require the matching process exit as well.
#[derive(Serialize)]
struct Coverage<'a> {
    build: Build<'a>,
    experimental: bool,
    unsigned: bool,
    trust: &'static str,
    schema_version: u8,
    request_id: &'a str,
    model: &'a str,
    scope: &'a Value,
    duties: &'a [Value],
    verdict: &'static str,
    exit: u8,
}

#[derive(Serialize)]
struct Report<'a> {
    coverage: Coverage<'a>,
    // RawValue keeps large numerators and denominators exact.
    reply: &'a RawValue,
}

fn diagnostic(err: &mut impl Write, code: u8, reason: &str) -> ExitCode {
    // Never forward child output as a second record or terminal control.
    if writeln!(err, "{}", reason.escape_debug()).and_then(|()| err.flush()).is_err() {
        return ExitCode::from(70);
    }
    ExitCode::from(code)
}

pub(super) fn deliver(
    result: Result<Validated, Error>,
    json: bool,
    mut out: impl Write,
    mut err: impl Write,
) -> ExitCode {
    let checked = match result {
        Ok(value) => value,
        Err(error) => {
            let (code, message) = match error {
                Error::Unsupported(reason) => (15, format!("refused (unsupported): {reason}")),
                Error::Identity => (70, "checker identity mismatch".to_owned()),
                Error::Timeout => (70, "checker timeout".to_owned()),
                Error::Setup(reason) => (70, format!("checker setup failed: {reason}")),
                Error::Transport(reason) => (70, format!("checker transport failed: {reason}")),
                Error::Cleanup(reason) => (70, format!("checker cleanup failed: {reason}")),
                Error::Source(reason) => (150, format!("invalid specification: {reason}")),
            };
            return diagnostic(&mut err, code, &message);
        }
    };
    let (verdict, exit, detail) = match checked.outcome() {
        Outcome::Safe { states } => ("safe", 0, format!("{states} states")),
        Outcome::Violation { failure, slot, trace } => {
            let location = slot.map(|n| format!(", slot {n}")).unwrap_or_default();
            ("violation", 1, format!("{failure}{location}, {} trace states", trace.len()))
        }
        Outcome::Refused { kind, reason } => {
            return diagnostic(&mut err, 15, &format!("refused ({kind}): {reason}"));
        }
    };
    let (Some(scope), Some(duties)) = (checked.scope(), checked.duties()) else {
        return diagnostic(&mut err, 70, "missing scope or duties");
    };
    let coverage = Coverage {
        build: Build {
            version: env!("CARGO_PKG_VERSION"),
            revision: option_env!("VRAI_BUILD_REVISION").unwrap_or(env!("SPOCK_COMMIT")),
            checker_sha256: checked.checker_sha256(),
        },
        experimental: true,
        unsigned: true,
        trust: TRUST,
        // The coverage format is independent of the v1/v2 reply envelope.
        schema_version: 1,
        request_id: checked.request_id(),
        model: checked.model(),
        scope,
        duties,
        verdict,
        exit,
    };
    let report = Report { coverage, reply: checked.reply() };
    let record = if json {
        serde_json::to_string(&report)
    } else {
        report.text(checked.schema_version(), &detail)
    };
    let Ok(mut record) = record else {
        return diagnostic(&mut err, 70, "cannot encode checker result");
    };
    record.push('\n');
    if out.write_all(record.as_bytes()).and_then(|()| out.flush()).is_err() {
        return diagnostic(&mut err, 70, "cannot write checker result");
    }
    ExitCode::from(report.coverage.exit)
}

impl Report<'_> {
    fn text(&self, wire_version: u8, detail: &str) -> serde_json::Result<String> {
        let c = &self.coverage;
        Ok(format!(
            "experimental={} unsigned={}\n\
             scope {}\nduties {}\n\
             Spock {} ({}) checker SHA-256 {}\ncoverage schema {} reply schema {wire_version} request {}\n{}\nreply {}\n\
             compiled checker: {} for {} (exit {}) {detail}",
            c.experimental,
            c.unsigned,
            c.scope,
            serde_json::to_string(c.duties)?,
            c.build.version,
            c.build.revision,
            c.build.checker_sha256,
            c.schema_version,
            c.request_id,
            c.trust,
            self.reply.get(),
            c.verdict,
            c.model.escape_debug(),
            c.exit,
        ))
    }
}
