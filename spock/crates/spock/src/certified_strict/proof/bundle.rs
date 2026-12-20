//! Trusted installation next to the CLI, independent of the user's source root.
//! Only the verifier subprocess can provide the bytes passed to assess.
use crate::certified_strict::proof::{deadline, decode_error};
use crate::certified_strict::{
    Failure, Local, Selection, fail, malformed, sha256, text, tool_directory,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use spock_report::evidence::{
    Digest, EvidenceError, ToolIdentity,
    outcome::{Exhaustion, Phase, Stop},
    proof_only::Conclusion,
};
use std::{
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    time::Instant,
};

#[derive(Debug, PartialEq)]
pub(super) struct Bundle {
    directory: PathBuf,
    pub(super) tools: ToolIdentity,
    pub(super) surface: Value,
}

#[derive(Clone, Copy, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub(super) enum Stage {
    Initial,
    Successor,
}

impl Stage {
    pub(super) fn typed(self) -> spock_report::evidence::outcome::Stage {
        use spock_report::evidence::outcome::Stage as Typed;
        match self {
            Stage::Initial => Typed::Initial,
            Stage::Successor => Typed::Successor,
        }
    }
}

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Cap {
    pub(super) stage: Stage,
    pub(super) limit: u64,
    pub(super) admitted: u64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Proposal {
    pub(super) conclusion: Conclusion,
    pub(super) artifact: Value,
    pub(super) cap: Option<Cap>,
    pub(super) peak_bytes: u64,
}

/// Whether a typed stop and the attempt's cap describe the same stop. Only a states stop
/// in the search has a cap, and it must carry the cap's stage, limit and admitted count.
pub(super) fn stop_matches_cap(conclusion: &Conclusion, cap: Option<Cap>) -> bool {
    let Conclusion::Inconclusive { stop: Some(stop), .. } = conclusion else {
        return true;
    };
    let typed = match stop {
        Stop::Exhausted(Exhaustion::States { phase: Phase::Search, stage, limit, observed }) => {
            Some((*stage, *limit, *observed))
        }
        _ => None,
    };
    typed == cap.map(|cap| (cap.stage.typed(), cap.limit, cap.admitted))
}

pub(super) fn io_error(e: std::io::Error) -> Failure {
    Failure { error: EvidenceError::Missing, detail: e.to_string() }
}

fn digest(file: &Path) -> Result<Digest, Failure> {
    if !file.is_file() {
        return malformed(format!("missing or nonregular tool: {}", file.display()));
    }
    sha256(
        &std::fs::read(file)
            .or_else(|e| fail(EvidenceError::Missing, format!("{}: {e}", file.display())))?,
    )
}

fn invoke(
    directory: &Path,
    phase: &str,
    input: &[u8],
    end: Option<Instant>,
) -> Result<Output, Failure> {
    let mut driver = Command::new(directory.join("python"));
    driver.args(["-I", "-B", "driver.py", phase]).current_dir(directory).env_remove("LEAN_PATH");
    let output = if let Some(end) = end {
        deadline::output(&mut driver, input, end)?
    } else {
        let mut child = driver
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(io_error)?;
        let write = match child.stdin.take() {
            Some(mut pipe) => pipe.write_all(input).map_err(io_error),
            None => malformed("no stdin for proof process"),
        };
        let output = child.wait_with_output().map_err(io_error)?;
        write?;
        output
    };
    if !output.status.success() {
        return fail(
            EvidenceError::ToolFailure { exit: output.status.code() },
            format!("{phase}: {}", String::from_utf8_lossy(&output.stderr)),
        );
    }
    Ok(output)
}

impl Bundle {
    pub(super) fn load(
        selection: &Selection,
        local: &Local,
        end: Option<Instant>,
    ) -> Result<Self, Failure> {
        let (directory, exporter, exporter_pin, driver, python, spock) =
            deadline::read(end, || {
                let directory = tool_directory()?.join("proof-only");
                let exporter = directory.join("surface_ast_dump");
                let exporter_pin = digest(&exporter)?;
                let driver = digest(&directory.join("driver.py"))?;
                let python = digest(&directory.join("python"))?;
                let spock = digest(&std::env::current_exe().map_err(io_error)?)?;
                Ok((directory, exporter, exporter_pin, driver, python, spock))
            })?;
        let pins: Digest = serde_json::from_slice(&invoke(&directory, "pins", &[], end)?.stdout)
            .map_err(decode_error)?;
        let checker = sha256(&serde_json::to_vec(&(driver, python, pins)).map_err(decode_error)?)?;
        let tools = ToolIdentity {
            spock: text(spock.as_str())?,
            exporter: text(exporter_pin.as_str())?,
            checker: Some(text(checker.as_str())?),
        };
        let mut command = Command::new(exporter);
        command.current_dir(&selection.root).env("VRAI_CAPTURE", "1").arg(&selection.entry);
        let export = if let Some(end) = end {
            deadline::output(&mut command, &[], end)?
        } else {
            command.output().map_err(io_error)?
        };
        if !export.status.success() {
            return fail(
                EvidenceError::ToolFailure { exit: export.status.code() },
                "Surface export",
            );
        }
        let surface: Value = serde_json::from_slice(&export.stdout).map_err(decode_error)?;
        let Some(files) = surface["files"].as_array() else {
            return malformed("missing export files");
        };
        let paths = files
            .iter()
            .filter_map(|f| f["path"].as_str())
            .collect::<std::collections::BTreeSet<_>>();
        if surface["entry"] != selection.entry
            || surface["lowered"].get(&selection.model) != Some(&Value::Null)
            || paths.len() != files.len()
            || !paths.into_iter().eq(local.files.keys().map(String::as_str))
        {
            return malformed("Surface export and selected model disagree");
        }
        Ok(Self { directory, tools, surface })
    }

    pub(super) fn propose(
        &self,
        request: &Value,
        witness: Option<&str>,
        end: Option<Instant>,
    ) -> Result<Proposal, Failure> {
        let input = serde_json::to_vec(&json!({"request":request,"witness":witness}))
            .map_err(decode_error)?;
        serde_json::from_slice(&invoke(&self.directory, "propose", &input, end)?.stdout)
            .map_err(decode_error)
    }

    pub(super) fn verify(&self, packet: &[u8], end: Option<Instant>) -> Result<Output, Failure> {
        invoke(&self.directory, "verify", packet, end)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use spock_report::evidence::{Text, outcome::Stage as Typed};

    fn obligation() -> Text {
        serde_json::from_value(json!("stopped")).unwrap()
    }

    fn states(stage: Typed, limit: u64, observed: u64) -> Conclusion {
        Conclusion::Inconclusive {
            obligation: obligation(),
            stop: Some(Stop::Exhausted(Exhaustion::States {
                phase: Phase::Search,
                stage,
                limit,
                observed,
            })),
        }
    }

    fn cap(stage: Stage, limit: u64) -> Option<Cap> {
        Some(Cap { stage, limit, admitted: limit })
    }

    #[test]
    fn a_states_stop_matches_only_its_own_cap() {
        assert!(stop_matches_cap(&states(Typed::Successor, 1, 1), cap(Stage::Successor, 1)));
        assert!(stop_matches_cap(&states(Typed::Initial, 1, 1), cap(Stage::Initial, 1)));
        // A flipped stage, a different limit, or no cap at all.
        assert!(!stop_matches_cap(&states(Typed::Initial, 1, 1), cap(Stage::Successor, 1)));
        assert!(!stop_matches_cap(&states(Typed::Successor, 2, 2), cap(Stage::Successor, 1)));
        assert!(!stop_matches_cap(&states(Typed::Successor, 1, 1), None));
    }

    #[test]
    fn only_a_states_stop_has_a_cap() {
        let time = Conclusion::Inconclusive {
            obligation: obligation(),
            stop: Some(Stop::Exhausted(Exhaustion::Time {
                phase: Phase::Search,
                limit_ms: 5,
                observed_ms: 6,
            })),
        };
        assert!(stop_matches_cap(&time, None));
        assert!(!stop_matches_cap(&time, cap(Stage::Successor, 1)));
        // Untyped experimental stops are compared elsewhere.
        let untyped = Conclusion::Inconclusive { obligation: obligation(), stop: None };
        assert!(stop_matches_cap(&untyped, cap(Stage::Successor, 1)));
    }
}
