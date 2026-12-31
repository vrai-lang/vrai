//! Experimental fixed-model safety. Keep ordinary checking and grading
//! outside this dispatch, including when setup or validation fails.
use std::process::ExitCode;

#[derive(clap::Args)]
pub(crate) struct Args {
    #[arg(value_parser = clap::builder::NonEmptyStringValueParser::new())]
    entry: String,
    #[arg(long, value_parser = clap::builder::NonEmptyStringValueParser::new())]
    model: String,
    #[arg(long)]
    json: bool,
}

mod input;
mod output;
mod transport;

pub(crate) fn run(args: Args) -> ExitCode {
    let result = transport::run(&args.entry, &args.model);
    output::deliver(result, args.json, std::io::stdout().lock(), std::io::stderr().lock())
}

#[cfg(test)]
mod tests {
    use crate::{
        Cli,
        compiled::{output, transport},
    };
    use clap::Parser;
    use std::process::ExitCode;

    // Compile the real field declarations in sibling position. Substitute
    // only the two non-std field types so a missing crate or private type
    // cannot masquerade as a private field. No recursive Cargo invocation.
    #[test]
    fn validated_is_private_field_by_field_and_as_a_literal() {
        use std::{fs, process::Command};

        let source = include_str!("transport.rs");
        let start = source.find("pub(super) struct Validated {").unwrap();
        let declaration = &source[start..=start + source[start..].find('}').unwrap()];
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("privacy.rs");
        let probe = |body: &str, code: &str, field: &str| {
            let program = format!(
                "mod compiled {{
                    mod transport {{ type RawValue = str; pub(super) enum Finding {{}} {declaration} }}
                    mod output {{ use super::transport::Validated; {body} }}
                }}"
            );
            fs::write(&path, program).unwrap();
            let output = Command::new("rustc")
                .args([
                    "--edition=2024",
                    "--crate-type=lib",
                    "--emit=metadata",
                    "--error-format=json",
                ])
                .arg(&path)
                .arg("--out-dir")
                .arg(dir.path())
                .output()
                .unwrap();
            let stderr = String::from_utf8(output.stderr).unwrap();
            let found = stderr.lines().any(|line| {
                let Ok(d) = serde_json::from_str::<serde_json::Value>(line) else { return false };
                d["code"]["code"] == code
                    && d["message"].as_str().is_some_and(|m| {
                        m.contains("Validated") && m.contains(field) && m.contains("private")
                    })
            });
            assert!(!output.status.success() && found, "missing {code} for {field}: {stderr}");
        };
        for field in ["id", "model", "version", "checker", "raw", "result"] {
            let read = format!("fn read(v: &Validated) {{ let _ = &v.{field}; }}");
            probe(&read, "E0616", &format!("`{field}`"));
        }
        probe(
            "fn value<T>() -> T { loop {} }
             fn forge() -> Validated {
                Validated { id: value(), model: value(), version: value(),
                            checker: value(), raw: value(), result: value() }
             }",
            "E0451",
            "fields",
        );
    }

    #[cfg(target_os = "linux")]
    #[test]
    #[ignore = "requires B2's separately pinned Rust fixture next to the test executable"]
    fn checker_refusal_and_incomplete_filter_scope_never_deliver() {
        use std::{fs, path::Path};
        let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/compiled");
        let dir = tempfile::tempdir().unwrap();
        for (source, name) in [("imported", "refuse"), ("bounds", "bounds")] {
            fs::copy(
                fixtures.join(format!("language_coverage/{source}.spock")),
                dir.path().join(format!("{name}.spock")),
            )
            .unwrap();
        }
        // The B2 fixture reports only at_start. This model also requires in_cycle.
        let cuts = fs::read_to_string(fixtures.join("language_pairs/last/cuts.spock")).unwrap();
        fs::write(
            dir.path().join("pair.spock"),
            cuts.replace("[State::at_start]", "[State::at_start, State::in_cycle]"),
        )
        .unwrap();
        for (name, model, code, message) in [
            ("refuse.spock", "below_ok", 15, "refused (unsupported): fixture"),
            ("pair.spock", "state_cut_ok", 70, "checker transport failed: route mismatch: Length"),
        ] {
            for json in [true, false] {
                let (mut out, mut err) = (Vec::new(), Vec::new());
                let result = transport::run(dir.path().join(name).to_str().unwrap(), model);
                assert_eq!(output::deliver(result, json, &mut out, &mut err), ExitCode::from(code));
                assert!(out.is_empty());
                assert_eq!(String::from_utf8(err).unwrap(), format!("{message}\n"));
            }
        }
    }

    #[test]
    fn transport_failures_never_write_a_record() {
        use transport::Error;
        for json in [true, false] {
            for (failure, exit, diagnostic) in [
                (
                    Error::Unsupported("mixed duties".into()),
                    15,
                    "refused (unsupported): mixed duties",
                ),
                (Error::Source("unbound name".into()), 150, "invalid specification: unbound name"),
                (Error::Identity, 70, "checker identity mismatch"),
                (
                    Error::Setup("missing checker".into()),
                    70,
                    "checker setup failed: missing checker",
                ),
                (Error::Timeout, 70, "checker timeout"),
                (Error::Cleanup("late failure".into()), 70, "checker cleanup failed: late failure"),
                (
                    Error::Transport("invalid reply schema".into()),
                    70,
                    "checker transport failed: invalid reply schema",
                ),
                (
                    Error::Transport("line\nnext".into()),
                    70,
                    r"checker transport failed: line\nnext",
                ),
            ] {
                let (mut out, mut err) = (Vec::new(), Vec::new());
                assert_eq!(
                    output::deliver(Err(failure), json, &mut out, &mut err),
                    ExitCode::from(exit)
                );
                assert!(out.is_empty(), "unexpected verdict write for {diagnostic}");
                assert_eq!(String::from_utf8(err).unwrap(), format!("{diagnostic}\n"));
            }
        }
    }

    #[test]
    fn unsupported_before_launch_is_a_refusal_even_without_an_installed_checker() {
        let entry = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/compiled/language_coverage/draw.spock"
        );
        for json in [false, true] {
            let (mut out, mut err) = (Vec::new(), Vec::new());
            let result = transport::run(entry, "drawn_ok");
            assert_eq!(output::deliver(result, json, &mut out, &mut err), ExitCode::from(15));
            assert!(out.is_empty());
            assert_eq!(err, b"refused (unsupported): reserved probability (random choice)\n");
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    #[ignore = "requires B2's separately pinned Rust fixture next to the test executable"]
    fn both_scopes_and_outcomes_have_the_same_identity_labels_and_witness_on_both_channels() {
        use serde_json::{Value, json};
        const IMPORT: &str = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/compiled/language_coverage/imported.spock"
        );
        const CUTS: &str = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/compiled/language_pairs/last/cuts.spock"
        );
        const QUALIFICATION: &str = "Spock used a prebuilt checker for this fixed-model scope and generated no kernel proof to replay. This result relies on faithful source translation and decoding, accurate delivery, and the checker’s compiler, linker and runtime.";
        for (entry, model, version, verdict, exit, scope, trace) in [
            (IMPORT, "below_ok", 1, "safe", 0, json!("full"), vec![]),
            (IMPORT, "below_bad", 1, "violation", 1, json!("full"), vec![0, 2]),
            (
                CUTS,
                "state_cut_ok",
                2,
                "safe",
                0,
                json!({"kind":"full_constrained","filters":[{"key":"constraints","position":3,"method":"at_start"}]}),
                vec![],
            ),
            (
                CUTS,
                "step_cut_bad",
                2,
                "violation",
                1,
                json!({"kind":"full_constrained","filters":[{"key":"step_constraints","position":3,"method":"successor"}]}),
                vec![0, 1, 2],
            ),
        ] {
            let invoke = |json| {
                let (mut out, mut err) = (Vec::new(), Vec::new());
                let checked = transport::run(entry, model).unwrap();
                let reply = checked.reply().get().to_owned();
                assert_eq!(
                    output::deliver(Ok(checked), json, &mut out, &mut err),
                    ExitCode::from(exit)
                );
                assert!(err.is_empty());
                let result = String::from_utf8(out).unwrap();
                assert!(result.contains(&reply));
                result
            };
            let wire = invoke(true);
            assert_eq!(wire.lines().count(), 1);
            let record: Value = serde_json::from_str(&wire).unwrap();
            let c = &record["coverage"];
            let r = &record["reply"];
            let answer = &r["outcome"][format!("accepted_{verdict}")];
            assert_eq!(c["verdict"], verdict);
            assert_eq!(c["exit"], exit);
            assert_eq!(c["schema_version"], 1);
            assert_eq!(r["schema_version"], version);
            assert_eq!(c["model"], model);
            assert_eq!(c["request_id"].as_str().unwrap().len(), 64);
            for key in ["model", "request_id"] {
                assert_eq!(c[key], r[key]);
            }
            assert_eq!(c["trust"], QUALIFICATION);
            assert_eq!(c["experimental"], true, "missing experimental label");
            assert_eq!(c["unsigned"], true, "missing unsigned label");
            assert_eq!(c["build"]["version"], env!("CARGO_PKG_VERSION"));
            let revision = option_env!("VRAI_BUILD_REVISION").unwrap_or(env!("SPOCK_COMMIT"));
            assert_eq!(c["build"]["revision"], revision);
            assert_eq!(c["build"]["checker_sha256"], option_env!("VRAI_CHECKER_SHA256").unwrap());
            assert_eq!(c["scope"], answer["scope"]);
            assert_eq!(c["duties"], answer["duties"]);
            assert_eq!(c["duties"], json!(["step", ["invariant", 0], "deadlock"]));
            assert_eq!(c["scope"], scope);
            let text = invoke(false);
            for label in [
                "experimental=true unsigned=true",
                QUALIFICATION,
                verdict,
                model,
                env!("CARGO_PKG_VERSION"),
                revision,
                c["build"]["checker_sha256"].as_str().unwrap(),
                c["request_id"].as_str().unwrap(),
                &format!("exit {exit}"),
                &format!("coverage schema 1 reply schema {version}"),
                &format!("scope {scope}"),
                &format!("duties {}", c["duties"]),
            ] {
                assert!(text.contains(label), "missing label {label}");
            }
            let (context, last) = text.trim_end().rsplit_once('\n').unwrap();
            assert!(
                last.starts_with(&format!("compiled checker: {verdict} for {model} (exit {exit})"))
            );
            for required in [QUALIFICATION, "scope ", "checker SHA-256 ", "reply "] {
                assert!(context.contains(required), "verdict before {required}");
            }
            if exit == 1 {
                assert!(last.contains("slot 0,"));
                assert_eq!(answer["failure"], "false");
                assert_eq!(answer["slot"], 0);
                assert_eq!(
                    answer["trace"],
                    Value::Array(trace.iter().map(|n| json!({"k":0,"a":[n]})).collect())
                );
            } else {
                let states = if version == 1 { 2 } else { 1 };
                assert_eq!(answer["states"], states);
                assert!(text.contains(&format!("{states} states")));
            }
            let mut err = Vec::new();
            let mut full = [];
            assert_eq!(
                output::deliver(transport::run(entry, model), true, &mut full[..], &mut err),
                ExitCode::from(70)
            );
            assert_eq!(err, b"cannot write checker result\n");
        }
    }

    #[test]
    fn usage_cannot_select_a_second_route_or_supply_a_grade_or_pin() {
        for tail in [
            &[][..],
            &["-h"],
            &["--help"],
            &["--version"],
            &["--model", ""],
            &["--model", "m", "second.spock"],
            &["--model", "m", "--experimental-source-certificate"],
            &["--model", "m", "--experimental-expectation-grade"],
            &["--model", "m", "--ignore-expect"],
            &["--model", "m", "--checker-sha256", "abc"],
            &["--model", "m", "--checker", "other"],
            &["--model", "m", "--source-only"],
        ] {
            let argv = ["spock", "experimental-compiled", "entry.spock"]
                .into_iter()
                .chain(tail.iter().copied());
            let Err(error) = Cli::try_parse_from(argv) else { panic!("accepted {tail:?}") };
            assert_eq!(error.exit_code(), 2);
            assert!(error.use_stderr());
            assert!(!error.to_string().contains("\"coverage\""));
        }
    }
}
