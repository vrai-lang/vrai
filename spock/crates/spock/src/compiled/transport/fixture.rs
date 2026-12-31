//! Test-only ELF. Build separately in a disposable workspace. Its digest
//! is compiled into the test harness. Never part of the installed command.
use std::io::{Read, Write};
use std::process::ExitCode;

fn main() -> std::io::Result<ExitCode> {
    let mut header = [0; 4];
    let mut input = std::io::stdin().lock();
    input.read_exact(&mut header)?;
    let mut bytes = String::new();
    input.read_to_string(&mut bytes)?;
    assert_eq!(u32::from_be_bytes(header) as usize, bytes.len());
    assert!(std::env::vars().all(|(k, _)| k == "HOME"));
    assert!(std::fs::read_link("/proc/self/exe")?.to_string_lossy().contains("memfd:vrai-checker"));

    // Only the fixed, unescaped test model names and hex ID are needed.
    let field = |key: &str| {
        bytes.split_once(&format!("\"{key}\":\"")).unwrap().1.split('"').next().unwrap()
    };
    let id = field("request_id");
    let model = field("model");
    assert_eq!(id.len(), 64);
    let (version, scope, states, trace) = match model {
        "below_ok" => (1, r#""full""#, 2, ""),
        "below_bad" => (1, r#""full""#, 0, r#"[{"k":0,"a":[0]},{"k":0,"a":[2]}]"#),
        "state_cut_ok" => (
            2,
            r#"{"kind":"full_constrained","filters":[{"key":"constraints","position":3,"method":"at_start"}]}"#,
            1,
            "",
        ),
        "masked_deadlock" => (
            2,
            r#"{"kind":"full_constrained","filters":[{"key":"constraints","position":2,"method":"small"}]}"#,
            0,
            r#"[{"k":0,"a":[0]},{"k":0,"a":[1]},{"k":0,"a":[2]}]"#,
        ),
        "step_cut_bad" => (
            2,
            r#"{"kind":"full_constrained","filters":[{"key":"step_constraints","position":3,"method":"successor"}]}"#,
            0,
            r#"[{"k":0,"a":[0]},{"k":0,"a":[1]},{"k":0,"a":[2]}]"#,
        ),
        _ => panic!("unknown fixture"),
    };
    let labels = format!(r#""scope":{scope},"duties":["step",["invariant",0],"deadlock"]"#);
    let (answer, code) = if bytes.contains("/refuse.spock\"") {
        (r#""refused":{"kind":"unsupported","reason":"fixture"}"#.into(), 15)
    } else if model == "masked_deadlock" {
        (
            format!(
                r#""accepted_violation":{{{labels},"trace":{trace},"failure":"deadlock","slot":null}}"#
            ),
            1,
        )
    } else if states > 0 {
        (format!(r#""accepted_safe":{{{labels},"states":{states}}}"#), 0)
    } else {
        (
            format!(
                r#""accepted_violation":{{{labels},"trace":{trace},"failure":"false","slot":0}}"#
            ),
            1,
        )
    };
    let body = format!(
        r#"{{"schema_version":{version},"request_id":"{id}","model":"{model}","statement":"SourceStatementV11.Claim","outcome":{{{answer}}}}}"#
    );
    let mut out = std::io::stdout().lock();
    out.write_all(&(body.len() as u32).to_be_bytes())?;
    out.write_all(body.as_bytes())?;
    out.flush()?;
    if bytes.contains("/cleanup.spock\"") {
        let home = std::env::current_dir()?;
        std::fs::remove_dir(&home)?;
        std::fs::write(home, body)?;
    }
    if bytes.contains("/timeout.spock\"") {
        loop {
            std::thread::park();
        }
    }
    if bytes.contains("/noisy.spock\"") {
        eprintln!("late diagnostic");
    }
    if bytes.contains("/late.spock\"") {
        return Ok(ExitCode::from(9));
    }
    Ok(ExitCode::from(code))
}
