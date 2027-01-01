//! Compare real checker traces to ordinary Spock on the same source.
//! The fixture keeps the transition fixed while varying the observed type.
use crate::{Checker, Snapshot, step};
use anyhow::{Context, Result, ensure};
use std::{env, fs, path::Path, process::Command};

const MAX: &str = "18446744073709551615";
const TAG: &str = "784637716923335095451116813990880096724179879938690296490";

fn fixture(ty: &str, init: &str) -> String {
    format!(
        r#"
struct State {{ n: Int, data: {ty} }}
impl State {{
    action init() -> State {{ State {{ n: 0, data: {init} }} }}
    action jump(self) -> State {{ State {{ ..self, n: 2 - self.n }} }}
    fn low(self) -> Bool {{ self.n < 2 }}
    fn two(self) -> Bool {{ self.n == 2 }}
    fn avoids() -> Temporal {{ !eventually(State::two) }}
    fn unit(self, after: State) -> Bool {{ after.n == 1 - self.n }}
}}
model base {{ init = State::init; next = State::jump; }}
model safety {{ ..base; invariants = [State::low]; }}
model time {{ ..base; properties = [State::avoids]; }}
model steps {{ ..base; step_properties = [State::unit]; }}
model projected {{ ..time; expect = property(State::avoids); }}
"#
    )
}

fn composition(ty: &str, init: &str) -> String {
    include_str!("../../tests/fixtures/compiled/language_pairs/last/handler.spock")
        .replace("last: Int }", &format!("last: Int, data: {ty} }}"))
        .replace("last: 0 }", &format!("last: 0, data: {init} }}"))
}

fn compare(
    checker: &Checker,
    file: &str,
    model: &str,
    version: u8,
    ty: &str,
    token: &str,
) -> Result<()> {
    let stock = Command::new("perl")
        .args(["-e", "alarm 30; exec @ARGV or die $!"])
        .arg(env::var("TRACE_STOCK")?)
        .args([
            "check",
            file,
            "--model",
            model,
            "--local",
            "--no-config",
            "--no-cache",
            "--workers",
            "1",
            "--max-distinct",
            "10000",
            "--ignore-expect",
            "--json",
        ])
        .output()?;
    let (exit, kind, name) = match version {
        1 => (12, "invariant", "State::low"),
        3 => (13, "property", "State::avoids"),
        4 => (13, "step_property", "State::unit"),
        5 => (12, "invariant", "State::small"),
        _ => anyhow::bail!("wrong version"),
    };
    ensure!(
        stock.status.code() == Some(exit),
        "ordinary {model} {:?} {} {}",
        stock.status.code(),
        String::from_utf8_lossy(&stock.stdout),
        String::from_utf8_lossy(&stock.stderr)
    );
    let report: serde_json::Value = serde_json::from_slice(&stock.stdout)?;
    ensure!(
        report["model"] == model
            && report["outcome"]["kind"] == kind
            && report["outcome"]["name"] == name,
        "ordinary diagnosis {report}"
    );
    println!("ordinary {model} {exit} {}", report["outcome"]);
    let snapshot = Snapshot::read(file, model)?;
    let call;
    let (request, frame) = if !snapshot.program.model.step_properties.is_empty() {
        call = Some(step::Call::bind(snapshot)?);
        let c = call.as_ref().context("step call")?;
        (c.request()?, c.frame()?)
    } else {
        call = None;
        let r = snapshot.request(file, model)?;
        let wire = snapshot.frame(&r)?;
        (r, wire)
    };
    ensure!(request.schema_version == version, "route v{}", request.schema_version);
    let answer = checker.run(frame, request.limits.timeout_ms)?;
    let body = std::str::from_utf8(&answer.body)?;
    ensure!(answer.status == 1, "native {} {body}", answer.status);
    ensure!(body.contains(token), "wire lacks {token} in {body}");
    println!("native v{version} exit 1 {model} wire {token}");
    let check = |bytes| {
        let d = crate::Delivery { status: 1, body: bytes };
        if let Some(c) = &call { d.check_step(c) } else { d.check(&request) }
    };
    let checked = check(answer.body.clone())?;
    let text = checked.json()?;
    ensure!(text.contains(token), "lost {token}: {text}");
    println!("PASS v{version} {model} exact {token}");
    // Start from the complete original payload. A JSON DOM would round
    // rational tags before a mutation could test the decoder.
    let reject = |old: &str, new: &str, why: &str| -> Result<()> {
        // Mutate only the trace, never digits in the request digest.
        let offset = body
            .find(match version {
                1 | 4 => "\"trace\"",
                3 => "\"path\"",
                5 => "\"predicateFalse\"",
                _ => anyhow::bail!("wrong version"),
            })
            .context("missing trace")?;
        let (prefix, trace) = body.split_at(offset);
        let changed = format!("{prefix}{}", trace.replacen(old, new, 1));
        ensure!(changed != body, "missing mutation target {old}");
        let err = check(changed.into_bytes()).err().context("accepted mutation")?;
        ensure!(format!("{err:#}").contains(why), "wanted {why}, got {err:#}");
        println!("REFUSED v{version} {model} {old} -> {new} {err:#}");
        Ok(())
    };
    let typed = |reason: &'static str| if version == 3 { "State" } else { reason };
    let changed = match version {
        1 => "foreign trace start",
        3 => "LateStart",
        4 => "foreign start",
        5 => "unconfirmed invariant",
        _ => anyhow::bail!("wrong version"),
    };
    match token {
        MAX => {
            reject(MAX, "18446744073709551614", changed)?;
            reject(MAX, "true", typed("machine integer"))?;
            reject(MAX, "18446744073709551616", typed("machine integer range"))?;
            if ty == "u64" {
                reject(
                    &format!(",{MAX}"),
                    "",
                    match version {
                        3 => "State",
                        5 => "state fields",
                        _ => "wrong trace arity",
                    },
                )?;
            }
        }
        TAG => reject(
            TAG,
            "784637716923335095451116813990880096724179879938690296491",
            if version == 5 { "InvalidRational" } else { typed("wrong rational tag") },
        )?,
        "128406" => {
            reject(token, "128407", changed)?;
            reject(token, "55296", typed("UnicodeScalar"))?;
        }
        "-1065353217" => {
            reject(token, "-1065353216", changed)?;
            reject(token, "2147483648", typed("FloatKey"))?;
        }
        "32256" => reject(token, "32257", typed("FloatKey"))?,
        _ => {}
    }
    Ok(())
}

#[test]
#[ignore = "requires NATIVE, NATIVE_SHA256 and TRACE_STOCK"]
fn typed_counterexamples() -> Result<()> {
    let checker = Checker::pin(Path::new(&env::var("NATIVE")?), &env::var("NATIVE_SHA256")?)?;
    let dir = tempfile::tempdir()?;
    let path = dir.path().join("values.spock");
    let file = path.to_str().context("fixture path")?;
    let mut errors = Vec::new();
    for (ty, init, token) in [
        ("u64", "18446744073709551615u64", MAX),
        ("Seq<u64>", "[0u64, 18446744073709551615u64]", MAX),
        ("Seq<i8>", "[-127i8, 127i8]", "-127"),
        ("f8", "448.0f8", "126"),
        ("f64", "-1.0f64", "-4607182418800017409"),
        ("Seq<Char>", "['é', '🖖']", "128406"),
        ("String", r#""é🖖""#, "128406"),
        ("f32", "-1.0f32", "-1065353217"),
        ("Seq<f16>", "[0.0f16, f16::nan()]", "32256"),
        ("Char", "'🖖'", "128406"),
        ("Seq<String>", r#"["", "é🖖"]"#, "128406"),
        ("Rational", "Rational::new(-1, 3)", TAG),
        ("Seq<Rational>", "[Rational::new(-1, 3)]", TAG),
    ] {
        fs::write(file, fixture(ty, init))?;
        for (model, version) in
            [("safety", 1), ("time", 3), ("projected", 3), ("steps", 4), ("binding_bad", 5)]
        {
            if version == 5 {
                fs::write(file, composition(ty, init))?;
            }
            if let Err(e) = compare(&checker, file, model, version, ty, token) {
                eprintln!("FAIL v{version} {ty} {model} {e:#}");
                errors.push(format!("{ty}/{model}"));
            }
        }
    }
    ensure!(errors.is_empty(), "failed {errors:?}");
    Ok(())
}
