//! Injected only in the hosted test copy of the frozen Rust source tree.
use crate::certified_strict::search::packet::tests::capture;
use anyhow::{Result, ensure};
use spock_ir::Value as Row;
use std::{fs, path::PathBuf, time::Instant};

#[test]
#[ignore = "only in the hosted B0 probe"]
fn rotation_capture() -> Result<()> {
    let install = PathBuf::from(std::env::var("VRAI_B3_INSTALL")?);
    let root = PathBuf::from(std::env::var("VRAI_SCALE_WORK")?);
    let now = Instant::now();
    let c = capture(&install, &root.join("rotation.spock"), "rotation")?;
    ensure!(c.output.status.success() && c.observed.cover.len() == 625, "wrong cover");
    for (t, row) in c.observed.cover.iter().enumerate() {
        let mut fields = Vec::new();
        for width in [3, 13, 16] {
            fields.extend((0..width).map(|i| Row::Bool(i == t % width)));
        }
        fields.push(Row::Bool(t != 0));
        assert_eq!(row, &Row::Struct(c.frozen.inputs.program.state, fields), "step {t}");
    }
    let stage = c.stage()?;
    let hash = stage.check(&c)?;
    ensure!(c.check_order(&hash)?, "ineligible executed IR");
    c.frozen.recheck()?;
    ensure!(stage.check(&c)? == hash, "stale packet");
    let packet = root.join("rust-run.json");
    ensure!(!packet.exists(), "stale capture");
    fs::write(packet, &stage.bytes)?;
    println!("ROTATION 625 {} {} {}", now.elapsed().as_millis(), hash.as_str(), c.frozen.run);
    Ok(())
}

#[test]
#[ignore = "only in the hosted B0 probe"]
fn rotation_capture_control() -> Result<()> {
    let install = PathBuf::from(std::env::var("VRAI_B3_INSTALL")?);
    let root = PathBuf::from(std::env::var("VRAI_SCALE_WORK")?).join("control");
    let source = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/b0_safe.spock");
    let now = Instant::now();
    let c = capture(&install, &source, "b0_safe")?;
    ensure!(c.output.status.success() && c.observed.cover.len() == 2, "wrong control cover");
    let stage = c.stage()?;
    let hash = stage.check(&c)?;
    ensure!(c.check_order(&hash)?, "ineligible control");
    c.frozen.recheck()?;
    ensure!(stage.check(&c)? == hash, "stale control");
    fs::create_dir(&root)?;
    fs::write(root.join("rust-run.json"), &stage.bytes)?;
    println!("ROTATION 2 {} {} {}", now.elapsed().as_millis(), hash.as_str(), c.frozen.run);
    Ok(())
}
