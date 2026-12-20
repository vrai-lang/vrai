//! Hosted #553 benchmark. Export only the ordinary collector's private stage.
//! No packet reader, replacement validator, or issuance path.
use crate::certified_strict::search::packet::tests::capture;
use anyhow::{Result, ensure};
use std::{fs, path::PathBuf, time::Instant};

#[test]
#[ignore = "only in the isolated hosted cover benchmark"]
fn scale_captures() -> Result<()> {
    // The ordinary custody suite selects its entire module with --include-ignored.
    let Some(root) = std::env::var_os("VRAI_SCALE_WORK") else { return Ok(()) };
    let install = PathBuf::from(std::env::var("VRAI_B3_INSTALL")?);
    let root = PathBuf::from(root);
    for size in [100, 625, 1000, 2500, 5000, 10000] {
        let dir = root.join(size.to_string());
        let started = Instant::now();
        let c = capture(&install, &dir.join("ring.spock"), "cycle")?;
        ensure!(c.output.status.success() && c.observed.cover.len() == size, "wrong cover");
        let stage = c.stage()?;
        let hash = stage.check(&c)?;
        ensure!(c.check_order(&hash)?, "ineligible executed IR");
        c.frozen.recheck()?;
        ensure!(stage.check(&c)? == hash, "stale packet");
        let packet = dir.join("rust-run.json");
        ensure!(!packet.exists(), "stale capture");
        fs::write(packet, &stage.bytes)?;
        println!(
            "CAPTURE {size} {} {} {}",
            started.elapsed().as_millis(),
            hash.as_str(),
            c.frozen.run
        );
    }
    Ok(())
}
