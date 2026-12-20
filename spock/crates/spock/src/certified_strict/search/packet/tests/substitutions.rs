//! Adversarial custody checks with real additional Rust searches.
use super::*;
use spock_report::evidence::{Origin, SourceSite};

fn site(request: &Request) -> &SourceSite {
    let Origin::Setting { site, .. } = &request.key.origin else { panic!("not a setting") };
    site
}

fn inventory(c: &Captured, name: &str, changed: &[Request]) -> Result<()> {
    let mut packet = c.packet()?;
    packet.requests = changed;
    reject(c, name, serde_json::to_value(packet)?, "staged packet differs")
}

fn repeated(directory: &Path, file: &Path, body: &str) -> Result<()> {
    let body = body
        .replace("fn terminated(", "fn valid(self) -> Bool { self.x >= 0 }\n    fn terminated(")
        .replace("[State::no_lost_update]", "[State::valid, State::no_lost_update, State::valid]");
    fs::write(file, &body)?;
    let c = capture(directory, file, "two_procs")?;
    let p = c.packet()?;
    assert_eq!(p.name, "State::no_lost_update");
    assert_eq!(p.rows.len(), 5);
    let names: Vec<_> = p.requests.iter().map(|r| r.key.name.as_str()).collect();
    assert_eq!(names, ["State::valid", p.name, "State::valid"]);
    for (index, r) in p.requests.iter().enumerate() {
        assert_eq!(r.key.occurrence as usize, index);
        assert!(
            matches!(&r.key.origin, Origin::Setting { position, .. } if *position as usize == index)
        );
    }
    let original = p.requests;
    assert_eq!(site(&original[0]), site(&original[2]));
    inventory(&c, "missing last occurrence", &original[..2])?;
    let mut changed = original.to_vec();
    changed.swap(0, 1);
    // Even a renumbered permutation must fail against the original request list.
    for (index, r) in changed.iter_mut().enumerate() {
        r.key.occurrence = index as u32;
        if let Origin::Setting { position, .. } = &mut r.key.origin {
            *position = index as u32;
        }
    }
    inventory(&c, "renumbered permutation", &changed)?;
    let mut changed = original.to_vec();
    changed[2].key.origin = original[0].key.origin.clone();
    inventory(&c, "same declaration wrong list position", &changed)?;
    let mut changed = original.to_vec();
    let start = body.find("State::valid").context("missing written reference")?;
    changed[0].key.origin = Origin::Setting {
        position: 0,
        site: SourceSite {
            file: site(&original[0]).file.clone(),
            lo: u32::try_from(start)?,
            hi: u32::try_from(start + "State::valid".len())?,
        },
    };
    inventory(&c, "written request span substituted for declaration", &changed)?;

    // Preserve the entire Rust trace but introduce a generated range check.
    fs::write(file, body.replace("x: Int,", "x: 0..=2,"))?;
    let bounded = capture(directory, file, "two_procs")?;
    let other = bounded.packet()?;
    assert_eq!(other.name, p.name);
    assert_eq!(other.rows, p.rows);
    assert_ne!(other.graph, p.graph);
    let mut shifted = c.packet()?;
    shifted.graph = other.graph;
    reject(&c, "generated range graph", serde_json::to_value(shifted)?, "staged packet differs")?;
    reject(
        &c,
        "range substitution same trace",
        serde_json::to_value(other)?,
        "staged packet differs",
    )
}

fn imports(directory: &Path, file: &Path, body: &str) -> Result<()> {
    let root = file.parent().unwrap();
    let helper = "fn extra() -> Bool { true }\n";
    fs::write(file, format!("use helper::extra;\n{body}"))?;
    fs::write(root.join("helper.spock"), helper)?;
    let c = capture(directory, file, "one_proc")?;
    let input = &c.frozen.inputs;
    assert_eq!(input.edges.len(), 1);
    assert_eq!(input.edges[0][3], "helper.spock");
    assert_eq!(input.edges[0][4], "extra");
    fs::create_dir(root.join("helper"))?;
    fs::write(root.join("helper/extra.spock"), helper)?;
    for (name, contents) in &input.files {
        assert_eq!(&fs::read_to_string(root.join(name))?, contents);
    }
    let err = c.frozen.recheck().expect_err("accepted new module shadowing an item");
    assert!(err.to_string().contains("original inputs changed"), "{err}");
    println!("rejected changed import resolution without editing retained files");
    let other = capture(directory, file, "one_proc")?;
    assert_eq!(other.observed.cover, c.observed.cover);
    assert_eq!(other.frozen.inputs.edges[0][3], "helper/extra.spock");
    assert!(other.frozen.inputs.edges[0][4].is_null());
    let mut graph = c.packet()?;
    graph.requested.graph =
        digest(&json!([c.frozen.selection.entry, input.files, other.frozen.inputs.edges]))?;
    let mut packet = serde_json::to_value(graph)?;
    packet["observed"] = packet["requested"].clone();
    reject(&c, "resealed resolution edge", packet, "staged packet differs")?;
    reject(
        &c,
        "module for item same cover",
        serde_json::to_value(other.packet()?)?,
        "staged packet differs",
    )?;
    fs::write(root.join("helper/extra.spock"), format!("{helper}\n"))?;
    let err = other.frozen.recheck().expect_err("ignored imported bytes");
    assert!(err.to_string().contains("original inputs changed"), "{err}");
    println!("rejected changed imported bytes");
    Ok(())
}

pub(super) fn run(directory: &Path, source: &Path, one: &Captured, two: &Captured) -> Result<()> {
    let scratch = tempfile::tempdir()?;
    let file = scratch.path().canonicalize()?.join("main.spock");
    let body = fs::read_to_string(source)?;
    repeated(directory, &file, &body)?;
    imports(directory, &file, &body)?;
    let mut wrong_exit = two.output.clone();
    wrong_exit.status = one.output.status;
    let err = observe::observe(&two.frozen, &wrong_exit, &two.public).err().unwrap();
    assert!(err.to_string().contains("conflicting search exit"), "{err}");
    println!("rejected forged engine exit with intact streams");
    for index in 0..two.packet()?.rows.len() {
        let mut packet = two.packet()?;
        packet.rows.remove(index);
        reject(
            two,
            &format!("removed trace row {index}"),
            serde_json::to_value(packet)?,
            "staged trace differs",
        )?;
    }
    let mut reversed = two.packet()?;
    reversed.rows.reverse();
    reject(two, "reversed IR trace", serde_json::to_value(reversed)?, "staged trace differs")?;
    let mut changed = two.packet()?;
    changed.origin = None;
    reject(two, "absent witness origin", serde_json::to_value(changed)?, "staged packet differs")
}
