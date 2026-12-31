use vrai_audit::{Change, Comparison, Difference, Inventory, Root, compare, records};

#[path = "../src/replay.rs"]
mod replay;

use records::{Component, Name};
use replay::{require_roots, statements};

fn name(path: &str) -> Name {
    path.split('.').map(|s| Component::Text(s.into())).collect()
}

fn selection() -> Inventory {
    let mut roots = Vec::new();
    for (module, theorem) in [
        ("Route", "Routing.route_sound"),
        ("CheckBytes", "checkBytes_sound"),
        ("CheckFilteredBytes", "filteredResult_of_ok"),
        ("CheckConstrained", "checkConstrained_exclusive"),
        ("CheckConstrained", "checkConstrained_sound"),
        ("CheckFilteredBytes", "checkFilteredBytes_sound"),
    ] {
        roots.push(Root {
            module: name(module),
            theorem: name(&format!("F0.V11.Compiled.{theorem}")),
        });
    }
    Inventory { version: 1, roots }
}

#[test]
fn exact_inventory_even_for_quoted_components_and_permutations() {
    let mut inv = selection();
    require_roots(&inv).unwrap();
    inv.roots[0].theorem = vec![Component::Text("F0.V11.Compiled.Routing.route_sound".into())];
    assert!(require_roots(&inv).is_err());
    inv = selection();
    inv.roots[1].module = name("CheckFilteredBytes");
    assert!(require_roots(&inv).is_err());
    inv.roots[1] = inv.roots[0].clone();
    assert!(require_roots(&inv).is_err());
    inv.roots.pop();
    assert!(require_roots(&inv).is_err());
}

/// Real exports only. Exercise a dependency change that keeps the root type
/// text unchanged, as well as a proof-only edit of that same inventory.
#[test]
#[ignore = "requires the release_roots controls recipe"]
fn replay_real_exports() {
    let dir = std::path::PathBuf::from(std::env::var_os("A4_DIR").unwrap());
    let read = |file: &str| std::fs::read_to_string(dir.join(file)).unwrap();
    let inventory = read("base/inventory");
    let baseline = read("base/records");
    let proof = statements(&baseline, &inventory, &read("proof/records")).unwrap();
    assert_eq!(proof.first, None);
    assert!(proof.unreachable_changes.is_empty());
    let weak = statements(&baseline, &inventory, &read("weaker/records")).unwrap();
    println!("weakened FaithfulExport: {:?}", weak.first);
    assert_eq!(
        weak.first,
        Some(Difference::Declaration {
            path: vec![
                name("F0.V11.Compiled.checkBytes_sound"),
                name("F0.V11.Compiled.FaithfulExport")
            ],
            change: Change::Definition,
        })
    );
}
