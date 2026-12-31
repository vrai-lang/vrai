//! Statement checks for the six plain and filtered roots. The recipe replays
//! proofs separately: equality of these records cannot attest a proof body.
use crate::records::{Component, Name, Records};
use crate::{Comparison, Inventory, compare};

const ROOTS: [(&str, &str); 6] = [
    ("CheckBytes", "checkBytes_sound"),
    ("CheckFilteredBytes", "checkFilteredBytes_sound"),
    ("Route", "Routing.route_sound"),
    ("CheckFilteredBytes", "filteredResult_of_ok"),
    ("CheckConstrained", "checkConstrained_sound"),
    ("CheckConstrained", "checkConstrained_exclusive"),
];

fn name(s: &str) -> Name {
    s.split('.').map(|s| Component::Text(s.into())).collect()
}

fn compiled(s: &str) -> Name {
    name(&format!("F0.V11.Compiled.{s}"))
}

pub fn require_roots(inventory: &Inventory) -> Result<(), String> {
    if inventory.version != 1 || inventory.roots.len() != ROOTS.len() {
        return Err("expected six roots in inventory v1".into());
    }
    for (module, theorem) in ROOTS {
        let (m, t) = (name(module), compiled(theorem));
        if !inventory.roots.iter().any(|r| r.module == m && r.theorem == t) {
            return Err(format!("missing exact theorem {module}: {theorem}"));
        }
    }
    Ok(())
}

/// Only use with a pinned baseline. Report the first changed declaration
/// together with its dependency path, even for a change below the root type.
pub fn statements(baseline: &str, inventory: &str, candidate: &str) -> Result<Comparison, String> {
    let inventory: Inventory = serde_json::from_str(inventory).map_err(|e| e.to_string())?;
    require_roots(&inventory)?;
    compare(&Records::parse(baseline)?, &inventory, &Records::parse(candidate)?)
}
