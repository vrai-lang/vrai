//! Experimental F0031 statement comparison. Even equality here is silent
//! about proofs, objects, source provenance and the origin of the inputs.

pub mod records;
pub mod release_policy;
pub mod stage;

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use serde::{Deserialize, Serialize};

use crate::records::{Name, Payload, Records};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Root {
    pub module: Name,
    pub theorem: Name,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Inventory {
    pub version: u32,
    pub roots: Vec<Root>,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Change {
    Missing,
    Module,
    Universes,
    Safety,
    Type,
    Definition,
    Opaque,
    Recursor,
    Payload,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "record", rename_all = "snake_case")]
pub enum Difference {
    Version { expected: [u32; 3], actual: [u32; 3] },
    Declaration { path: Vec<Name>, change: Change },
    Module { name: Name },
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Comparison {
    pub first: Option<Difference>,
    pub unreachable_changes: Vec<Name>,
}

// Start exclusively from the inventory and baseline. Until the first difference
// all outgoing edges are identical, so the retained path also reaches the
// differing (possibly missing) declaration in the candidate.
pub fn compare(
    baseline: &Records,
    inventory: &Inventory,
    candidate: &Records,
) -> Result<Comparison, String> {
    if inventory.version != 1 || inventory.roots.is_empty() {
        return Err("expected inventory version 1 with at least one root".into());
    }
    let mut parents = BTreeMap::new();
    let mut queue = VecDeque::new();
    for root in &inventory.roots {
        let name = &root.theorem;
        let Some(decl) = baseline.declarations.get(name) else {
            return Err(format!("missing baseline root {name:?}"));
        };
        if decl.module != root.module || decl.payload != Payload::Theorem {
            return Err(format!("expected baseline theorem {name:?} in {:?}", root.module));
        }
        if parents.insert(name, None).is_some() {
            return Err(format!("duplicate inventory root {name:?}"));
        }
        queue.push_back(name);
    }

    let mut first = (baseline.version != candidate.version)
        .then_some(Difference::Version { expected: baseline.version, actual: candidate.version });
    while let Some(name) = queue.pop_front() {
        let Some(decl) = baseline.declarations.get(name) else {
            return Err(format!("missing baseline dependency {name:?}"));
        };
        for dep in &decl.dependencies {
            if let std::collections::btree_map::Entry::Vacant(entry) = parents.entry(dep) {
                entry.insert(Some(name));
                queue.push_back(dep);
            }
        }
        if first.is_some() {
            continue;
        }
        let change = match candidate.declarations.get(name) {
            None => Change::Missing,
            Some(actual) if decl.module != actual.module => Change::Module,
            Some(actual) if decl.levels != actual.levels => Change::Universes,
            Some(actual) if decl.is_unsafe != actual.is_unsafe => Change::Safety,
            Some(actual) if decl.ty != actual.ty => Change::Type,
            Some(actual) if decl.payload == actual.payload => continue,
            Some(_) => match decl.payload {
                Payload::Definition(..) => Change::Definition,
                Payload::Opaque(..) => Change::Opaque,
                Payload::Recursor(..) => Change::Recursor,
                _ => Change::Payload,
            },
        };
        let mut path = vec![name.clone()];
        let mut step = name;
        while let Some(Some(parent)) = parents.get(step) {
            path.push((*parent).clone());
            step = parent;
        }
        path.reverse();
        first = Some(Difference::Declaration { path, change });
    }

    // SpecFreeze pins every module's import flags, edges and declared axioms,
    // even when no reachable declaration refers to them.
    if first.is_none() {
        first = baseline
            .modules
            .keys()
            .chain(candidate.modules.keys())
            .find(|name| baseline.modules.get(*name) != candidate.modules.get(*name))
            .map(|name| Difference::Module { name: name.clone() });
    }
    // A changed edge may have brought a formerly unused declaration into
    // scope. Only report changes outside both closures as unrelated.
    let mut unrelated: BTreeSet<_> = baseline
        .declarations
        .keys()
        .chain(candidate.declarations.keys())
        .filter(|name| !parents.contains_key(*name))
        .filter(|name| baseline.declarations.get(*name) != candidate.declarations.get(*name))
        .collect();
    if !unrelated.is_empty() && first.is_some() {
        let mut seen = BTreeSet::new();
        let mut todo: Vec<_> = inventory.roots.iter().map(|root| &root.theorem).collect();
        while let Some(name) = todo.pop() {
            if !seen.insert(name) {
                continue;
            }
            unrelated.remove(name);
            if let Some(decl) = candidate.declarations.get(name) {
                todo.extend(&decl.dependencies);
            }
        }
    }
    Ok(Comparison { first, unreachable_changes: unrelated.into_iter().cloned().collect() })
}
