//! Describe the inputs the selected proof actually sees, including inherited bindings.
use spock_ir::{ExprKind, Program, Type, TypeDefKind};
use spock_report::json::{ProofInput, ProofScope, Scope};
use spock_syntax::ast::{File, Item};

pub(crate) fn describe(
    program: &Program,
    file: &File,
    source: &str,
    omissions: &[String],
) -> ProofScope {
    let mut proof = ProofScope {
        scope: Scope::Instance,
        backend: "smt",
        method: "induction",
        fixed: Default::default(),
        varying: Vec::new(),
        assumptions: program
            .model
            .assumptions
            .iter()
            .filter_map(|id| program.fns.get(id.index()).map(|f| f.name.clone()))
            .collect(),
        omissions: omissions.to_vec(),
    };
    for t in &program.types {
        match &t.kind {
            TypeDefKind::Abstract => {
                proof.scope = Scope::Every;
                proof.varying.push(ProofInput {
                    name: t.name.clone(),
                    kind: "type",
                    anchor: None,
                    domain: "1..".into(),
                });
            }
            TypeDefKind::Atoms(atoms) => {
                proof.fixed.insert(t.name.clone(), atoms.len().to_string());
            }
            _ => {}
        }
    }
    for c in &program.consts {
        if let Some(value) = &c.value {
            // A generated range bound can have the same name as its input
            // (e.g. the N in 1..=N). Only the declaration owns the binding.
            if file.items.iter().any(|item| {
                matches!(item, Item::Const(d) if d.value.is_none() && d.name.text == c.name
                    && d.span.lo == c.span.lo && d.span.hi == c.span.hi)
            }) {
                let label = match value.kind {
                    ExprKind::Int(n) => n.to_string(),
                    ExprKind::Bool(b) => b.to_string(),
                    _ => source
                        .get(value.span.lo as usize..value.span.hi as usize)
                        .filter(|s| s.len() <= 64 && !s.contains('\n'))
                        .unwrap_or("assigned")
                        .to_owned(),
                };
                proof.fixed.insert(c.name.clone(), label);
            }
        } else {
            if proof.scope == Scope::Instance {
                proof.scope = Scope::Range;
            }
            let domain = match program.tys.get(c.ty.index()) {
                Some(Type::Int) => format!("{}..={}", i64::MIN, i64::MAX),
                Some(Type::Nat) => format!("0..={}", i64::MAX),
                Some(Type::Bool) => "Bool".into(),
                _ => "declared type".into(),
            };
            proof.varying.push(ProofInput {
                name: c.name.clone(),
                kind: "const",
                anchor: None,
                domain,
            });
        }
    }
    proof
}

pub(crate) fn summary(proof: &ProofScope) -> String {
    let open = proof
        .varying
        .iter()
        .map(|v| match &v.anchor {
            Some(value) => format!("{}={} (was {value})", v.name, v.domain),
            None => format!("{}={}", v.name, v.domain),
        })
        .collect::<Vec<_>>();
    let fixed = proof.fixed.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>();
    let mut line = format!(
        "scope: {}  backend: {}  method: {}",
        proof.scope.as_str(),
        proof.backend,
        proof.method
    );
    line += &format!("  varying: {}", list(&open));
    if let Some(name) = proof.fixed.keys().next() {
        line += &format!("  fixed: {} (widen with --vary {name})", fixed.join(", "));
    }
    if !proof.assumptions.is_empty() {
        line += &format!("  under {}", proof.assumptions.join(", "));
    }
    line += &format!("  omitted: {}", list(&proof.omissions));
    line + "\n"
}

fn list(items: &[String]) -> String {
    if items.is_empty() { "none".into() } else { items.join(", ") }
}
