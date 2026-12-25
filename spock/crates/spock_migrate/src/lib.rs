//! Migrate TLA+ (`.tla` and `.cfg`) specifications into idiomatic, statically typed Spock
//! (`.spock`) files with static type inference and semantics-preserving optimizations.

pub mod action;
pub mod ast;
pub mod cfg;
pub mod emit;
pub mod infer;
pub mod parse;
pub mod quint;
mod rename;

use std::path::Path;

pub use cfg::TlcConfig;
pub use emit::{EmitOptions as MigrateOptions, EmitOutput as MigrateResult};
pub use infer::{Diagnostic, TypeEnv};
pub use quint::{migrate_quint_file, migrate_quint_str};

/// What a name means once the `.cfg` is read, decided here and nowhere else. TLC reads an assigned
/// operator as its value or its replacement wherever the module says it, so the old definition is
/// gone before any later pass can unfold it.
fn apply_cfg_to_definitions(module: &mut ast::TlaModule, cfg: &TlcConfig) -> Result<(), String> {
    // A module-scoped assignment (`S <-[M] T`) is left to the passes that read it.
    for assign in cfg.constants.iter().filter(|a| a.module.is_none()) {
        match &assign.kind {
            // The operator is now the constant of that value. A model value given to
            // `CHOOSE v : v \notin S` keeps the definition, which is what says it lies outside `S`.
            cfg::AssignKind::Value(value) => module.defs.retain(|d| {
                d.name != assign.name
                    || !d.params.is_empty()
                    || matches!(value, cfg::CfgVal::ModelValue(_))
                        && matches!(d.body.kind, ast::ExprKind::Choose { .. })
            }),
            cfg::AssignKind::Override(target) => {
                let Some(at) = module.defs.iter().position(|d| d.name == assign.name) else {
                    continue;
                };
                if reaches(module, target, &assign.name) {
                    return Err(format!(
                        "`.cfg` replaces `{}` by `{target}`, which is written in terms of `{}`",
                        assign.name, assign.name
                    ));
                }
                let arity = module.defs[at].params.len();
                let replacement =
                    module.defs.iter().find(|d| d.name == *target && d.params.len() == arity);
                if let Some(replacement) = replacement.cloned() {
                    let def = &mut module.defs[at];
                    def.params = replacement.params;
                    def.body = replacement.body;
                    def.is_recursive = replacement.is_recursive;
                } else if arity == 0 {
                    // A constant, or a set TLA+ builds in.
                    module.defs[at].body.kind = match target.as_str() {
                        "Nat" => ast::ExprKind::NatSet,
                        "Int" => ast::ExprKind::IntSet,
                        "BOOLEAN" => ast::ExprKind::BoolSet,
                        "STRING" => ast::ExprKind::StrSet,
                        _ => ast::ExprKind::Ident(target.clone()),
                    };
                } else {
                    return Err(format!(
                        "`.cfg` replaces `{}` by `{target}`, which is not an operator of {arity} arguments",
                        assign.name
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Refuses an assignment made inside a module (`N <-[M] T`, `N = [M] v`) that the emitted code would
/// not apply, since the model would then answer for the definition TLC replaced. Two have their
/// effect anyway: one that repeats what the `.cfg` says for the whole spec, and a range for `Nat`,
/// which inference takes as the meaning of `Nat`.
fn reject_unapplied_module_assignments(cfg: &TlcConfig, env: &TypeEnv) -> Result<(), String> {
    for scoped in &cfg.constants {
        let Some(module) = &scoped.module else {
            continue;
        };
        let name = &scoped.name;
        let mut others = cfg.constants.iter().filter(|a| a.name == *name);
        let repeats = others.clone().any(|a| a.module.is_none() && a.kind == scoped.kind);
        let applied_to_nat = name == "Nat" && env.nat_override.is_some();
        if (repeats || applied_to_nat) && others.all(|a| a.kind == scoped.kind) {
            continue;
        }
        let written = match &scoped.kind {
            cfg::AssignKind::Override(target) => format!("{name} <-[{module}] {target}"),
            cfg::AssignKind::Value(_) => format!("{name} = [{module}] .."),
        };
        return Err(format!(
            "`.cfg` replaces `{name}` inside module `{module}` (`{written}`), which `spock migrate` \
             does not apply"
        ));
    }
    Ok(())
}

/// Unfolding a definition renames a binder to a name with [`action::RENAMED_MARK`] in it, which a
/// definition, constant or variable of the module would then share.
fn reject_reserved_names(module: &ast::TlaModule) -> Result<(), String> {
    let mark = action::RENAMED_MARK;
    let mut names = (module.defs.iter().map(|d| &d.name))
        .chain(module.constants.iter().map(|c| &c.name))
        .chain(&module.variables);
    match names.find(|name| name.contains(mark)) {
        Some(name) => Err(format!(
            "`{name}` contains `{mark}`, which `spock migrate` keeps for names it makes up"
        )),
        None => Ok(()),
    }
}

/// Whether the definition of `from`, or of an operator it uses, mentions `name`.
fn reaches(module: &ast::TlaModule, from: &str, name: &str) -> bool {
    let mut seen = std::collections::HashSet::new();
    let mut pending = vec![from.to_string()];
    while let Some(current) = pending.pop() {
        for def in module.defs.iter().filter(|d| d.name == current) {
            let mut refs = std::collections::HashSet::new();
            action::free_idents(&def.body, &mut refs);
            if refs.contains(name) {
                return true;
            }
            pending.extend(refs.into_iter().filter(|r| seen.insert(r.clone())));
        }
    }
    false
}

/// Migrate a single in-memory TLA+ source string and optional `.cfg` string into idiomatic Spock.
pub fn migrate_str(
    tla_src: &str,
    cfg_src: Option<&str>,
    opts: &MigrateOptions,
) -> Result<MigrateResult, String> {
    let mut module = parse::parse_tla(tla_src)?;
    reject_reserved_names(&module)?;
    rename::rename_shadowing_binders(&mut module);
    let cfg = match cfg_src {
        Some(s) => cfg::parse_cfg(s)?,
        None => TlcConfig::default(),
    };
    apply_cfg_to_definitions(&mut module, &cfg)?;
    parse::inline_primed_arg_calls(&mut module, &cfg);
    let env = infer::infer_module(&module, &cfg);
    reject_unapplied_module_assignments(&cfg, &env)?;
    Ok(emit::emit_spock(&module, &cfg, &env, opts))
}

/// Migrate a `.tla` file on disk (resolving local `EXTENDS` modules in the same directory)
/// with an optional `.cfg` file (auto-discovered as `<stem>.cfg` if `cfg_path` is `None`).
pub fn migrate_file(
    tla_path: &Path,
    cfg_path: Option<&Path>,
    opts: &MigrateOptions,
) -> Result<MigrateResult, String> {
    if tla_path.extension().and_then(|e| e.to_str()) == Some("qnt") {
        return quint::migrate_quint_file(tla_path, opts);
    }
    let modules = parse::load_module_graph(tla_path)?;
    let mut merged = parse::merge_extended_modules(modules);
    let dir = tla_path.parent().unwrap_or_else(|| Path::new("."));
    parse::expand_aliased_instances(&mut merged, dir);
    reject_reserved_names(&merged)?;

    let inferred_cfg = tla_path.with_extension("cfg");
    let cfg = if let Some(cp) = cfg_path {
        let s = std::fs::read_to_string(cp).map_err(|e| format!("{}: {e}", cp.display()))?;
        cfg::parse_cfg(&s)?
    } else if inferred_cfg.exists() {
        let s = std::fs::read_to_string(&inferred_cfg)
            .map_err(|e| format!("{}: {e}", inferred_cfg.display()))?;
        cfg::parse_cfg(&s)?
    } else {
        TlcConfig::default()
    };

    apply_cfg_to_definitions(&mut merged, &cfg)?;
    parse::inline_primed_arg_calls(&mut merged, &cfg);

    let mut effective_opts = opts.clone();
    if effective_opts.source_name.is_none() {
        effective_opts.source_name =
            tla_path.file_name().and_then(|n| n.to_str()).map(String::from);
    }

    let env = infer::infer_module(&merged, &cfg);
    reject_unapplied_module_assignments(&cfg, &env)?;
    Ok(emit::emit_spock(&merged, &cfg, &env, &effective_opts))
}
