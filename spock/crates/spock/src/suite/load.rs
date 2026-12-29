//! Lowering a selected model to the program an engine checks.

use std::path::Path;

use spock_syntax::{Diagnostic, SourceRoot};
use spock_types::Loaded;

use super::select::{Case, FileProblem};

/// Whether unbound `type T;` and `const C: Ty;` stay abstract, for a proof or a symbolic check,
/// or are an error, for an explicit-state check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Binding {
    AllowAbstract,
    Concrete,
}

/// Discovery and lowering must agree even when a relative entry path omits
/// the enclosing `spec/` directory.
pub(super) fn source_root(spec: &str, root: Option<&Path>) -> Result<SourceRoot, FileProblem> {
    match root {
        Some(dir) => Ok(SourceRoot::new(dir)),
        None => SourceRoot::infer_on_disk(spec).map_err(|error| FileProblem {
            detail: format!("{spec}: {error}\n"),
            message: error.to_string(),
            location: None,
        }),
    }
}

/// `case`'s model, from the source read when it was selected.
pub(crate) fn load(
    case: &Case,
    model: &str,
    binding: Binding,
    root: Option<&Path>,
    color: bool,
) -> Result<Loaded, FileProblem> {
    load_model(case, model, binding, root, color, false)
}

/// Lint can fall back to static findings for abstract models. If both attempts
/// fail, report the original concrete binding error.
pub(crate) fn for_lint(
    case: &Case,
    model: &str,
    root: Option<&Path>,
    color: bool,
) -> Result<(Loaded, Binding), FileProblem> {
    let attempt =
        |binding| for_run(case, model, binding, root, color).map(|loaded| (loaded, binding));
    attempt(Binding::Concrete)
        .or_else(|concrete_err| attempt(Binding::AllowAbstract).map_err(|_| concrete_err))
}

/// Only suite execution and lint honor disabled models. Inspection and MCP use
/// `load`. Diagnostics receipts and certified captures require ordinary answers.
pub(super) fn for_run(
    case: &Case,
    model: &str,
    binding: Binding,
    root: Option<&Path>,
    color: bool,
) -> Result<Loaded, FileProblem> {
    let allow_check = cfg!(feature = "experimental-compat-profile");
    #[cfg(feature = "experimental-diagnostics")]
    let allow_check = allow_check && case.snapshot.is_none();
    #[cfg(feature = "experimental-certified-run")]
    let allow_check = allow_check && std::env::var_os("VRAI_CAPTURE").is_none();
    load_model(case, model, binding, root, color, allow_check)
}

fn load_model(
    case: &Case,
    model: &str,
    binding: Binding,
    root: Option<&Path>,
    color: bool,
    allow_check: bool,
) -> Result<Loaded, FileProblem> {
    let root = source_root(&case.spec, root)?;
    let constants = match binding {
        Binding::AllowAbstract => spock_types::Constants::Abstract,
        Binding::Concrete => spock_types::Constants::Bound,
    };
    let files: &dyn spock_syntax::Files = &spock_report::Disk;
    #[cfg(feature = "experimental-diagnostics")]
    let reader = case.snapshot.as_ref().map(|_| crate::suite::snapshot::Reader::default());
    #[cfg(feature = "experimental-diagnostics")]
    let files: &dyn spock_syntax::Files = match &reader {
        Some(reader) => reader,
        None => files,
    };
    let entry = spock_types::Entry { path: &case.spec, source: &case.source, root: &root, files };
    let loaded = match &case.parsed {
        Some(file) if allow_check => {
            spock_types::load_parsed_with_check_setting(file, entry, Some(model), constants)
        }
        None if allow_check => {
            spock_types::load_entry_with_check_setting(entry, Some(model), constants)
        }
        Some(file) => spock_types::load_parsed(file, entry, Some(model), constants),
        None => spock_types::load_entry(entry, Some(model), constants),
    }
    .map_err(|diagnostics| problem(case, &diagnostics, color))?;
    #[cfg(feature = "experimental-diagnostics")]
    if let (Some(snapshot), Some(reader)) = (&case.snapshot, reader) {
        snapshot.get_or_init(|| reader.finish(root, &case.spec, case.source.clone()));
    }
    crate::print_warnings(&loaded.warnings, &case.spec, &case.source);
    Ok(loaded)
}

/// Every error, rendered, and the first, for a report.
fn problem(case: &Case, diagnostics: &[Diagnostic], color: bool) -> FileProblem {
    let detail = spock_report::diagnostics(diagnostics, &case.spec, &case.source, color);
    let Some(first) = diagnostics.first() else {
        return FileProblem { message: "the model didn't load".to_owned(), detail, location: None };
    };
    let location = match &first.file {
        Some(path) if *path != case.spec => {
            let text = std::fs::read_to_string(path).unwrap_or_default();
            crate::location(path, &text, first.span)
        }
        _ => crate::location(&case.spec, &case.source, first.span),
    };
    FileProblem { message: first.message.clone(), detail, location: Some(location) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::suite::select::Subject;

    #[test]
    fn unparsed_entries_only_admit_check_for_compatible_runs() {
        let dir = tempfile::tempdir().unwrap();
        let case = Case {
            spec: dir.path().join("direct.spock").to_string_lossy().into_owned(),
            source: "fn valid() -> Bool { true }
                model m { assumptions = [valid]; check = false; }"
                .into(),
            parsed: None,
            subject: Subject::Model("m".into()),
            #[cfg(feature = "experimental-diagnostics")]
            snapshot: None,
        };
        for binding in [Binding::AllowAbstract, Binding::Concrete] {
            let ordinary = load(&case, "m", binding, Some(dir.path()), false).unwrap_err();
            assert!(ordinary.message.starts_with("a model has no setting check;"));
            let run = for_run(&case, "m", binding, Some(dir.path()), false);
            if cfg!(feature = "experimental-compat-profile") {
                assert!(!run.unwrap_or_else(|err| panic!("{}", err.detail)).check);
            } else {
                assert_eq!(run.unwrap_err().message, ordinary.message);
            }
        }
    }
}
