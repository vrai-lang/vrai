//! Read-only provenance for clients binding settings of a lowered model.
//! Use the same unit table, model inheritance and path resolution as lowering.
use super::{LowerOptions, Unit, resolve_model, resolve_path_in_units, units};
use crate::Entry;
use spock_syntax::{Diagnostic, ast};

/// A declaration scope during inspection. Multiple references to a shared
/// dependency have the same unit. Separate instances retain separate scopes.
#[derive(Clone, Copy)]
pub struct Source<'a> {
    units: &'a [Unit<'a>],
    at: usize,
}

impl<'a> Source<'a> {
    pub fn file(self) -> &'a ast::File {
        self.units[self.at].file
    }

    pub fn path(self) -> &'a str {
        &self.units[self.at].path
    }

    /// File number used by the IR, independent of export traversal order.
    pub fn index(self) -> u32 {
        self.units[self.at].index
    }

    pub fn prefix(self) -> &'a str {
        &self.units[self.at].prefix
    }

    pub fn resolve(self, path: &ast::Path) -> (Self, Vec<String>) {
        let (at, local) = resolve_path_in_units(self.units, self.at, path);
        (Self { at, ..self }, local)
    }
}

/// Inspect effective entries and the scopes that produced their names.
/// This does not typecheck declarations or decide whether a model is valid.
pub fn inspect<T>(
    file: &ast::File,
    entry: Entry<'_>,
    model: &str,
    visit: impl FnOnce(Source<'_>, &[&ast::ModelEntry]) -> T,
) -> Result<T, Diagnostic> {
    let graph = crate::files::read_graph(file, entry.path, entry.root, entry.files)?;
    let scopes = units(file, entry.path, &graph, &LowerOptions::standard(false))?;
    let selected = resolve_model(file, Some(model))?;
    Ok(visit(Source { units: &scopes, at: 0 }, &selected.entries))
}
