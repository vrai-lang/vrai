//! The files a check reads (RFD0005, RFD0020): the entry, and every module it uses, directly or
//! through other modules, each found under the graph's one source root and read and parsed
//! once.

use std::collections::HashMap;

use spock_syntax::{Diagnostic, FileIdentity, FileIdentityError, Files, SourceRoot, Span, ast};

/// A used file, parsed.
pub(crate) struct Source {
    /// Where the reader reads it, and spans name it: the root joined with the first module path
    /// that reached it.
    pub path: String,
    pub file: ast::File,
}

/// How a `use` item resolved against the source root.
#[derive(Clone, Debug)]
pub(crate) enum ResolvedUse {
    /// Whole-module target (`use base::net;`, `use base::net::*;`, `use base::net::{..};`, or with givens).
    Module { source: usize, module_name: String },
    /// Single-item import (`use base::net::Rpc;` resolved to `base/net.spock` + item `Rpc`).
    Item { source: usize, module_name: String, item: String },
}

impl ResolvedUse {
    pub fn source(&self) -> usize {
        match self {
            ResolvedUse::Module { source, .. } | ResolvedUse::Item { source, .. } => *source,
        }
    }

    pub fn module_name(&self) -> &str {
        match self {
            ResolvedUse::Module { module_name, .. } | ResolvedUse::Item { module_name, .. } => {
                module_name
            }
        }
    }
}

/// Every module of a source graph, read once each, and how each `use` resolved.
pub(crate) struct Graph<'a> {
    sources: Vec<Source>,
    /// `(containing_file_path, use_item.span)` -> resolved target.
    by_use: HashMap<(String, spock_syntax::Span), ResolvedUse>,
    _root: std::marker::PhantomData<&'a SourceRoot>,
}

impl Graph<'_> {
    /// How `u` in `parent_path` resolved.
    pub fn resolve(&self, parent_path: &str, u: &ast::UseItem) -> Option<(&Source, &ResolvedUse)> {
        let resolved = self.by_use.get(&(parent_path.to_owned(), u.span))?;
        Some((self.sources.get(resolved.source())?, resolved))
    }
}

/// The `use` items of a file, in order.
pub(crate) fn uses(file: &ast::File) -> impl Iterator<Item = &ast::UseItem> {
    file.items.iter().filter_map(|item| match item {
        ast::Item::Use(u) => Some(u),
        _ => None,
    })
}

/// Reads and parses every module `file`, at `path`, uses, directly or through the modules it
/// uses, each from under `root`. A module that uses itself, directly or through others, is an
/// error, as is one that names a file that can't be read or that a link puts outside the root.
pub(crate) fn read_graph<'a>(
    file: &ast::File,
    path: &str,
    root: &'a SourceRoot,
    files: &dyn Files,
) -> Result<Graph<'a>, Diagnostic> {
    // An entry supplied as a buffer may have no identity in the reader.
    let mut active = HashMap::new();
    if let Ok(identity) = files.identity(path) {
        active.insert(identity, 0);
    }
    let mut reader = Reader {
        root,
        files,
        root_identity: None,
        active,
        chain: vec![root.module_of(path).unwrap_or_else(|| path.to_owned())],
        read: HashMap::new(),
        graph: Graph {
            sources: Vec::new(),
            by_use: HashMap::new(),
            _root: std::marker::PhantomData,
        },
    };
    reader.read_uses(file, path)?;
    #[cfg(feature = "experimental-certified-run")]
    if std::env::var_os("VRAI_CAPTURE").is_some() {
        eprintln!("#273 edges {}", serde_json::json!(reader.graph.edges()));
    }
    Ok(reader.graph)
}

impl Graph<'_> {
    /// How each `use` resolved, sorted: the file it is in, its span, the file it resolved to,
    /// and the item it names when it resolved to an item of that file rather than a module.
    #[cfg(feature = "experimental-certified-run")]
    pub(crate) fn edges(&self) -> Vec<(String, u32, u32, String, Option<String>)> {
        let mut edges: Vec<_> = self
            .by_use
            .iter()
            .filter_map(|((parent, span), target)| {
                let item = match target {
                    ResolvedUse::Item { item, .. } => Some(item.clone()),
                    ResolvedUse::Module { .. } => None,
                };
                let source = self.sources.get(target.source())?;
                Some((parent.clone(), span.lo, span.hi, source.path.clone(), item))
            })
            .collect();
        edges.sort();
        edges
    }
}

/// Defer the incoming edge until the dependency has its final source index.
struct Import {
    parent: String,
    span: Span,
    module: String,
    item: Option<String>,
}

struct Frame {
    import: Import,
    identity: FileIdentity,
    source: Source,
    next_item: usize,
}

impl Frame {
    fn next_use(&mut self) -> Option<(&str, &ast::UseItem)> {
        while let Some(item) = self.source.file.items.get(self.next_item) {
            self.next_item += 1;
            if let ast::Item::Use(u) = item {
                return Some((&self.source.path, u));
            }
        }
        None
    }
}

enum Lookup {
    Missing(Diagnostic),
    Known(usize),
    New(FileIdentity, Source),
}

struct Reader<'r, 'a> {
    root: &'a SourceRoot,
    files: &'r dyn Files,
    /// The root's own identity, read at the first `use`.
    root_identity: Option<FileIdentity>,
    /// The entry, and the modules being read, outermost first.
    chain: Vec<String>,
    /// Identity to position in `chain`, separate from completed diamond dependencies.
    active: HashMap<FileIdentity, usize>,
    /// The sources read, by identity.
    read: HashMap<FileIdentity, usize>,
    graph: Graph<'a>,
}

impl Reader<'_, '_> {
    /// Walk in source order without recursion or cloning use items (including their givens).
    /// Finish children before their parents to preserve the order of exported source graphs.
    fn read_uses(&mut self, file: &ast::File, path: &str) -> Result<(), Diagnostic> {
        let mut stack = Vec::new();
        for u in uses(file) {
            stack.extend(self.resolve_use(path, u)?);
            while let Some(mut frame) = stack.pop() {
                if let Some((parent, u)) = frame.next_use() {
                    let child = self.resolve_use(parent, u)?;
                    stack.push(frame);
                    stack.extend(child);
                } else {
                    self.active.remove(&frame.identity);
                    self.chain.pop();
                    let index = self.graph.sources.len();
                    self.graph.sources.push(frame.source);
                    self.read.insert(frame.identity, index);
                    self.record(frame.import, index);
                }
            }
        }
        Ok(())
    }

    fn record(&mut self, import: Import, source: usize) {
        let Import { parent, span, module: module_name, item } = import;
        let target = match item {
            Some(item) => ResolvedUse::Item { source, module_name, item },
            None => ResolvedUse::Module { source, module_name },
        };
        self.graph.by_use.insert((parent, span), target);
    }

    fn resolve_use(&mut self, parent: &str, u: &ast::UseItem) -> Result<Option<Frame>, Diagnostic> {
        let mut lookup = |module: &ast::ModulePath| {
            self.lookup(module, u.module.span).map_err(|d| d.in_file(parent))
        };
        let mut import =
            Import { parent: parent.to_owned(), span: u.span, module: u.module.text(), item: None };
        // Only a bare path can denote an item. If neither candidate exists, report
        // the original error without reopening a potentially different file.
        let mut target = lookup(&u.module)?;
        if matches!(target, Lookup::Missing(_))
            && u.imports == ast::UseImports::Path
            && u.givens.is_empty()
            && let Some(prefix) = u.module.parent()
        {
            let fallback = lookup(&prefix)?;
            if !matches!(fallback, Lookup::Missing(_)) {
                import.module = prefix.text();
                import.item = Some(u.module.file.text.clone());
                target = fallback;
            }
        }
        match target {
            Lookup::Known(index) => {
                self.record(import, index);
                Ok(None)
            }
            Lookup::New(identity, source) => {
                self.active.insert(identity.clone(), self.chain.len());
                self.chain.push(import.module.clone());
                Ok(Some(Frame { import, identity, source, next_item: 0 }))
            }
            Lookup::Missing(error) => Err(error.in_file(parent)),
        }
    }

    fn lookup(&mut self, mod_path: &ast::ModulePath, span: Span) -> Result<Lookup, Diagnostic> {
        let module = mod_path.text();
        let path = self.root.module_file(mod_path);
        let at_use = |message: String| Diagnostic::new(span, message);
        let unreadable =
            |e: String| at_use(format!("`use {module}` names {path}, which can't be read: {e}"));
        let identity = match self.files.identity(&path) {
            Ok(id) => id,
            Err(FileIdentityError::Canonicalize { source, .. })
                if source.kind() == std::io::ErrorKind::NotFound =>
            {
                return Ok(Lookup::Missing(unreadable(source.to_string())));
            }
            Err(e) => return Err(unreadable(e.to_string())),
        };
        self.check_within_root(&identity, &module, &path).map_err(at_use)?;
        if let Some(&at) = self.active.get(&identity) {
            let cycle = self.chain[at..].join(" -> ");
            return Err(at_use(format!("`use {module}` closes a cycle: {cycle} -> {module}")));
        }
        if let Some(&index) = self.read.get(&identity) {
            return Ok(Lookup::Known(index));
        }
        let text = match self.files.read(&path) {
            Ok(text) => text,
            // Lexical readers give even absent modules an identity. Unlike canonical
            // readers, they resolve the current directory to the empty lexical path.
            Err(e)
                if identity == FileIdentity::lexical(&path)
                    && self
                        .files
                        .identity(".")
                        .is_ok_and(|id| id == FileIdentity::lexical(".")) =>
            {
                return Ok(Lookup::Missing(unreadable(e)));
            }
            Err(e) => return Err(unreadable(e)),
        };
        #[cfg(feature = "experimental-certified-run")]
        if std::env::var_os("VRAI_CAPTURE").is_some() {
            eprintln!("#273 imported {}", serde_json::json!([path, text]));
        }
        let file = spock_syntax::parse(&text).map_err(|d| d.in_file(&path))?;
        Ok(Lookup::New(identity, Source { path, file }))
    }

    /// A module path can't leave the root lexically, but a link under the root can point
    /// outside it, to a file another invocation, or the wasm build, wouldn't see.
    fn check_within_root(
        &mut self,
        identity: &FileIdentity,
        module: &str,
        path: &str,
    ) -> Result<(), String> {
        let root_identity = match &self.root_identity {
            Some(known) => known,
            None => {
                let dir = self.root.dir_path();
                let read = self
                    .files
                    .identity(&dir)
                    .map_err(|e| format!("the root {dir} of `use {module}` can't be read: {e}"))?;
                self.root_identity.insert(read)
            }
        };
        if identity.is_within(root_identity) {
            Ok(())
        } else {
            Err(format!(
                "`use {module}` names {path}, which links outside the root {}",
                self.root.dir_path()
            ))
        }
    }
}

/// Every module `file`, at `path`, uses, directly or through other modules, with the path it
/// is read from, dependencies before importers: the files a check reads besides the
/// entry. For tools that read the syntax trees themselves, such as the Lean surface semantics
/// (F0019).
pub fn used_files(
    file: &ast::File,
    path: &str,
    root: &SourceRoot,
    files: &dyn Files,
) -> Result<Vec<(String, ast::File)>, Diagnostic> {
    let graph = read_graph(file, path, root, files)?;
    Ok(graph.sources.into_iter().map(|s| (s.path, s.file)).collect())
}

/// Resolve each `use` with the same reader and item fallback as lowering. A recording
/// [Files] can keep the bytes read here alongside these (importer, byte offset, target)
/// edges, including repeated uses of a module that was read only once.
pub fn resolved_imports(
    file: &ast::File,
    path: &str,
    root: &SourceRoot,
    files: &dyn Files,
) -> Result<Vec<(String, u32, String)>, Diagnostic> {
    let graph = read_graph(file, path, root, files)?;
    let mut edges = Vec::new();
    for ((parent, span), target) in graph.by_use {
        edges.push((parent, span.lo, graph.sources[target.source()].path.clone()));
    }
    edges.sort();
    Ok(edges)
}
