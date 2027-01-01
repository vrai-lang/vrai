//! Bind the linked labels seen by V11Link without changing the exported graph.
//! Compiler scopes decide aliases, inheritance and which unit each path names.
use crate::Snapshot;
use crate::joint::filtered::Plan;
use anyhow::{Context, Result, bail, ensure};
use spock_ir::{Program, Span};
use spock_syntax::ast::{self, Expr, ExprKind, Item, ModelEntry};
use spock_types::{
    Entry, Files, SourceRoot,
    bindings::{self, Source},
};
use std::collections::HashSet;

struct Frozen<'a>(&'a [(String, String)]);

impl Files for Frozen<'_> {
    fn read(&self, path: &str) -> Result<String, String> {
        self.0
            .iter()
            .find(|(p, _)| p == path)
            .map(|(_, text)| text.clone())
            .ok_or_else(|| format!("outside captured graph: {path}"))
    }
}

pub(super) fn bind(s: &Snapshot) -> Result<Plan> {
    let (path, file) = s.trees.first().context("entry")?;
    let (name, source) = s.files.first().context("entry source")?;
    ensure!(name == path, "entry path");
    let root = SourceRoot::new(s.graph["root"].as_str().context("source root")?);
    let input = Entry { path, source, root: &root, files: &Frozen(&s.files) };
    bindings::inspect(file, input, &s.program.model.name, |src, entries| linked(s, src, entries))
        .map_err(|e| anyhow::anyhow!("{}", e.message))?
}

// As in refine_join, constant settings precede the expanded model. Match
// the lowered declarations, excluding synthetic bounds and type arguments.
fn prefix(s: &Snapshot) -> usize {
    let mut spans = HashSet::new();
    for (i, (path, file)) in s.trees.iter().enumerate() {
        for item in &file.items {
            if let Item::Const(c) = item
                && (i != 0 || c.value.is_some())
            {
                spans.insert((path, c.span.lo, c.span.hi));
            }
        }
    }
    s.program
        .consts
        .iter()
        .filter(|c| {
            let sp = c.span;
            s.program
                .files
                .get(sp.file as usize)
                .is_some_and(|p| spans.contains(&(p, sp.lo, sp.hi)))
        })
        .count()
}

fn origin(p: &Program, src: Source<'_>) -> Result<()> {
    ensure!(
        p.files.get(src.index() as usize).is_some_and(|path| path == src.path()),
        "source file"
    );
    Ok(())
}

fn span(src: Source<'_>, site: spock_syntax::Span) -> Span {
    Span { file: src.index(), lo: site.lo, hi: site.hi }
}

fn linked<'a>(s: &Snapshot, root: Source<'a>, entries: &[&'a ModelEntry]) -> Result<Plan> {
    let p = &s.program;
    origin(p, root)?;
    let state = p.types.get(p.state.index()).context("state")?;
    let mut effective = Vec::new();
    for &e in entries {
        if let ModelEntry::Spec { spec, .. } = e {
            let (src, names) = root.resolve(spec);
            origin(p, src)?;
            let [name] = names.as_slice() else { bail!("spec path") };
            let mut specs = src.file().items.iter().filter_map(|item| match item {
                Item::Spec(d) if &d.name.text == name => Some(d),
                _ => None,
            });
            let d = specs.next().context("unknown spec")?;
            ensure!(specs.next().is_none(), "ambiguous spec");
            for setting in &d.entries {
                ensure!(
                    matches!(setting, ModelEntry::Set {key,..} if matches!(key.text.as_str(), "init"|"next"|"fairness")),
                    "spec setting"
                );
                effective.push((src, setting));
            }
        } else {
            effective.push((root, e));
        }
    }

    // The existing base binder checks the IR names and physical duties.
    // Its projection has one model and the actual state owner's impls.
    // Only reply labels use Lean's file#declaration spelling.
    let mut model = root
        .file()
        .items
        .iter()
        .find_map(|item| match item {
            Item::Model(m) if m.name.text == p.model.name => Some(m.clone()),
            _ => None,
        })
        .context("selected model")?;
    model.base = None;
    model.entries.clear();
    let mut items = Vec::new();
    let mut labels = Vec::new();
    let mut seen = HashSet::new();
    for (src, e) in effective {
        let mut label = e.clone();
        let mut base = e.clone();
        if let ModelEntry::Set { key, value, .. } = e {
            ensure!(seen.insert(key.text.as_str()), "duplicate setting");
            if key.text == "properties" {
                for (x, q) in list(value).iter().zip(&p.model.properties) {
                    if let ExprKind::Path(path) = &x.kind {
                        ensure!(q.name == path.text(), "property method");
                    }
                }
            }
            if key.text == "fairness" {
                let mut clauses = p.model.fairness.iter();
                check_fair(p, src, value, &mut clauses, 0)?;
                ensure!(clauses.next().is_none(), "extra fairness");
            }
            if key.text == "init" {
                let ExprKind::Path(path) = &value.kind else { bail!("init path") };
                let (owner, names) = src.resolve(path);
                origin(p, owner)?;
                let [ty, _] = names.as_slice() else { bail!("init owner") };
                ensure!(
                    state.name == format!("{}{ty}", owner.prefix())
                        && owner.file().items.iter().any(|item| matches!(item,
                    Item::Struct(st) if &st.name.text == ty && span(owner, st.span) == state.span)),
                    "state origin"
                );
                for item in &owner.file().items {
                    if let Item::Impl(d) = item
                        && &d.ty.text == ty
                    {
                        let mut d = d.clone();
                        d.ty.text.clone_from(&state.name);
                        items.push(Item::Impl(d));
                    }
                }
            }
            canonical(p, src, &mut label, true)?;
            if !matches!(key.text.as_str(), "properties" | "fairness") {
                canonical(p, src, &mut base, false)?;
            }
        }
        model.entries.push(base);
        labels.push(label);
    }
    items.push(Item::Model(model));
    Plan::listing(s, &ast::File { items }, prefix(s), labels.iter(), Some(state.span.file))
}

fn list(e: &Expr) -> &[Expr] {
    match &e.kind {
        ExprKind::Seq(xs) => xs,
        _ => std::slice::from_ref(e),
    }
}

// Only paths which contribute to Family.labelOf need a printed name.
// Keep the written spans for matching property occurrences.
fn canonical(p: &Program, src: Source<'_>, entry: &mut ModelEntry, lean: bool) -> Result<()> {
    fn name(p: &Program, src: Source<'_>, path: &mut ast::Path, lean: bool) -> Result<()> {
        let (dst, mut names) = src.resolve(path);
        origin(p, dst)?;
        let first = names.first_mut().context("empty path")?;
        if lean && dst.index() != 0 {
            *first = format!("{}#{first}", dst.path());
        } else if !lean {
            first.insert_str(0, dst.prefix());
        }
        let start = path.segments.len().checked_sub(names.len()).context("qualified path")?;
        path.segments.drain(..start);
        for (id, text) in path.segments.iter_mut().zip(names) {
            id.text = text;
        }
        Ok(())
    }

    let ModelEntry::Set { value, .. } = entry else { bail!("setting") };
    let one = |kind: &mut ExprKind| -> Result<()> {
        match kind {
            ExprKind::Path(path) => name(p, src, path, lean)?,
            ExprKind::Call { callee, args } => {
                if let ExprKind::Path(path) = &mut callee.kind {
                    if !matches!(
                        path.text().as_str(),
                        "always" | "eventually" | "leads_to" | "weakly_fair" | "strongly_fair"
                    ) {
                        name(p, src, path, lean)?;
                    }
                }
                if let Some(arg) = args.first_mut()
                    && let ExprKind::Path(path) = &mut arg.value.kind
                {
                    name(p, src, path, lean)?;
                }
            }
            _ => {}
        }
        Ok(())
    };
    match &mut value.kind {
        ExprKind::Seq(xs) => xs.iter_mut().try_for_each(|x| one(&mut x.kind)),
        kind => one(kind),
    }
}

// Fairness spans point at each expanded weak/strong clause, which may
// live inside a helper in a different module from the spec or the model.
fn check_fair(
    p: &Program,
    src: Source<'_>,
    value: &Expr,
    clauses: &mut std::slice::Iter<'_, spock_ir::Fairness>,
    depth: usize,
) -> Result<()> {
    ensure!(depth <= 32, "fairness depth");
    let path = match &value.kind {
        ExprKind::Seq(xs) => {
            for x in xs {
                check_fair(p, src, x, clauses, depth + 1)?;
            }
            return Ok(());
        }
        ExprKind::Quant { body, .. } => return check_fair(p, src, &body.tail, clauses, depth + 1),
        ExprKind::Path(path) => path,
        ExprKind::Call { callee, args } => {
            let ExprKind::Path(path) = &callee.kind else { bail!("fairness call") };
            if matches!(path.text().as_str(), "weakly_fair" | "strongly_fair") {
                let clause = clauses.next().context("missing fairness")?;
                ensure!(
                    clause.span == span(src, value.span)
                        && clause.strong == (path.text() == "strongly_fair"),
                    "fairness occurrence"
                );
                let [arg] = args.as_slice() else { bail!("fairness argument") };
                if let ExprKind::Path(action) = &arg.value.kind {
                    let (target, parts) = src.resolve(action);
                    origin(p, target)?;
                    let a = p.actions.get(clause.action.index()).context("fair action")?;
                    ensure!(
                        a.span.file == target.index()
                            && a.name == format!("{}{}", target.prefix(), parts.join("::")),
                        "fair action origin"
                    );
                }
                return Ok(());
            }
            path
        }
        _ => bail!("fairness shape"),
    };
    let (dst, names) = src.resolve(path);
    origin(p, dst)?;
    let mut fs = dst
        .file()
        .items
        .iter()
        .flat_map(|item| match (item, names.as_slice()) {
            (Item::Fn(f), [_]) => std::slice::from_ref(f),
            (Item::Impl(d), [owner, _]) if &d.ty.text == owner && d.trait_path.is_none() => {
                d.items.as_slice()
            }
            _ => &[],
        })
        .filter(|f| Some(&f.name.text) == names.last());
    let helper = fs.next().context("unknown fairness")?;
    ensure!(fs.next().is_none(), "ambiguous fairness");
    check_fair(p, dst, &helper.body.tail, clauses, depth + 1)
}
