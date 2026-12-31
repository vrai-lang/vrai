//! F0030. Resolve the actual writer before accepting any lowered branch tree.
use std::collections::{HashMap, HashSet};

use crate::fair_deadline::PropertyOccurrence;
use spock_ir::{FnId, Program, Span, Type};
use spock_syntax::ast::{
    Expr, ExprKind, File, FnItem, FnKind, Item, ModelEntry, Path, TypeExprKind,
};

fn one<T>(mut matches: impl Iterator<Item = T>) -> Option<T> {
    let first = matches.next()?;
    matches.next().is_none().then_some(first)
}

fn local(file: &File) -> bool {
    let simple = |f: &FnItem| f.type_params.is_empty();
    file.items.iter().all(|item| match item {
        Item::Struct(s) => s.type_params.is_empty() && s.derived.iter().all(simple),
        Item::Model(_) => true,
        Item::Fn(f) => simple(f),
        Item::Impl(i) => {
            i.trait_path.is_none()
                && i.trait_args.is_empty()
                && i.bounds.is_empty()
                && i.type_params.is_empty()
                && i.ty_args.is_empty()
                && i.items.iter().all(simple)
                && one(file
                    .items
                    .iter()
                    .filter(|item| matches!(item, Item::Struct(s) if s.name.text==i.ty.text)))
                .is_some()
        }
        _ => false,
    })
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key<'a> {
    Atoms(&'a str),
    Setting(&'a str),
    Refines,
}

// Replacements keep the inherited slot but take the overriding entry's span.
// A spec, handler or constant would require a declaration outside local().
fn effective<'a>(file: &'a File, selected: &str) -> Option<(usize, &'a Expr)> {
    let mut models = HashMap::new();
    for item in &file.items {
        if let Item::Model(m) = item
            && models.insert(m.name.text.as_str(), m).is_some()
        {
            return None;
        }
    }
    let mut chain = Vec::new();
    let mut current = models.remove(selected)?;
    loop {
        chain.push(current);
        let Some(base) = &current.base else { break };
        current = models.remove(base.text.as_str())?;
    }
    let mut slots = HashMap::new();
    let mut property = None;
    for model in chain.into_iter().rev() {
        let mut own = HashSet::new();
        for entry in &model.entries {
            let key = match entry {
                ModelEntry::Set { key, .. } => Key::Setting(&key.text),
                ModelEntry::Atoms { ty, .. } => Key::Atoms(&ty.text),
                ModelEntry::Refines { .. } => Key::Refines,
                _ => return None,
            };
            if !own.insert(key) {
                return None;
            }
            let next = slots.len();
            let pos = *slots.entry(key).or_insert(next);
            match key {
                Key::Setting("properties") => property = Some((pos, entry)),
                Key::Setting(
                    "symmetry" | "view" | "changes_view" | "constraints" | "step_constraints",
                ) => return None,
                _ => {}
            }
        }
    }
    let (pos, ModelEntry::Set { value, .. }) = property? else { return None };
    let ExprKind::Seq(items) = &value.kind else { return None };
    Some((pos, one(items.iter())?))
}

fn declaration<'a>(file: &'a File, path: &Path) -> Option<&'a FnItem> {
    let (owner, name) = match path.segments.as_slice() {
        [f] => (None, f),
        [ty, f] => (Some(&ty.text), f),
        _ => return None,
    };
    let functions = file.items.iter().flat_map(|item| match item {
        Item::Fn(f) if owner.is_none() => std::slice::from_ref(f),
        Item::Impl(i) if owner == Some(&i.ty.text) => i.items.as_slice(),
        _ => &[],
    });
    let f = one(functions.filter(|f| f.name.text == name.text))?;
    (f.kind == FnKind::Fn).then_some(f)
}

fn returns(f: &FnItem, name: &str) -> bool {
    matches!(&f.ret.kind,TypeExprKind::Path(p,args) if p.text()==name && args.is_empty())
}

fn span(s: spock_syntax::Span) -> Span {
    Span { file: 0, lo: s.lo, hi: s.hi }
}

fn predicate(file: &File, program: &Program, e: &Expr, id: FnId) -> Option<Span> {
    let ExprKind::Path(path) = &e.kind else { return None };
    let decl = declaration(file, path)?;
    let f = program.fns.get(id.index())?;
    (returns(decl, "Bool")
        && matches!((&decl.self_param, decl.params.as_slice()), (Some(_), []) | (None, [_]))
        && f.name == path.text()
        && f.span == span(decl.span)
        && f.params == 1
        && program.tys.get(f.locals.first()?.ty.index())? == &Type::Def(program.state)
        && program.tys.get(f.ret.index())? == &Type::Bool)
        .then_some(f.span)
}

struct Written<'a> {
    position: usize,
    entry: &'a Expr,
    name: String,
    changes: u32,
    trigger: &'a Expr,
    goal: &'a Expr,
}

fn written<'a>(file: &'a File, selected: &str) -> Option<Written<'a>> {
    if !local(file) {
        return None;
    }
    let (position, entry) = effective(file, selected)?;
    let (name, root) = match &entry.kind {
        ExprKind::Within { .. } => ("property 1".to_owned(), entry),
        ExprKind::Path(path) => {
            let f = declaration(file, path)?;
            if !returns(f, "Temporal")
                || f.self_param.is_some()
                || !f.params.is_empty()
                || !f.body.stmts.is_empty()
            {
                return None;
            }
            (path.text(), f.body.tail.as_ref())
        }
        _ => return None,
    };
    // The parser accepts only a literal converted with u32::try_from.
    let ExprKind::Within { changes, body } = &root.kind else { return None };
    let ExprKind::Call { callee, args } = &body.tail.kind else { return None };
    let ExprKind::Path(op) = &callee.kind else { return None };
    let [p, q] = args.as_slice() else { return None };
    if !body.stmts.is_empty() || op.text() != "leads_to" || p.name.is_some() || q.name.is_some() {
        return None;
    }
    Some(Written { position, entry, name, changes: *changes, trigger: &p.value, goal: &q.value })
}

fn bind(
    file: &File,
    selected: &str,
    site: &Written<'_>,
    program: &Program,
) -> Option<PropertyOccurrence> {
    let model = &program.model;
    let property = model.properties.first()?;
    if model.name != selected
        || program.files.len() != 1
        || model.properties.len() != 1 + model.refinements.len()
        || property.span != span(site.entry.span)
        || property.name != site.name
    {
        return None;
    }
    let (p, q, k) = spock_engine::fair_deadline::query(program)?;
    let from = predicate(file, program, site.trigger, p)?;
    let to = predicate(file, program, site.goal, q)?;
    (from != to && k == site.changes)
        .then_some(PropertyOccurrence { position: site.position, index: 0 })
}

pub(super) fn load(
    source: &str,
    path: &str,
    selected: &str,
) -> Result<(Program, PropertyOccurrence), String> {
    let file = spock_syntax::parse(source).map_err(|e| e.message)?;
    let site = written(&file, selected)
        .ok_or("expected a single local within(k) { leads_to(P, Q) } property")?;
    let loaded = spock_types::lower_with_expect(&file, path, Some(selected))
        .map_err(|errors| errors.into_iter().map(|e| e.message).collect::<Vec<_>>().join(", "))?;
    let occurrence = bind(&file, selected, &site, &loaded.program)
        .ok_or("fair deadline source and typed query disagree")?;
    Ok((loaded.program, occurrence))
}

#[cfg(test)]
mod tests {
    use super::*;

    const DIRECT: &str = "within(1) { leads_to(Lamp::dark, Lamp::lit) }";
    const LOOKALIKE: &str = "always(Lamp::dark ==> within(1) { inevitably(Lamp::lit) })";

    fn source(body: &str, entry: &str) -> String {
        format!(
            r#"
        struct Lamp {{ on: Bool }}
        impl Lamp {{
            action init() -> Lamp {{ Lamp {{ on: false }} }}
            action next(self) -> Lamp {{ Self {{ on: true }} }}
            fn dark(self) -> Bool {{ !self.on }}
            fn lit(self) -> Bool {{ self.on }}
        }}
        fn reply() -> Temporal {{ {body:80} }}
        model base {{
            init = Lamp::init;
            properties = {entry};
            next = Lamp::next;
            fairness = [weakly_fair(Lamp::next)];
        }}
        model m {{ ..base; }}
        "#
        )
    }

    fn read(text: &str) -> Result<(Program, PropertyOccurrence), String> {
        load(text, "lamp.spock", "m")
    }

    #[test]
    fn changed_writer_keeps_position_and_invalidates_the_inherited_site() {
        let original = source(DIRECT, "[reply]");
        let changed =
            original.replace("..base;", "..base; next = Lamp::next; properties = [reply];");
        let (program, site) = read(&original).unwrap();
        let (updated, occurrence) = read(&changed).unwrap();
        assert_eq!(site, PropertyOccurrence { position: 1, index: 0 });
        assert_eq!(site, occurrence);
        assert_ne!(program.model.properties[0].span, updated.model.properties[0].span);
        let file = spock_syntax::parse(&changed).unwrap();
        let writer = written(&file, "m").unwrap();
        assert_eq!(bind(&file, "m", &writer, &program), None);
    }

    #[test]
    fn identical_ir_and_site_do_not_admit_a_handwritten_implication() {
        let (program, _) = read(&source(DIRECT, "[reply]")).unwrap();
        let text = source(LOOKALIKE, "[reply]");
        let file = spock_syntax::parse(&text).unwrap();
        let other = spock_types::lower_with_expect(&file, "lamp.spock", Some("m")).unwrap();
        assert_eq!(program.model.properties, other.program.model.properties);
        assert!(written(&file, "m").is_none());
        assert!(read(&text).is_err());
    }

    #[test]
    fn ordered_typed_predicates_and_bound_must_agree() {
        let (original, _) = read(&source(DIRECT, "[reply]")).unwrap();
        for body in [
            "within(2) { leads_to(Lamp::dark, Lamp::lit) }",
            "within(1) { leads_to(Lamp::lit, Lamp::dark) }",
        ] {
            let text = source(body, "[reply]");
            let (updated, site) = read(&text).unwrap();
            assert_eq!(original.model.properties[0].span, updated.model.properties[0].span);
            let file = spock_syntax::parse(&text).unwrap();
            let parsed = written(&file, "m").unwrap();
            assert_eq!(bind(&file, "m", &parsed, &updated), Some(site));
            assert_eq!(bind(&file, "m", &parsed, &original), None);
        }
    }

    #[test]
    fn inline_bounds_use_the_full_u32_range() {
        for k in [0, u32::MAX] {
            let entry = format!("[within({k}) {{ leads_to(Lamp::dark, Lamp::lit) }}]");
            let (p, _) = read(&source(LOOKALIKE, &entry)).unwrap();
            assert_eq!(spock_engine::fair_deadline::query(&p).unwrap().2, k);
        }
        for bad in ["-1", "4294967296"] {
            assert!(
                read(&source(&DIRECT.replace("(1)", &format!("({bad})")), "[reply]"))
                    .unwrap_err()
                    .contains("integer literal")
            );
        }
    }

    #[test]
    fn only_a_single_direct_local_property_is_admitted() {
        let plain = source(DIRECT, "[reply]");
        assert!(read(&plain).is_ok());
        for text in [
            source(DIRECT, "reply"),
            source(DIRECT, "[reply()]"),
            source(DIRECT, "[reply, reply]"),
            source(DIRECT, "[alias]") + " fn alias() -> Temporal { reply }",
            source(DIRECT, "[reply]") + " fn reply() -> Temporal { always(Lamp::lit) }",
            source("within(1) { within(1) { leads_to(Lamp::dark, Lamp::lit) } }", "[reply]"),
            source("{ within(1) { leads_to(Lamp::dark, Lamp::lit) } }", "[reply]"),
            source("within(1) { leads_to(Lamp::lit, Lamp::lit) }", "[reply]"),
            source("within(1) { leads_to(fn(s: Lamp) { !s.on }, Lamp::lit) }", "[reply]"),
            format!("use other::reply as imported; {plain}"),
            plain.replace("..base;", "..base; properties = [reply]; properties = [reply];"),
            plain.replace("..base;", "..m; properties = [reply];"),
            plain.replace("..base;", "..base; constraints = [];"),
        ] {
            assert!(read(&text).is_err(), "{text}");
        }
    }
}
