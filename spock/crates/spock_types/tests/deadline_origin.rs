//! F0030: what a single bounded response needs from the source, beyond its branch tree.
#![cfg(feature = "experimental-certified-run")]

use spock_ir::{BranchFormula as B, BranchOp as Op, FnId, Program, Span, Temporal, Type};
use spock_syntax::ast::{
    Expr, ExprKind, File, FnItem, FnKind, Item, ModelEntry, Path, TypeExprKind,
};
use spock_syntax::parse;
use spock_types::{Loaded, TemporalSource, lower_with_expect};

#[derive(Debug, PartialEq, Eq)]
struct Deadline<'a> {
    changes: u32,
    trigger: &'a str,
    goal: &'a str,
}

fn unique<T>(mut items: impl Iterator<Item = T>) -> Option<T> {
    let first = items.next()?;
    items.next().is_none().then_some(first)
}

fn at_entry(span: spock_syntax::Span) -> Span {
    Span { file: 0, lo: span.lo, hi: span.hi }
}

// Only follow the nearest properties setting. Looking up a span anywhere in the
// file would also accept a shadowed parent or an unrelated model's property.
fn property<'a>(file: &'a File, mut selected: &'a str) -> Option<&'a Expr> {
    for _ in 0..file.items.len() {
        let model = unique(file.items.iter().filter_map(|item| match item {
            Item::Model(m) if m.name.text == selected => Some(m),
            _ => None,
        }))?;
        let mut settings = model.entries.iter().filter_map(|entry| match entry {
            ModelEntry::Set { key, value, .. } if key.text == "properties" => Some(value),
            _ => None,
        });
        if let Some(value) = settings.next() {
            if settings.next().is_some() {
                return None;
            }
            return match &value.kind {
                ExprKind::Seq(items) => unique(items.iter()),
                _ => Some(value),
            };
        }
        selected = &model.base.as_ref()?.text;
    }
    None
}

// No module, alias, trait or generic resolution. Only direct local declarations.
fn local<'a>(file: &'a File, path: &Path) -> Option<&'a FnItem> {
    let (owner, name) = match path.segments.as_slice() {
        [name] => (None, name),
        [ty, name] => (Some(&ty.text), name),
        _ => return None,
    };
    let functions = file.items.iter().flat_map(|item| match item {
        Item::Fn(f) if owner.is_none() => std::slice::from_ref(f),
        Item::Impl(i) if Some(&i.ty.text) == owner => i.items.as_slice(),
        _ => &[],
    });
    let f = unique(functions.filter(|f| f.name.text == name.text))?;
    (f.kind == FnKind::Fn && f.type_params.is_empty()).then_some(f)
}

fn predicate<'a>(file: &File, program: &'a Program, expr: &Expr, id: FnId) -> Option<&'a str> {
    let ExprKind::Path(path) = &expr.kind else { return None };
    let decl = local(file, path)?;
    let f = program.fns.get(id.index())?;
    (f.name == path.text()
        && f.span == at_entry(decl.span)
        && f.params == 1
        && program.tys.get(f.locals.first()?.ty.index())? == &Type::Def(program.state)
        && program.tys.get(f.ret.index())? == &Type::Bool)
        .then_some(f.name.as_str())
}

fn bind<'a>(
    file: &File,
    selected: &str,
    position: usize,
    loaded: &'a Loaded,
) -> Option<Deadline<'a>> {
    let program = &loaded.program;
    let model = &program.model;
    if model.name != selected
        || program.files.len() != 1
        || file.items.iter().any(|item| match item {
            Item::Struct(_) | Item::Model(_) | Item::Fn(_) => false,
            Item::Impl(i) => {
                i.trait_path.is_some() || !i.type_params.is_empty() || !i.ty_args.is_empty()
            }
            _ => true,
        })
    {
        return None;
    }
    let [prop] = model.properties.as_slice() else { return None };
    let [site] = loaded.temporal_sources.as_slice() else { return None };
    let written = property(file, selected)?;
    if position != 0 || prop.span != at_entry(written.span) {
        return None;
    }
    let root = match (site, &written.kind) {
        (TemporalSource::Named(span), ExprKind::Path(path))
            if *span == prop.span && path.text() == prop.name =>
        {
            let f = local(file, path)?;
            let TypeExprKind::Path(ret, args) = &f.ret.kind else { return None };
            if ret.text() != "Temporal"
                || !args.is_empty()
                || f.self_param.is_some()
                || !f.params.is_empty()
                || !f.body.stmts.is_empty()
            {
                return None;
            }
            f.body.tail.as_ref()
        }
        (TemporalSource::Inline(span), ExprKind::Within { .. }) if *span == prop.span => written,
        _ => return None,
    };

    let ExprKind::Within { changes, body } = &root.kind else { return None };
    let ExprKind::Call { callee, args } = &body.tail.kind else { return None };
    let ExprKind::Path(op) = &callee.kind else { return None };
    let [p, q] = args.as_slice() else { return None };
    if !body.stmts.is_empty() || op.text() != "leads_to" || p.name.is_some() || q.name.is_some() {
        return None;
    }

    let Temporal::Branch(tree) = &prop.formula else { return None };
    let B::Paths(Op::Always(None), implication) = tree.as_ref() else { return None };
    let B::Implies(lhs, rhs) = implication.as_ref() else { return None };
    let B::Paths(Op::Inevitably(Some(k)), goal) = rhs.as_ref() else { return None };
    let (B::State(trigger), B::State(goal)) = (lhs.as_ref(), goal.as_ref()) else { return None };
    if changes != k || trigger == goal {
        return None;
    }
    Some(Deadline {
        changes: *k,
        trigger: predicate(file, program, &p.value, *trigger)?,
        goal: predicate(file, program, &q.value, *goal)?,
    })
}

fn load(source: &str, selected: &str) -> (File, Loaded) {
    let file = parse(source).unwrap();
    let loaded = lower_with_expect(&file, "example.spock", Some(selected)).unwrap();
    (file, loaded)
}

const RESPONSE: &str = "within(1) { leads_to(Lamp::dark, Lamp::lit) }";
const HANDWRITTEN: &str = "always(Lamp::dark ==> within(1) { inevitably(Lamp::lit) })";

// Keep the setting at precisely the same byte range when replacing the named body.
fn example(body: &str, properties: &str) -> String {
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
        model m {{ init = Lamp::init; next = Lamp::next; properties = [{properties}]; }}
    "#
    )
}

#[test]
fn both_real_models_use_the_same_named_setting() {
    let source = include_str!("files/deadline.spock");
    let sites = ["deadline_ok", "deadline_bad"].map(|name| {
        let (file, loaded) = load(source, name);
        let [TemporalSource::Named(span)] = loaded.temporal_sources.as_slice() else { panic!() };
        assert_eq!(loaded.program.model.properties[0].name, "State::quick");
        assert_eq!(
            bind(&file, name, 0, &loaded),
            Some(Deadline { changes: 1, trigger: "State::start", goal: "State::done" })
        );
        *span
    });
    assert_eq!(sites[0], sites[1]);
}

#[test]
fn inline_bounds_are_literal_unsigned_changes() {
    for changes in [0, 1, u32::MAX] {
        let inline = format!("within({changes}) {{ leads_to(Lamp::dark, Lamp::lit) }}");
        let (file, loaded) = load(&example(HANDWRITTEN, &inline), "m");
        assert!(matches!(loaded.temporal_sources[..], [TemporalSource::Inline(_)]));
        assert_eq!(
            bind(&file, "m", 0, &loaded),
            Some(Deadline { changes, trigger: "Lamp::dark", goal: "Lamp::lit" })
        );
    }
}

#[test]
fn out_of_range_bounds_are_parser_refusals() {
    for bound in ["-1", "4294967296"] {
        let inline = format!("within({bound}) {{ leads_to(Lamp::dark, Lamp::lit) }}");
        let error = parse(&example(RESPONSE, &inline)).unwrap_err();
        assert_eq!(error.message, "within(k) needs an integer literal from 0 to 4294967295");
    }
}

#[test]
fn handwritten_implication_has_the_same_lowered_property_but_no_deadline_origin() {
    let (file, genuine) = load(&example(RESPONSE, "reply"), "m");
    let (other, handwritten) = load(&example(HANDWRITTEN, "reply"), "m");
    assert_eq!(genuine.program.model.properties, handwritten.program.model.properties);
    for loaded in [&genuine, &handwritten] {
        let [TemporalSource::Named(span)] = loaded.temporal_sources.as_slice() else { panic!() };
        assert_eq!(*span, genuine.program.model.properties[0].span);
    }
    assert_eq!(
        bind(&file, "m", 0, &genuine),
        Some(Deadline { changes: 1, trigger: "Lamp::dark", goal: "Lamp::lit" })
    );
    assert_eq!(bind(&other, "m", 0, &handwritten), None);
    assert_eq!(bind(&other, "m", 0, &genuine), None);
    let (inline, loaded) = load(&example(RESPONSE, HANDWRITTEN), "m");
    assert_eq!(
        loaded.program.model.properties[0].formula,
        genuine.program.model.properties[0].formula
    );
    assert_eq!(bind(&inline, "m", 0, &loaded), None);
}

#[test]
fn same_site_does_not_authorize_a_different_bound_or_predicate_order() {
    let (file, genuine) = load(&example(RESPONSE, "reply"), "m");
    for changed in [
        "within(2) { leads_to(Lamp::dark, Lamp::lit) }",
        "within(1) { leads_to(Lamp::lit, Lamp::dark) }",
    ] {
        let (other, lowered) = load(&example(changed, "reply"), "m");
        assert_eq!(
            genuine.program.model.properties[0].span,
            lowered.program.model.properties[0].span
        );
        assert!(bind(&other, "m", 0, &lowered).is_some());
        assert_eq!(bind(&other, "m", 0, &genuine), None);
        assert_eq!(bind(&file, "m", 0, &lowered), None);
    }
}

#[test]
fn inherited_site_is_stale_after_an_override_even_with_the_same_formula() {
    let base = example(RESPONSE, "reply");
    let (_, inherited) = load(&format!("{base} model child {{ ..m; }}"), "child");
    let (file, child) =
        load(&format!("{base} model child {{ ..m; properties = [reply]; }}"), "child");
    let old = &inherited.program.model.properties[0];
    let new = &child.program.model.properties[0];
    assert_eq!(old.formula, new.formula);
    assert_ne!(old.span, new.span);
    assert!(bind(&file, "child", 0, &child).is_some());
    assert_eq!(bind(&file, "child", 0, &inherited), None);
    assert_eq!(bind(&file, "m", 0, &child), None);
    assert_eq!(bind(&file, "child", 1, &child), None);
    let (other, overridden) =
        load(&format!("{base} model child {{ ..m; properties = [{HANDWRITTEN}]; }}"), "child");
    assert_eq!(old.formula, overridden.program.model.properties[0].formula);
    assert_eq!(bind(&other, "child", 0, &overridden), None);

    let mut stale = child;
    stale.temporal_sources = inherited.temporal_sources;
    assert_eq!(bind(&file, "child", 0, &stale), None);
    stale.temporal_sources = vec![TemporalSource::Inline(stale.program.model.properties[0].span)];
    assert_eq!(bind(&file, "child", 0, &stale), None);
}

#[test]
fn aliases_mixed_properties_and_repeated_predicates_are_unsupported() {
    let source = example(RESPONSE, "alias");
    let (file, alias) = load(&format!("{source} fn alias() -> Temporal {{ reply }}"), "m");
    assert_eq!(bind(&file, "m", 0, &alias), None);
    for properties in ["reply, always(Lamp::lit)", "within(1) { leads_to(Lamp::dark, Lamp::dark) }"]
    {
        let (file, loaded) = load(&example(RESPONSE, properties), "m");
        assert_eq!(bind(&file, "m", 0, &loaded), None);
    }
}

#[test]
fn no_guessing_among_local_definitions_or_imports() {
    let source = example(RESPONSE, "reply");
    let (_, loaded) = load(&source, "m");
    for extra in ["fn reply() -> Temporal { always(Lamp::lit) }", "use other::reply as imported;"] {
        let file = parse(&format!("{source} {extra}")).unwrap();
        assert_eq!(bind(&file, "m", 0, &loaded), None);
    }
}
