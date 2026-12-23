//! Compare VM events before the trace frontier or search can deduplicate them.
use super::*;
use spock_ir::Step;

const SOURCE: &str = include_str!("../../../../specs/tcommit.spock");

#[derive(Debug, PartialEq, Eq)]
struct Edge {
    site: u32,
    action: u32,
    args: Vec<Value>,
    fields: Vec<Value>,
}

#[derive(Debug, PartialEq, Eq)]
struct Row {
    fields: Vec<Value>,
    edges: Vec<Edge>,
    fault: Option<(String, Option<spock_ir::Span>, crate::rt::ErrorKind)>,
}

fn rows(p: &Program) -> Vec<Row> {
    let session = Session::open_on(p, &Options::default(), Backend::Vm).unwrap();
    let m = &session.model;
    let mut machines = Machines::new(m);
    let matcher = m.matcher(&[], &[]);
    let mut queue = m.initial_slots(&mut machines, 2).unwrap();
    assert_eq!(queue.len(), 1);
    let mut rows = Vec::new();
    while let Some(cur) = queue.get(rows.len()).cloned() {
        assert!(rows.len() < 64);
        let mut edges = Vec::new();
        grow(&m.store).unwrap();
        let result =
            machines.vm.run(&mut machines.heap, &m.compiled.next, &cur, &mut |_, succ, event| {
                assert!(event.overflow.is_none());
                let site = matcher.site(event.site);
                let mut words = vec![];
                args_of(site, event.regs, &mut words);
                edges.push(Edge {
                    site: event.site,
                    action: site.action,
                    args: matcher.args(event.site, &words, &cur, succ),
                    fields: matcher.fields(succ),
                });
                if !queue.iter().any(|s| s == succ) {
                    queue.push(succ.to_vec());
                }
                Ok(true)
            });
        rows.push(Row {
            fields: matcher.fields(&cur),
            edges,
            fault: result.err().map(|e| (e.message, e.span, e.kind)),
        });
    }
    rows
}

fn restore(original: &Program, candidate: &Program) -> Result<Program, spock_ir::Invalid> {
    let restored: Program =
        serde_json::from_slice(&serde_json::to_vec(candidate).unwrap()).unwrap();
    original.restore_quantified_terminal(restored)
}

#[test]
fn restored_quantified_choice_requires_original_call_sites() {
    let p = spock_types::load("input.spock", SOURCE, Some("three_rms")).unwrap();
    let q = p.quantified_terminal_choice().unwrap();
    let mut stripped = q.clone();
    stripped.terminal_calls.clear();
    let mut shifted = q.clone();
    let site = &mut shifted.terminal_calls[1];
    let arg = site.argument.as_mut().unwrap();
    assert_eq!(&SOURCE[arg.lo as usize..arg.hi as usize], "rm");
    arg.lo = site.receiver.hi + 1;
    arg.hi = arg.lo + 2;
    assert_eq!(&SOURCE[arg.lo as usize..arg.hi as usize], "de");
    // Both are structurally valid in isolation. The original IR is essential.
    stripped.validate().unwrap();
    shifted.validate().unwrap();
    let accepted = [restore(&p, &stripped).is_ok(), restore(&p, &shifted).is_ok()];
    assert_eq!(accepted, [false, false], "accepted stripped calls or shifted argument");
}

fn paired(path: &str, source: &str, model: &str) -> (Program, Program, Vec<Row>) {
    let p = spock_types::load(path, source, Some(model)).unwrap();
    let before = rows(&p);
    let q = p.quantified_terminal_choice().expect("identity calls under a type choice");
    let restored = restore(&p, &q).unwrap();
    assert_eq!(restored, q);
    assert_eq!(before, rows(&q));
    assert!(q.actions.iter().all(|a| !a.body.nodes().any(|s| matches!(s, Step::Bind { .. }))));
    assert_eq!(before, rows(&restored));
    assert_eq!(step_naming_ids(&p), step_naming_ids(&q));
    (p, q, before)
}

#[test]
fn every_reachable_row_and_both_enabled_decisions() {
    let (p, q, graph) = paired("tcommit.spock", SOURCE, "three_rms");
    assert_eq!(graph.len(), 34);
    assert_eq!(graph.iter().map(|r| r.edges.len()).sum::<usize>(), 93);
    // One init yield precedes the next sites. Number all syntactic leaves,
    // including disabled ones, independently of observed successful emissions.
    let mut sites = Vec::new();
    for (index, call) in q.terminal_calls.iter().enumerate() {
        let helper = &p.actions[call.target.index()];
        let count = helper.body.nodes().filter(|s| matches!(s, Step::Yield(_))).count();
        for ordinal in 0..count {
            sites.push((index, ordinal, call.target.0));
        }
    }
    for edge in graph.iter().flat_map(|r| &r.edges) {
        assert_eq!(edge.args.len(), 1);
        assert_eq!(sites[edge.site as usize - 1].2, edge.action);
    }
    if let Some(dir) = std::env::var_os("VRAI_QUANTIFIED_ROWS") {
        let state = |fields: &Vec<Value>| Value::Struct(p.state, fields.clone());
        let rows: Vec<_> = graph
            .iter()
            .map(|r| {
                let events: Vec<_> = r
                    .edges
                    .iter()
                    .map(|e| {
                        let (call, arm, _) = sites[e.site as usize - 1];
                        (call, arm, &e.args[0], state(&e.fields))
                    })
                    .collect();
                (state(&r.fields), events)
            })
            .collect();
        let path = std::path::PathBuf::from(dir).join("rows.json");
        let file = std::fs::File::create_new(path).unwrap();
        serde_json::to_writer(file, &(&p, &q, rows)).unwrap();
    }
    assert!(graph.iter().all(|r| r.fault.is_none()));
    let result = crate::check_on(
        &q,
        &crate::Options { workers: 1, ..crate::Options::default() },
        Backend::Vm,
    );
    assert_eq!(result.outcome, crate::Outcome::Ok);
    assert_eq!(result.distinct, 34);
    let ready: Vec<_> = graph
        .iter()
        .filter(|r| {
            matches!(&r.fields[..], [Value::Map(xs)]
        if xs.len()==3 && xs.iter().all(|(_,v)| v.show(&p)=="Prepared"))
        })
        .collect();
    assert_eq!(ready.len(), 1);
    let edges = &ready[0].edges;
    assert_eq!(edges.len(), 6);
    for (i, e) in edges.iter().enumerate() {
        let rm = i / 2;
        assert_eq!(p.actions[e.action as usize].name, "State::decide");
        assert_eq!(e.args[0].show(&p), format!("r{}", rm + 1));
        let [Value::Map(xs)] = &e.fields[..] else { panic!() };
        assert_eq!(xs[rm].1.show(&p), ["Committed", "Aborted"][i % 2]);
    }
    println!(
        "{} rows, {} ordered emissions, all enabled: {edges:?}",
        graph.len(),
        graph.iter().map(|r| r.edges.len()).sum::<usize>()
    );
}

#[test]
fn duplicates_and_first_fault_are_observable() {
    let ready = SOURCE.replace("rm -> Working", "rm -> Prepared");
    let duplicate = ready.replace("rm, Aborted", "rm, Committed");
    let (_, _, graph) = paired("duplicate.spock", &duplicate, "three_rms");
    assert_eq!(graph[0].edges.len(), 6);
    for pair in graph[0].edges.chunks_exact(2) {
        assert_eq!(pair[0].fields, pair[1].fields);
        assert_ne!(pair[0].site, pair[1].site);
    }
    for (prefix, expr, replacement) in [
        (0, "self.can_commit()", "(1 / 0 == 0)"),
        (1, "self.not_committed()", "(1 / 0 == 0)"),
        (0, "rm, Committed)", "rm, if 1 / 0 == 0 { Committed } else { Working })"),
        (1, "rm, Aborted)", "rm, if 1 / 0 == 0 { Aborted } else { Working })"),
    ] {
        let source = ready.replace(expr, replacement);
        let (_, _, graph) = paired("fault.spock", &source, "three_rms");
        assert_eq!(graph[0].edges.len(), prefix);
        let (msg, span, _) = graph[0].fault.as_ref().expect("division fault");
        assert!(msg.contains("zero"), "{msg}");
        let span = span.unwrap();
        assert_eq!(&source[span.lo as usize..span.hi as usize], "1 / 0");
        println!("fault after {prefix} emissions: {:?}", graph[0].fault);
    }
}

#[test]
fn reject_changed_bindings_and_restored_sites() {
    let p = spock_types::load("input.spock", SOURCE, Some("three_rms")).unwrap();
    assert!(p.terminal_choice().is_err());
    let q = p.quantified_terminal_choice().unwrap();
    let next = p.model.next.index();
    for mutation in 0..5 {
        let mut bad = q.clone();
        let Step::OneOf { local, then, .. } = &mut bad.actions[next].body else { panic!() };
        let Step::Any(bs) = then.as_mut() else { panic!() };
        match mutation {
            0 => bad.terminal_calls.swap(0, 1),
            1 => bad.terminal_calls[1].argument = None,
            2 => bad.terminal_calls[1].argument = Some(bad.terminal_calls[0].receiver),
            3 => *local = spock_ir::LocalId(0),
            _ => {
                let Step::Any(arms) = &mut bs[1] else { panic!() };
                arms.reverse();
            }
        }
        let restored: Program = serde_json::from_slice(&serde_json::to_vec(&bad).unwrap()).unwrap();
        assert!(restored.validate().is_err(), "mutation {mutation}");
    }
    let changed = SOURCE.replace("self.decide(rm)", "self.decide(if rm == rm { rm } else { rm })");
    let altered = spock_types::load("input.spock", &changed, Some("three_rms")).unwrap();
    assert!(altered.quantified_terminal_choice().is_err());
}

#[test]
fn independent_three_way_helper_preserves_disabled_middle_site() {
    let src = r#"
        type Key;
        struct Counter { n: Int, }
        impl Counter {
            action init() -> Counter { Counter { n: 0 } }
            action emit(self, k: Key) -> Counter {
                any {
                    { require self.n == 0; Self { n: 1 } },
                    { require self.n == 1; Self { n: 0 } },
                    { require self.n == 0; Self { n: 1 } },
                }
            }
            action next(self) -> Counter {
                any key: Key { any { self.emit(key), self.emit(key) } }
            }
        }
        model small {
            type Key = {a, b};
            init = Counter::init;
            next = Counter::next;
            deadlock = false;
        }
    "#;
    let (_, q, graph) = paired("counter.spock", src, "small");
    assert_eq!(graph.len(), 2);
    assert_ne!(q.terminal_calls[0].call, q.terminal_calls[1].call);
    assert_eq!(graph[0].edges.len(), 8);
    assert_eq!(graph[1].edges.len(), 4);
    assert!(graph.iter().all(|r| r.fault.is_none()));
}
