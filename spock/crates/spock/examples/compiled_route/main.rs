//! Standalone source-routing experiment. No checker process or verdict.
#![deny(warnings)]

pub mod route;

use crate::route::{Expectation, Refusal};
use spock_ir::Program;
use spock_syntax::ast::File;
use spock_types::{Constants, Disk, Entry, FileIdentity, FileIdentityError, Files, SourceRoot};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::io::{self, Read};
use std::process::ExitCode;

// Same aggregate source budget as compiled_source (three quarters of a 64 MiB request).
const MAX_SOURCE_BYTES: usize = (64 << 20) * 3 / 4;

// Only used to exercise the example. The live caller already has its own
// capture. Cache even negative path lookups for the importer's item fallback.
#[derive(Default)]
struct Capture {
    identities: RefCell<HashMap<String, Option<FileIdentity>>>,
    sources: RefCell<HashMap<String, String>>,
    size: Cell<usize>,
    frozen: bool,
}

impl Files for Capture {
    fn read(&self, path: &str) -> Result<String, String> {
        if let Some(text) = self.sources.borrow().get(path) {
            return Ok(text.clone());
        }
        if self.frozen {
            return Err("uncaptured source".into());
        }
        let remaining = MAX_SOURCE_BYTES - self.size.get();
        let mut text = String::new();
        std::fs::File::open(path)
            .and_then(|file| file.take(remaining as u64 + 1).read_to_string(&mut text))
            .map_err(|e| e.to_string())?;
        if text.len() > remaining {
            return Err("source exceeds request limit".into());
        }
        self.size.set(self.size.get() + text.len());
        self.sources.borrow_mut().insert(path.into(), text.clone());
        Ok(text)
    }

    fn identity(&self, path: &str) -> Result<FileIdentity, FileIdentityError> {
        if let Some(id) = self.identities.borrow().get(path) {
            return id.clone().ok_or_else(|| FileIdentityError::Canonicalize {
                path: path.into(),
                source: io::ErrorKind::NotFound.into(),
            });
        }
        if self.frozen {
            return Err(FileIdentityError::Canonicalize {
                path: path.into(),
                source: io::Error::other("uncaptured path"),
            });
        }
        let result = Disk.identity(path);
        self.identities.borrow_mut().insert(path.into(), result.as_ref().ok().cloned());
        result
    }
}

struct Snapshot {
    entry: String,
    source: String,
    root: SourceRoot,
    ast: File,
    files: Capture,
}

impl Snapshot {
    fn read(entry: &str) -> Result<Self, String> {
        let mut files = Capture::default();
        let source = files.read(entry)?;
        let root = SourceRoot::infer_on_disk(entry).map_err(|e| e.to_string())?;
        let ast = spock_syntax::parse(&source).map_err(|e| e.message)?;
        let used = spock_types::used_files(&ast, entry, &root, &files).map_err(|e| e.message)?;
        files.frozen = true;
        if used.len() + 1 != files.sources.borrow().len() {
            return Err("unresolved file".into());
        }
        Ok(Self { entry: entry.into(), source, root, ast, files })
    }

    fn lower(&self, model: &str) -> Result<Program, String> {
        let input =
            Entry { path: &self.entry, source: &self.source, root: &self.root, files: &self.files };
        spock_types::load_parsed(&self.ast, input, Some(model), Constants::Bound)
            .map(|l| l.program)
            .map_err(|e| format!("{e:?}"))
    }

    fn predict(&self, model: &str) -> Result<Expectation, Refusal> {
        let selected = route::select(&self.ast, model)?;
        let program = self.lower(model).map_err(|_| Refusal::Lowering)?;
        selected.bind(&program)
    }
}

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args().collect();
    let [_, entry, model] = args.as_slice() else {
        eprintln!("usage: compiled_route ENTRY MODEL");
        return ExitCode::FAILURE;
    };
    let snapshot = match Snapshot::read(entry) {
        Ok(value) => value,
        Err(e) => {
            eprintln!("source error: {e}");
            return ExitCode::FAILURE;
        }
    };
    match snapshot.predict(model) {
        Ok(plan) => {
            println!("{:?} {:?} {:?}", plan.version(), plan.scope(), plan.duties());
            ExitCode::SUCCESS
        }
        Err(reason) => {
            eprintln!("refused {reason:?}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::Snapshot;
    use crate::route::{
        self, Duty, Envelope, Expectation, Label, Listing, Refusal, Scope, Version,
    };
    use sha2::{Digest, Sha256};

    const CUTS: &str = "tests/fixtures/compiled/language_pairs/last/cuts.spock";
    const PILOT: &str = "tests/fixtures/compiled/language_coverage/pilot.spock";
    const BASE: &[Duty] = &[Duty::Step, Duty::Invariant(0), Duty::Deadlock];

    fn label(key: Listing, position: usize, method: &str) -> Label {
        Label { key, position, method: method.into() }
    }

    fn scratch(source: &str) -> Snapshot {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("control.spock");
        std::fs::write(&path, source).unwrap();
        Snapshot::read(path.to_str().unwrap()).unwrap()
        // Dropping the directory also makes a later read impossible.
    }

    fn expect(
        s: &Snapshot,
        model: &str,
        version: Version,
        scope: Scope,
        duties: &[Duty],
    ) -> Expectation {
        let got = s.predict(model).unwrap();
        assert_eq!((got.version(), got.scope(), got.duties()), (version, &scope, duties));
        println!("PASS {model} expected=actual {version:?} {scope:?} {duties:?}");
        got
    }

    fn refuse(s: &Snapshot, model: &str, why: Refusal) {
        assert_eq!(s.predict(model).unwrap_err(), why, "{model}");
        println!("PASS {model} expected=actual {why:?}");
    }

    #[test]
    fn checkpoint() {
        let cuts = Snapshot::read(CUTS).unwrap();
        expect(&cuts, "base", Version::Plain, Scope::Full, BASE);
        expect(
            &cuts,
            "step_cut_ok",
            Version::Filtered,
            Scope::FullConstrained(vec![label(Listing::StepConstraints, 3, "descending")]),
            BASE,
        );
        let pilot = Snapshot::read(PILOT).unwrap();
        refuse(
            &pilot,
            "step",
            Refusal::ReservedStep(vec![label(Listing::StepProperties, 2, "unit")]),
        );
        expect(
            &pilot,
            "beyond",
            Version::Filtered,
            Scope::FullConstrained(vec![label(Listing::Constraints, 2, "wider")]),
            BASE,
        );
        let extra = scratch(&format!(
            "{}
            model empty_cut {{ ..base; constraints = []; }}
            model empty_steps {{ ..base; step_properties = []; }}
            model graded {{ ..step_cut_ok; expect = ok; }}",
            cuts.source
        ));
        refuse(&extra, "empty_cut", Refusal::Empty(Listing::Constraints));
        refuse(&extra, "empty_steps", Refusal::Empty(Listing::StepProperties));
        refuse(&extra, "graded", Refusal::Omitted("expect".into()));
        let step = scratch(&format!(
            "{}
            model additional {{ ..step; properties = [State::moves]; }}
            model mixed {{ ..step; constraints = [State::low]; }}",
            pilot.source
        ));
        refuse(&step, "additional", Refusal::Omitted("properties".into()));
        refuse(&step, "mixed", Refusal::Mixed);
        println!("CHECKPOINT complete");
    }

    // Match the original compact v1 tuple including the version, not just
    // an arbitrary distinguishing token. This control uses a single file.
    fn id(s: &Snapshot, model: &str, v: Version) -> String {
        assert_eq!(s.files.sources.borrow().len(), 1);
        let digest = format!("{:x}", Sha256::digest(s.source.as_bytes()));
        let files = [(&s.entry, digest)];
        let tuple = (
            v as u8,
            &s.entry,
            files,
            model,
            serde_json::json!({}),
            (100_000, 100_000, 64 << 20, 30_000),
        );
        format!("{:x}", Sha256::digest(serde_json::to_vec(&tuple).unwrap()))
    }

    #[test]
    fn compare_before_delivery() {
        let cuts = Snapshot::read(CUTS).unwrap();
        let s = scratch(&format!("{}
            model both {{ ..step_cut_ok; constraints = [State::at_start, State::in_cycle, State::at_start]; }}
            model revised {{ ..both; step_constraints = State::successor; }}",cuts.source));
        let model = "revised";
        let labels = vec![
            label(Listing::StepConstraints, 3, "successor"),
            label(Listing::Constraints, 4, "at_start"),
            label(Listing::Constraints, 4, "in_cycle"),
            label(Listing::Constraints, 4, "at_start"),
        ];
        let scope = Scope::FullConstrained(labels.clone());
        let plan = expect(&s, model, Version::Filtered, scope.clone(), BASE);
        let request = id(&s, model, Version::Filtered);
        let good = Envelope {
            version: 2,
            request_id: &request,
            model,
            statement: "SourceStatementV11.Claim",
            scope: &scope,
            duties: BASE,
        };
        assert_eq!(plan.compare(&request, &good), Ok(()));
        println!("PASS matching envelope");
        let reject = |reply: Envelope<'_>, reason: Refusal| {
            assert_eq!(plan.compare(&request, &reply).unwrap_err(), reason);
            println!("PASS envelope expected=actual {reason:?}");
        };
        let mut renamed = labels.clone();
        renamed[0].method = "other".into();
        reject(Envelope { scope: &Scope::FullConstrained(renamed), ..good }, Refusal::Method);
        let mut reordered = labels.clone();
        reordered.rotate_left(1);
        reject(Envelope { scope: &Scope::FullConstrained(reordered), ..good }, Refusal::Order);
        let mut swapped = labels.clone();
        swapped.swap(1, 2);
        reject(Envelope { scope: &Scope::FullConstrained(swapped), ..good }, Refusal::Order);
        let mut stale = labels.clone();
        stale[0].method = "descending".into();
        reject(Envelope { scope: &Scope::FullConstrained(stale), ..good }, Refusal::StaleInherited);
        let mut short = labels;
        short.pop();
        reject(Envelope { scope: &Scope::FullConstrained(short), ..good }, Refusal::Length);
        reject(Envelope { scope: &Scope::Full, ..good }, Refusal::Scope);
        let plain = id(&s, model, Version::Plain);
        assert_ne!(plain, request);
        let forged = Envelope { version: 1, request_id: &plain, scope: &Scope::Full, ..good };
        // Even granting a matching recomputed ID on both sides must fail.
        assert_eq!(plan.compare(&plain, &forged), Err(Refusal::Version));
        println!("PASS relabeled v1 and matching recomputed ID expected=actual Version");
        reject(Envelope { request_id: &plain, ..good }, Refusal::RequestId);
        reject(Envelope { model: "both", ..good }, Refusal::Model);
        reject(Envelope { statement: "StepStatementV11.Claim", ..good }, Refusal::Statement);
        reject(Envelope { duties: &[Duty::Step, Duty::Deadlock], ..good }, Refusal::Duties);
    }

    #[test]
    fn cross_check_lowering() {
        let cuts = Snapshot::read(CUTS).unwrap();
        let model = "step_cut_ok";
        let mut p = cuts.lower(model).unwrap();
        let check = |program: &spock_ir::Program, why| {
            assert_eq!(route::select(&cuts.ast, model).unwrap().bind(program).unwrap_err(), why);
            println!("PASS lowered expected=actual {why:?}");
        };
        let index = p.model.step_constraints[0].index();
        p.fns[index].name = "Foreign::descending".into();
        check(&p, Refusal::Owner);
        p.fns[index].name = "State::successor".into();
        check(&p, Refusal::Lowered(Listing::StepConstraints));
        p.model.step_constraints.clear();
        check(&p, Refusal::Lowered(Listing::StepConstraints));
        let s = scratch(&format!(
            "{} model wrong {{ ..base; constraints = [Other::at_start]; }}",
            cuts.source
        ));
        refuse(&s, "wrong", Refusal::Owner);
    }

    #[test]
    fn reject_unsupported_and_ambiguous() {
        let s = Snapshot::read("tests/fixtures/compiled/language_pairs/middle/refinement.spock")
            .unwrap();
        refuse(&s, "follows_ok", Refusal::Pending);
        let cuts = Snapshot::read(CUTS).unwrap();
        let s = scratch(&format!(
            "{}
            model future {{ ..base; future_key = true; }}
            model clash {{ ..base; constraints = []; constraints = [State::at_start]; }}
            model loop_a {{ ..loop_b; }}
            model loop_b {{ ..loop_a; }}
            model no_edges {{ ..step_cut_ok; step_constraints = []; }}
            model absent {{ ..missing; }}",
            cuts.source
        ));
        refuse(&s, "future", Refusal::Unknown("future_key".into()));
        refuse(&s, "clash", Refusal::Duplicate);
        refuse(&s, "loop_a", Refusal::Cycle);
        refuse(&s, "no_edges", Refusal::Empty(Listing::StepConstraints));
        refuse(&s, "absent", Refusal::Model);
    }

    #[test]
    fn physical_duties_and_slots() {
        let stops =
            Snapshot::read("tests/fixtures/compiled/language_coverage/stops.spock").unwrap();
        expect(
            &stops,
            "within_limit_ok",
            Version::Plain,
            Scope::Full,
            &[Duty::Step, Duty::Invariant(0)],
        );
        expect(
            &stops,
            "no_overshoot_ok",
            Version::Plain,
            Scope::Full,
            &[Duty::Step, Duty::Invariant(0), Duty::Terminal(1), Duty::Deadlock],
        );
        let cuts = Snapshot::read(CUTS).unwrap();
        let s = scratch(&format!("const Bound: Int;
            {}
            model parent {{ const Bound = 2; init = State::init; next = State::next;
               constraints = State::at_start; step_constraints = State::successor; }}
            model child {{ ..parent; const Bound = 3; constraints = State::in_cycle; invariants = [State::small,State::small]; }}",
            cuts.source.replace("n: Int", "n: 0..=2")));
        expect(
            &s,
            "child",
            Version::Filtered,
            Scope::FullConstrained(vec![
                label(Listing::Constraints, 3, "in_cycle"),
                label(Listing::StepConstraints, 4, "successor"),
            ]),
            &[Duty::Step, Duty::Range, Duty::Invariant(1), Duty::Invariant(2), Duty::Deadlock],
        );
    }

    #[test]
    fn frozen_import() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("entry.spock");
        let module = dir.path().join("limits.spock");
        std::fs::write(
            &path,
            include_str!("../../tests/fixtures/compiled/language_coverage/listed.spock"),
        )
        .unwrap();
        std::fs::write(
            &module,
            include_str!("../../tests/fixtures/compiled/language_coverage/limits.spock"),
        )
        .unwrap();
        let s = Snapshot::read(path.to_str().unwrap()).unwrap();
        assert_eq!(s.files.sources.borrow().len(), 2);
        std::fs::remove_file(module).unwrap();
        std::fs::remove_file(path).unwrap();
        expect(&s, "listed_bound_ok", Version::Plain, Scope::Full, BASE);
        println!("PASS lowered after removing both files");
    }

    const EFFECT: &str = "
        effect Net {
            action init() -> Self;
            action send(self) -> Self;
        }
        struct Bag { n: Int }
        impl Net for Bag {
            action init() -> Bag { Bag { n: 0 } }
            action send(self) -> Bag { Bag { n: 1 - self.n } }
        }
        struct State { net: any Net }
        impl State {
            action init() -> State { let net = Net::init(); State { net } }
            action next(self) -> State { let net = self.net.send(); State { net } }
            fn ok(self) -> Bool { true }
        }
        model m {
            type Net = Bag;
            init = State::init;
            next = State::next;
            invariants = [State::ok];
        }";

    #[test]
    fn effect_binding() {
        let s = scratch(EFFECT);
        assert!(s.lower("m").unwrap().has_ops());
        refuse(&s, "m", Refusal::Omitted("type".into()));
    }

    #[test]
    fn interface_binding() {
        // The old spelling is rejected by the parser. Exercise the actual
        // interface AST exposed to tools by the front end.
        let old = EFFECT.replacen("effect Net", "interface Net", 1);
        let err = spock_syntax::parse(&old).unwrap_err();
        assert!(err.message.contains("an interface is an effect now"));
        let mut s = scratch(EFFECT);
        s.ast = spock_types::lift_effect_traits(&s.ast).unwrap();
        assert!(s.ast.items.iter().any(|i| matches!(i, spock_syntax::ast::Item::Interface(_))));
        assert!(s.lower("m").unwrap().has_ops());
        refuse(&s, "m", Refusal::Omitted("type".into()));
    }

    #[test]
    fn trait_binding() {
        let s = scratch(&EFFECT.replacen("effect Net", "trait Net", 1));
        assert!(!s.lower("m").unwrap().traits.is_empty());
        refuse(&s, "m", Refusal::Omitted("type".into()));
    }

    #[test]
    fn filtered_import() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("entry.spock");
        let listed = include_str!("../../tests/fixtures/compiled/language_coverage/listed.spock");
        let source = listed.replacen(
            "invariants = [State::listed_bound];",
            "invariants = [State::listed_bound]; constraints = [State::listed_bound];",
            1,
        );
        std::fs::write(&path, source).unwrap();
        std::fs::write(
            dir.path().join("limits.spock"),
            include_str!("../../tests/fixtures/compiled/language_coverage/limits.spock"),
        )
        .unwrap();
        let s = Snapshot::read(path.to_str().unwrap()).unwrap();
        assert_eq!(s.lower("listed_bound_ok").unwrap().model.constraints.len(), 1);
        refuse(&s, "listed_bound_ok", Refusal::LinkedFilters);
    }

    #[test]
    fn local_spec_checkpoint() {
        let s = Snapshot::read("../../specs/increment_abstract.spock").unwrap();
        let program = s.lower("two_threads").unwrap();
        assert!(!program.model.deadlock);
        let plan = s.predict("two_threads").unwrap();
        assert_eq!(plan.scope(), &Scope::Full);
        println!("PASS row 186 {:?}", plan.duties());
    }

    #[test]
    fn spec_binds_both_local_actions() {
        let s = Snapshot::read("tests/fixtures/compiled/language_coverage/settings.spock").unwrap();
        for model in ["stays_small_ok", "stays_small_bad"] {
            expect(&s, model, Version::Plain, Scope::Full, BASE);
        }
        let mut p = s.lower("stays_small_bad").unwrap();
        let check = |p: &spock_ir::Program| {
            let selected = route::select(&s.ast, "stays_small_bad").unwrap();
            assert_eq!(selected.bind(p).unwrap_err(), Refusal::Endpoint);
        };
        let next = p.model.next;
        p.model.next = s.lower("stays_small_ok").unwrap().model.next;
        check(&p);
        p.model.next = next;
        let init = p.model.init;
        p.model.init = s.lower("initial_bound_ok").unwrap().model.init;
        check(&p);
        p.model.init = init;
        p.actions[next.index()].span.lo += 1;
        check(&p);
    }

    #[test]
    fn spec_positions_after_inheritance_and_binding() {
        let s = scratch(&format!(
            "const K: Int = 2;
            {}
            spec first {{ next = State::next; init = State::init; }}
            spec second {{ init = State::init; next = State::next; }}
            model parent {{ ..state_cut_ok; spec = first; step_constraints = [State::descending]; }}
            model child {{ ..parent; spec = second; constraints = [State::in_cycle]; }}",
            Snapshot::read(CUTS).unwrap().source
        ));
        // K, invariants, constraints, init, next, step_constraints.
        let mut labels = vec![
            label(Listing::Constraints, 2, "in_cycle"),
            label(Listing::StepConstraints, 5, "descending"),
        ];
        let plan =
            expect(&s, "child", Version::Filtered, Scope::FullConstrained(labels.clone()), BASE);
        let compare = |scope: Scope| {
            plan.compare(
                "id",
                &Envelope {
                    version: 2,
                    request_id: "id",
                    model: "child",
                    statement: "SourceStatementV11.Claim",
                    scope: &scope,
                    duties: BASE,
                },
            )
        };
        assert_eq!(compare(Scope::FullConstrained(labels.clone())), Ok(()));
        labels[0].method = "at_start".into();
        assert_eq!(compare(Scope::FullConstrained(labels.clone())), Err(Refusal::StaleInherited));
        labels[0].method = "in_cycle".into();
        labels[1].position -= 1;
        assert_eq!(compare(Scope::FullConstrained(labels)), Err(Refusal::Position));
    }

    #[test]
    fn invalid_spec_bindings() {
        let s = scratch(&format!(
            "{}
            spec fair_run {{ init = State::init; next = State::toggle; fairness = []; }}
            spec extra {{ init = State::init; next = State::toggle; deadlock = false; }}
            spec short {{ init = State::init; }}
            spec repeated {{ init = State::init; init = State::init; }}
            model absent {{ spec = missing; }}
            model before {{ init = State::other; spec = safe; }}
            model after {{ ..safe_spec_ok; next = State::jump; }}
            model conflict {{ spec = safe; fairness = []; }}
            model fair_case {{ spec = fair_run; }}
            model more {{ spec = extra; }}
            model less {{ spec = short; }}
            model twice {{ spec = repeated; }}",
            Snapshot::read("tests/fixtures/compiled/language_coverage/spec_decl.spock")
                .unwrap()
                .source
        ));
        refuse(&s, "absent", Refusal::UnknownSpec);
        for name in ["before", "after", "conflict"] {
            refuse(&s, name, Refusal::ConflictingSpec);
        }
        refuse(&s, "fair_case", Refusal::Omitted("fairness".into()));
        for name in ["more", "less", "twice"] {
            refuse(&s, name, Refusal::SpecSettings);
        }
    }

    #[test]
    fn imported_spec_is_not_local() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("entry.spock");
        std::fs::write(
            dir.path().join("library.spock"),
            include_str!("../../tests/fixtures/compiled/language_coverage/spec_decl.spock"),
        )
        .unwrap();
        std::fs::write(&path, "use library; model m { spec = library::safe; }").unwrap();
        let s = Snapshot::read(path.to_str().unwrap()).unwrap();
        refuse(&s, "m", Refusal::ImportedSpec);
    }

    #[test]
    fn filtered_beside_spec() {
        let s = scratch(
            "const K: Int = 1;
            struct State { n: Int }
            impl State {
                action init() -> State { State { n: 0 } }
                action toggle(self) -> State { State { n: 1 - self.n } }
                fn ok(self) -> Bool { self.n <= K }
            }
            spec s { init = State::init; next = State::toggle; }
            model m { init = State::init; next = State::toggle; constraints = [State::ok]; }",
        );
        assert_eq!(s.lower("m").unwrap().model.constraints.len(), 1);
        refuse(&s, "m", Refusal::LinkedFilters);
    }

    #[test]
    fn lowered_bindings_are_rejected_independently() {
        let s = Snapshot::read(CUTS).unwrap();
        let check = |p: &spock_ir::Program| {
            let selected = route::select(&s.ast, "base").unwrap();
            assert_eq!(selected.bind(p).unwrap_err(), Refusal::Omitted("type".into()));
        };
        let mut p = s.lower("base").unwrap();
        let handler = scratch(EFFECT).lower("m").unwrap();
        let op = handler.actions.iter().find_map(|a| a.op.clone()).unwrap();
        p.actions[0].op = Some(op);
        check(&p);
        p.actions[0].op = None;
        let bound = scratch(&EFFECT.replacen("effect Net", "trait Net", 1)).lower("m").unwrap();
        assert!(!bound.traits.is_empty());
        p.traits.clone_from(&bound.traits);
        check(&p);
        p.traits.clear();
        p.opaque_fields.push((0, 0));
        check(&p);
        println!("PASS bind refuses operation, trait and opaque field independently");
    }

    #[test]
    fn inherited_bindings_and_linked_step_filters() {
        let s = scratch(&format!("{EFFECT} model child {{ ..m; constraints = [State::ok]; }}"));
        assert_eq!(route::select(&s.ast, "child").err(), Some(Refusal::Omitted("type".into())));
        refuse(&s, "child", Refusal::Omitted("type".into()));
        let cuts = Snapshot::read(CUTS).unwrap();
        let linked = scratch(&format!(
            "{} spec unused {{ init = State::init; next = State::next; }}",
            cuts.source
        ));
        refuse(&linked, "step_cut_ok", Refusal::LinkedFilters);
        expect(&linked, "base", Version::Plain, Scope::Full, BASE);
    }

    #[test]
    fn deadlock_off_with_terminal() {
        let stops =
            Snapshot::read("tests/fixtures/compiled/language_coverage/stops.spock").unwrap();
        let s = scratch(&format!(
            "{} model contradictory {{ ..no_overshoot_ok; deadlock = false; }}",
            stops.source
        ));
        refuse(&s, "contradictory", Refusal::Deadlock);
        let mut p = stops.lower("within_limit_ok").unwrap();
        p.model.terminal = stops.lower("no_overshoot_ok").unwrap().model.terminal;
        let selected = route::select(&stops.ast, "within_limit_ok").unwrap();
        assert_eq!(selected.bind(&p).unwrap_err(), Refusal::Deadlock);
        println!("PASS lowered terminal with deadlock off");
    }

    #[test]
    fn substituted_method_and_forged_position() {
        let cuts = Snapshot::read(CUTS).unwrap();
        let s = scratch(&format!(
            "{} model pair {{ ..base; constraints = [State::at_start, State::in_cycle]; }}",
            cuts.source
        ));
        let plan = s.predict("pair").unwrap();
        let Scope::FullConstrained(labels) = plan.scope() else { panic!("missing filters") };
        let request = id(&s, "pair", Version::Filtered);
        let check = |actual, reason| {
            let scope = Scope::FullConstrained(actual);
            let reply = Envelope {
                version: 2,
                request_id: &request,
                model: "pair",
                statement: "SourceStatementV11.Claim",
                scope: &scope,
                duties: BASE,
            };
            assert_eq!(plan.compare(&request, &reply), Err(reason));
        };
        check(vec![labels[0].clone(), labels[0].clone()], Refusal::Method);
        let mut forged = labels.clone();
        forged[0].position = 99;
        check(forged, Refusal::Position);
        println!("PASS duplicate substitution and forged position");
    }

    #[test]
    fn capture_bounds_all_sources_and_charges_each_once() {
        use spock_types::Files;
        let dir = tempfile::tempdir().unwrap();
        let first = dir.path().join("first.spock");
        let second = dir.path().join("second.spock");
        std::fs::write(&first, "ab").unwrap();
        std::fs::write(&second, "cd").unwrap();
        let files = crate::Capture::default();
        files.size.set(crate::MAX_SOURCE_BYTES - 3);
        assert_eq!(files.read(first.to_str().unwrap()).unwrap(), "ab");
        std::fs::write(&first, "changed").unwrap();
        assert_eq!(files.read(first.to_str().unwrap()).unwrap(), "ab");
        assert_eq!(
            files.read(second.to_str().unwrap()).unwrap_err(),
            "source exceeds request limit"
        );
        std::fs::write(&second, "c").unwrap();
        assert_eq!(files.read(second.to_str().unwrap()).unwrap(), "c");
        assert_eq!(files.size.get(), crate::MAX_SOURCE_BYTES);
        println!("PASS capture aggregate limit and cached overwrite");
    }
}
