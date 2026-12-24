//! P0. Each experimental flag admits only its own syntax, whichever other flags are on.
//!
//! Run under the ordinary, ghost-only, compatibility-only and combined builds, this holds the
//! admitted set to exactly what the enabled flags name.
use spock_types::load;

struct Probe {
    name: &'static str,
    source: String,
    refusal: &'static str,
    admitted: bool,
}

fn model(state: &str, init: &str, next: &str, items: &str, model_entries: &str) -> String {
    format!(
        "{state}
         impl State {{
             action init() -> State {{ {init} }}
             action next(self) -> State {{ {next} }}
             {items}
         }}
         model m {{ init = State::init; next = State::next; {model_entries} }}"
    )
}

fn plain(next: &str, items: &str, entries: &str) -> String {
    model("struct State { x: (Int, Int) }", "State { x: (0, 1) }", next, items, entries)
}

fn ghost() -> bool {
    cfg!(feature = "experimental-ghost-carriers")
}

fn struct_lets() -> bool {
    cfg!(feature = "experimental-struct-lets")
}

fn action_guards() -> bool {
    cfg!(feature = "experimental-action-guards")
}

fn predicate_patterns() -> bool {
    cfg!(feature = "experimental-predicate-patterns")
}

fn compat() -> bool {
    cfg!(feature = "experimental-upstream")
}

fn generic_functions() -> bool {
    cfg!(feature = "experimental-generic-functions")
}

fn probes() -> Vec<Probe> {
    vec![
        Probe {
            name: "action match guard",
            source: plain("match self.x.0 { n if n == 0 => self, _ => self }", "", ""),
            refusal: "unsupported action match guards",
            admitted: action_guards(),
        },
        Probe {
            name: "predicate pattern",
            source: plain(
                "self",
                "fn check() -> Temporal { always(fn(State { x: (a, b) }) -> Bool { a + 1 == b }) }",
                "properties = [State::check];",
            ),
            refusal: "unsupported predicate patterns",
            admitted: predicate_patterns(),
        },
        Probe {
            name: "struct pattern in a fairness's view",
            source: plain(
                "self",
                "",
                "fairness = [weakly_fair(State::next, changes: fn(State { x: y }) { y })];",
            ),
            refusal: "unsupported struct patterns in let bindings",
            admitted: struct_lets(),
        },
        Probe {
            name: "struct pattern in let",
            source: plain("let State { x: y } = self; self", "", ""),
            refusal: "unsupported struct patterns in let bindings",
            admitted: struct_lets(),
        },
        Probe {
            name: "struct pattern inside a tuple in let",
            source: plain("let (State { x: y }, z) = (self, 0); self", "", ""),
            refusal: "unsupported struct patterns in let bindings",
            admitted: struct_lets(),
        },
        Probe {
            name: "refutable let",
            source: plain("let Some(y) = Some(0); self", "", ""),
            refusal: "a `let` binds a name or a tuple of names",
            admitted: false,
        },
        Probe {
            name: "generic function",
            source: format!("fn id<T>(v: T) -> T {{ v }}\n{}", plain("self", "", "")),
            refusal: "unsupported generic functions",
            admitted: generic_functions(),
        },
        Probe {
            name: "ghost field",
            source: model(
                "struct State { x: (Int, Int), #seen: Int }",
                "State { x: (0, 1), #seen: 0 }",
                "self",
                "",
                "",
            ),
            refusal: "unsupported ghost fields",
            admitted: ghost(),
        },
        Probe {
            name: "covers setting",
            source: plain("self", "", "covers = [];"),
            refusal: "`covers` requires the experimental",
            admitted: ghost(),
        },
    ]
}

#[test]
fn each_flag_admits_exactly_its_own_syntax() {
    let mut wrong = Vec::new();
    for probe in probes() {
        let outcome = load("m.spock", &probe.source, Some("m"));
        let ok = match (&outcome, probe.admitted) {
            (Ok(_), true) => true,
            (Err(d), false) => d.message.contains(probe.refusal),
            _ => false,
        };
        if !ok {
            let got = match &outcome {
                Ok(_) => "loaded".to_owned(),
                Err(d) => format!("failed with {:?}", d.message),
            };
            wrong.push(format!(
                "{}: expected {}, got {got}",
                probe.name,
                if probe.admitted { "a clean load" } else { probe.refusal },
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The flag for generic functions opens nothing else. A generic function whose body has one of the
/// other forms is refused for that form.
#[cfg(all(
    feature = "experimental-generic-functions",
    not(feature = "experimental-upstream"),
    not(feature = "experimental-struct-lets")
))]
#[test]
fn a_generic_function_brings_no_other_syntax_with_it() {
    let message = |source: &str| load("m.spock", source, Some("m")).map_err(|d| d.message);
    let generic = "fn id<T>(v: T) -> T { v }";
    message(&format!("{generic}\n{}", plain("State { x: id(self.x) }", "", ""))).unwrap();
    for (next, items, entries, refusal) in [
        (
            "match id(self.x.0) { n if n == 0 => self, _ => self }",
            "",
            "",
            "unsupported action match guards",
        ),
        (
            "self",
            "fn check() -> Temporal { always(fn(State { x: (a, b) }) -> Bool { id(a) + 1 == b }) }",
            "properties = [State::check];",
            "unsupported predicate patterns",
        ),
        (
            "let State { x: y } = id(self); self",
            "",
            "",
            "unsupported struct patterns in let bindings",
        ),
    ] {
        let source = format!("{generic}\n{}", plain(next, items, entries));
        assert_eq!(message(&source).unwrap_err(), refusal);
    }
}
