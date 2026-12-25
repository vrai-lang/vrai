//! The second state of a step predicate (F0014 §1, #661). A function that the model lists in
//! `step_properties` or `step_constraints` takes the state that a step leads to. That state
//! holds a handler, so it is as opaque as `self`: only its other fields can be read.

use spock_types::load;

const BASE: &str = "
type Node = 0..3;
type Sent = | Delivered | Lost;

effect Net {
    action new() -> Self;
    action send(self, to: Node) -> (Self, Sent);
}

struct Bag { flight: Set<Node> }

impl Net for Bag {
    action new() -> Bag { Bag { flight: {} } }
    action send(self, to: Node) -> (Bag, Sent) { (Bag { flight: self.flight | {to} }, Sent::Delivered) }
}
impl Bag { fn size(self) -> Int { self.flight.len() } }

struct State { sent: Int, left: any Net, right: any Net }

impl State {
    action init() -> State {
        let left = Net::new();
        let right = Net::new();
        State { sent: 0, left, right }
    }
    action step(self) -> State {
        require self.sent < 2;
        let (left, s) = self.left.send(1);
        State { ..self, sent: self.sent + 1, left }
    }
    fn count(self) -> Int { self.sent }
    fn peek(self) -> Int { self.left.flight.len() }
    FNS
}
fn double(n: Int) -> Int { n * 2 }
OTHER

model m {
    type Net = Bag;
    init = State::init;
    next = State::step;
    SETTINGS
}
";

const SETTINGS: [&str; 2] = ["step_properties", "step_constraints"];

fn source(fns: &str, other: &str, settings: &str) -> String {
    BASE.replace("FNS", fns).replace("OTHER", other).replace("SETTINGS", settings)
}

fn listed(setting: &str, fns: &str) -> String {
    source(fns, "", &format!("{setting} = [State::mono];"))
}

#[track_caller]
fn message(source: &str) -> String {
    match load("effects.spock", source, Some("m")) {
        Ok(_) => panic!("loaded:\n{source}"),
        Err(d) => d.message,
    }
}

#[test]
fn a_step_predicate_reads_the_ordinary_fields_of_both_states() {
    for setting in SETTINGS {
        for (state, body) in [
            ("State", "self.sent <= next.sent"),
            ("Self", "self.sent <= next.sent"),
            ("State", "next.sent == self.sent + 1"),
            ("State", "let after = next.sent; self.sent <= after"),
            // A function of the state, on either one, and one of an ordinary value.
            ("State", "self.count() <= next.count()"),
            ("State", "double(self.sent) <= double(next.sent)"),
        ] {
            let text =
                listed(setting, &format!("fn mono(self, next: {state}) -> Bool {{ {body} }}"));
            let p = load("effects.spock", &text, Some("m"))
                .unwrap_or_else(|d| panic!("{setting}: {body}: {}", d.message));
            let listed = match setting {
                "step_properties" => &p.model.step_properties,
                _ => &p.model.step_constraints,
            };
            let names: Vec<&str> = listed.iter().map(|f| p.fns[f.index()].name.as_str()).collect();
            assert_eq!(names, ["State::mono"], "{setting}: {body}");
        }
    }
}

/// The parameter is found by its place, so its name makes no difference.
#[test]
fn the_second_state_may_have_any_name() {
    for setting in SETTINGS {
        let ok = listed(setting, "fn mono(self, later: State) -> Bool { self.sent <= later.sent }");
        assert!(load("effects.spock", &ok, Some("m")).is_ok(), "{setting}");
        let leak =
            listed(setting, "fn mono(self, later: State) -> Bool { later.left == later.right }");
        assert!(message(&leak).contains("holds a handler here"), "{setting}");
    }
}

#[test]
fn the_handler_of_either_state_does_not_leak() {
    for setting in SETTINGS {
        for (body, why) in [
            // Read.
            ("next.left.flight == {}", "this reads a handler's field"),
            ("self.left.flight == {}", "this reads a handler's field"),
            ("next.left.size() == 0", "this reads a handler's field"),
            // Compared.
            ("self.left == next.left", "this value holds a handler here"),
            ("next.left == next.right", "this value holds a handler here"),
            ("next == self", "this value holds a handler here"),
            // A second name.
            ("let l = next.left; self.sent == 0", "this value holds a handler here"),
            ("let n = next; self.sent <= n.sent", "this value holds a handler here"),
            ("let s = self; s.sent <= next.sent", "this value holds a handler here"),
            // Put into another value.
            ("(next.left, 0) == (self.left, 0)", "this value holds a handler here"),
            ("(next, 0).0.left == self.left", "this value holds a handler here"),
            ("{next.left}.len() == 1", "this value holds a handler here"),
            // Through a function of the state, which an invariant may still call.
            ("self.peek() <= next.peek()", "this reads a handler's field"),
            ("next.peek() == 0", "this reads a handler's field"),
        ] {
            let text = listed(setting, &format!("fn mono(self, next: State) -> Bool {{ {body} }}"));
            let said = message(&text);
            assert!(said.contains(why), "{setting}: {body}: {said}");
        }
    }
}

/// An invariant of one state may read its handler, as before.
#[test]
fn an_invariant_still_reads_its_handler() {
    let text = source(
        "fn mono(self, next: State) -> Bool { self.sent <= next.sent }
         fn quiet(self) -> Bool { self.peek() <= 1 }",
        "",
        "step_properties = [State::mono]; invariants = [State::quiet];",
    );
    assert!(load("effects.spock", &text, Some("m")).is_ok());
}

#[test]
fn no_other_function_takes_a_second_state() {
    let parameter = "State holds a Net";
    for setting in SETTINGS {
        let list = format!("{setting} = [State::mono];");
        let mono = "fn mono(self, next: State) -> Bool { self.sent <= next.sent }";
        for (fns, other, settings) in [
            // Reached, and in neither list.
            (
                "fn same(self, other: State) -> Bool { self.sent == other.sent }
                 fn few(self) -> Bool { self.same(self) }",
                "",
                "invariants = [State::few];".to_string(),
            ),
            // A listed predicate exempts itself, and nothing that it calls.
            (
                "fn mono(self, next: State) -> Bool { self.same(next) }
                 fn same(self, other: State) -> Bool { self.sent == other.sent }",
                "",
                list.clone(),
            ),
            (
                "fn mono(self, next: State) -> Bool { sent(next) == self.sent }",
                "fn sent(s: State) -> Int { s.sent }",
                list.clone(),
            ),
            // A result, and a collection of states, are none.
            (
                "fn mono(self, next: State) -> Bool { self.sent <= self.later(next) }
                 fn later(self, next: State) -> Int { next.sent }",
                "",
                list.clone(),
            ),
            (
                &format!(
                    "{mono} fn none(self, more: Set<State>) -> Bool {{ more.len() == 0 }}
                 fn few(self) -> Bool {{ self.none({{}}) }}"
                ),
                "",
                format!("{list} invariants = [State::few];"),
            ),
        ] {
            let said = message(&source(fns, other, &settings));
            assert!(said.contains(parameter), "{setting}: {fns}: {said}");
            assert!(said.contains("a parameter's type"), "{setting}: {fns}: {said}");
        }
    }
}

/// The exemption is that of the model that lists the function. Another model of the file that
/// reaches the same function has no use for it.
#[test]
fn a_model_that_does_not_list_the_function_gets_no_exemption() {
    let text = source(
        "fn mono(self, next: State) -> Bool { self.sent <= next.sent }
         fn few(self) -> Bool { self.mono(self) }",
        "model lists { type Net = Bag; init = State::init; next = State::step;
             step_properties = [State::mono]; }",
        "invariants = [State::few];",
    );
    assert!(load("effects.spock", &text, Some("lists")).is_ok());
    assert!(message(&text).contains("a parameter's type"));
}

/// No action hands its state to a step predicate.
#[test]
fn an_action_does_not_pass_a_second_state() {
    for setting in SETTINGS {
        let text = listed(setting, "fn mono(self, next: State) -> Bool { self.sent <= next.sent }")
            .replace("require self.sent < 2;", "require self.mono(self);");
        assert!(load("effects.spock", &text, Some("m")).is_err(), "{setting}");
    }
}
