"""Controls of the local handlers: every rule and binding, broken in turn.

    python3 -B run.py BUILD OUT LEAN DUMP [SPOCK]

BUILD is a build of this lane (`just build`), and OUT must not exist yet. The run

- searches the local models and the targets of the corpus, and compares the result with MODELS. With
  SPOCK it compares the Rust engine as well. That is observed evidence and never a verdict;
- reads every case of spock_types/tests/{typed_cases,effect_cases}. What Rust refuses must be refused here, and
  what it accepts must have the same result here or be in STRICTER;
- with SPOCK, checks the traces of spock_engine/tests/effects.rs. V11HandleTargets proves the same steps;
- compiles V11HandleControls and V11HandleTargets beside freshly exported graphs, and audits every theorem;
- changes one place in a source, and proves that the changed model has no verdict, or the verdict it has then,
  and that the old normal form is not that of the changed source;
- checks that the meaning of a verdict rests on no certificate, and that this check notices one.
"""
import csv
import json
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
LANE = HERE.parent.parent
sys.path.insert(0, str(LANE))
from prove import HEADER, ROOT  # noqa: E402
sys.path.append(str(HERE.parents[2]))
from worker_limit import limited  # noqa: E402

EFFECTS = ROOT / "spock/examples/effects"
CASES = ROOT / "spock/crates/spock_types/tests"
BUILD, OUT, LEAN, DUMP = (Path(x).resolve() for x in sys.argv[1:5])
SPOCK = Path(sys.argv[5]).resolve() if len(sys.argv) > 5 else None
Row = tuple[str, str, str]

# What the search says of each model: the number of states and what the claim leaves out, or the failure.
SEVERAL = "refused effects in several files"
MODELS: dict[tuple[str, str], str] = {
    ("client", "m"): "safe 2 -",
    ("post", "slot"): "safe 32 -", ("post", "bag"): "safe 28 -", ("post", "slot_loses"): 'violation 3 ["false",2]',
    ("post", "stops"): 'violation 4 ["deadlock"]', ("post", "bounded"): "safe 7 -",
    ("post", "fair"): "safe 32 fairness@2",
    ("init_order", "m"): "safe 625 -", ("two_counters", "m"): "safe 625 -",
    ("keyed_log", "mem"): "safe 103 -", ("keyed_log", "tail"): "safe 83 -",
    ("token_ring", "bag"): SEVERAL, ("token_ring", "fifo"): SEVERAL, ("token_ring", "lossy"): SEVERAL,
    ("token_ring", "live"): SEVERAL,
}

# Cases that Rust accepts and this lane refuses, with the reason.
STRICTER = {
    "ok_two_ifaces": "refused a handler bound twice",
    # Nothing calls the function that takes `any Net`. The reader reads it all the same, and has no such type.
    "ok_t_fn_param_iface": "unread gap: type at 710",
}
# These fixtures increment an unbounded counter. Expect the search cutoff.
ENDLESS = {"ok_block", "ok_bind_then_op", "ok_full_literal_noop", "ok_full_literal"}
# This case is no source: the parser stops at it.
NO_SOURCE = "s_swap"

READS = "reads a handler, a state or an action"

UNUSED_CHOICE = [
    ("type Id = 0..2;", "type Id = 0..2;\ntype Gap = 0..0;"),
    ("    action next(self) -> State {", """    action alternate(self) -> State {
        let (n, to) = self.net.recv();
        any k: Gap { State { ..self, net: n } }
    }
    action via(self) -> State { self.alternate() }
    action next(self) -> State {"""),
]


def second(setting: str, body: str) -> list[tuple[str, str]]:
    """Give post.spock a function over the two states of a step, and list it in a setting of `slot`."""
    return [("    fn few(self)", f"    fn mono(self, next: State) -> Bool {{ {body} }}\n    fn few(self)"),
            ("model slot {\n", f"model slot {{\n    {setting} = [State::mono];\n")]


# A pinned plain trait beside an explicit effect. Reads borrow, actions move.
PLAIN_CLOCK = [
    ("effect Clock {", "trait Clock {\n    fn ready(&self) -> Bool;\n    spec fn reading(&self) -> Int;"),
    ("impl Clock for Wrap {", "impl Clock for Wrap {\n    fn ready(&self) -> Bool { self.t < 3 }\n"
     "    spec fn reading(&self) -> Int { self.t }"),
]
PRIVATE_CLOCK = [
    *PLAIN_CLOCK,
    ("struct Wrap { t: Int }", "struct Wrap { t: Int }\nimpl Wrap { fn secret(&self) -> Int { self.t } }"),
]
VALUE_SPEC = [
    *PLAIN_CLOCK,
    ("spec fn reading(&self) -> Int;", "spec fn reading(self) -> Int;"),
    ("spec fn reading(&self) -> Int {", "spec fn reading(self) -> Int {"),
]
NOW = "let (c, t) = self.clock.now();"
PEEK = [
    ("effect Clock {", "effect Clock {\n    action peek(&self) -> Int;"),
    ("impl Clock for Wrap {", "impl Clock for Wrap {\n    action peek(&self) -> Int { any { self.t, self.t + 3 } }"),
]
CLOCK_WRAPPER = [
    ("effect Clock {", "effect Clock {\n    action peek(&self) -> Int;"),
    ("impl Clock for Wrap {", "impl Clock for Wrap {\n    action peek(&self) -> Int { self.t }"),
    ("struct State {", """struct Outer { inner: Wrap }
impl Clock for Outer {
    action new() -> Self { let inner = Wrap::new(); Outer { inner } }
    action peek(&self) -> Int { self.inner.peek() }
    action tick(self) -> Self { let inner = self.inner.tick(); Outer { inner } }
    action now(self) -> (Self, Int) {
        let (inner, t) = self.inner.now();
        (Outer { inner }, t)
    }
}

struct State {"""),
]
ALTERNATE_CLOCK = [*CLOCK_WRAPPER, (
    "type Clock = Wrap;\n    next = State::next;\n    type Net = Bag;",
    "type Clock = Outer;\n    next = State::next;\n    type Net = Bag;",
)]
SELECT_OUTER = (
    "model slot {\n    type Net = Slot;\n    type Clock = Wrap;",
    "model slot {\n    type Net = Slot;\n    type Clock = Outer;",
)
WRAPPED_CLOCK = [*CLOCK_WRAPPER, ("effect Clock {", "trait Clock {"), SELECT_OUTER]


# Nothing calls these helpers until a model names the predicate.
SPARE = [("struct State {", """const Spare: Set<any Net> = {};
fn empty_spare() -> Bool { Spare.len() == 0 }
fn available() -> Bool { empty_spare() }
struct State {""")]


CLIENT_DERIVED = ("net: any Net }", "net: any Net, twice: Int = self.n * 2 }")
CLIENT_TRAIT = ("effect Net", "trait Net")
CLIENT_DERIVED_PART = [
    ("struct Bag {", "struct Part { a: Int }\nstruct Bag {"),
    ("net: any Net }", "net: any Net, twice: Part = Part { a: self.n * 2 } }"),
]
SEND = "let (h, r) = self.net.send(1);"
SAVED_SEND = ("let (h, r) = self.net.send(1);",
              "let saved = self.net.send(1); let (h, r) = saved.0.send(1);")
SAVED_NETS = [
    CLIENT_TRAIT, ("net: any Net", "net: any Net, spare: any Net"),
    ("State { n: 0, net }", "let spare = Net::new(); State { n: 0, net, spare }"),
    ("let n = h.count();", """let (k, _) = self.spare.send(0);
        let saved = (k, h);
        let (a, _) = saved.1.send(1);
        let (b, _) = saved.0.send(0);
        let n = a.count();"""),
    ("net: h", "net: a, spare: b"),
]
FUNCTION_NEW = [
    ("action new() -> Self;", "fn new() -> Self;"),
    ("action new() -> Bag", "fn new() -> Bag"),
]
INLINE_NEW = ("let net = Net::new(); State { n: 0, net }", "State { n: 0, net: Net::new() }")
BEHAVIOR = [
    ("model m {", "spec run { init = State::init; next = State::step; }\nmodel m {"),
    ("type Net = Bag; init = State::init; next = State::step;", "type Net = Bag; spec = run;"),
]
TRAILING_INSTANCE = [
    CLIENT_TRAIT, ("(Self, Sent)", "(Sent, Self)"), ("(Bag, Sent)", "(Sent, Bag)"),
    ("(Bag { flight: self.flight | {to} }, Sent::Delivered)",
     "(Sent::Delivered, Bag { flight: self.flight | {to} })"),
    ("let (h, r)", "let (r, h)"),
]
SEND_FUNCTION = [
    ("action send(self, to: Node) -> (Self, Sent)", "fn send(self, to: Node) -> (Self, Sent)"),
    ("action send(self, to: Node) -> (Bag, Sent)", "fn send(self, to: Node) -> (Bag, Sent)"),
]
CHOOSE_NET = ("self.net.send(1)", "(if self.n == 0 { self.net } else { self.net }).send(1)")
MATCH_NET = ("let n = h.count();", """let (g, _) = (match self.n == 0 { true => h, false => h }).send(1);
        let n = g.count();""")
UNPACK_NET = [("let n = h.count();", "let (_, g) = (true, h); let n = g.count();"), ("net: h", "net: g")]
UNPACK_BOTH = [
    CLIENT_TRAIT, ("net: any Net", "net: any Net, spare: any Net"),
    ("State { n: 0, net }", "let spare = Net::new(); State { n: 0, net, spare }"),
    ("let n = h.count();", "let (k, _) = self.spare.send(0); let (k, h) = (h, k); let n = k.count();"),
    ("net: h", "net: k, spare: h"),
]
CLIENT_RETURN = """let (h, r) = self.net.send(1);
        let n = h.count();
        (State { ..self, net: h }, n)"""
CLIENT_STEP = """let (s2, k) = self.pair();
        State { ..s2, n: k }"""
CLIENT_OTHER = ("impl State {", """impl State {
    action other(self) -> State { let (h, r) = self.net.send(1); State { ..self, net: h } }""")
HELPER_REFUSED = "refused step: a value reads a handler, a state or an action"
PAIR_REFUSED = "refused pair: an action result reads a handler, a state or an action"
CLIENT_CALLS = ("impl State {", """impl State {
    fn data(self) -> Int { self.n }
    action put(self, k: Int) -> State { State { ..self, n: k } }
    action pass(self, k: Int) -> (State, Int) { (self, k) }""")
ARG_REFUSED = f"refused step: an argument {READS}"
PAIR_VALUE_REFUSED = f"refused pair: a value {READS}"
NET_FIRST = ("n: Int,\n    net: any Net,", "net: any Net,\n    n: Int,")
INIT_READ_REFUSED = f"refused init: a field {READS}"
TWO_WIRES = [
    ("net: any Net,", "left: any Net, right: any Net,"),
    ("let h = Net::new();", "let left = Net::new(); let right = Net::new();"),
    ("n: h.count(), net: h", "n: 0, left, right"),
    ("Wire { k: self.k }", "Wire { k: x }"),
]
SWAP_WIRES = ("State { ..self, n: self.n }",
              "let (h, _) = self.left.send(1); State { ..self, left: self.right, right: h }")

# Name, source, model, text to replace and its replacement. Then the result of the search, and the engine's if it
# is not the same.
SOURCES = [
    ("saved trait result", "client", "m", [CLIENT_TRAIT, SAVED_SEND], "safe 2", None),
    ("derived field after a saved trailing trait instance", "client", "m", [
        *TRAILING_INSTANCE, CLIENT_DERIVED,
        ("let (r, h) = self.net.send(1);", "let saved = self.net.send(1); let (r, h) = saved.1.send(1);"),
        ("self.n <= 1", "self.twice == 0")], 'violation ["false",1]', None),
    ("saved trait components in reverse order", "client", "m", [
        *SAVED_NETS, ("self.n <= 1", "self.n == 0")], 'violation ["false",1]', None),
    ("saved trait component cannot move twice", "client", "m", [
        *SAVED_NETS, ("saved.0.send(0)", "saved.1.send(0)")], "refused pair: saved is stale", None),
    ("saved trait components hide the original locals", "client", "m", [
        *SAVED_NETS, ("saved.0.send(0)", "k.send(0)")], "refused pair: k is stale", None),
    ("saved trait result excludes effects", "client", "m", [SAVED_SEND],
     "refused pair: send returns two values", None),
    ("trait function constructor", "client", "m", [CLIENT_TRAIT, *FUNCTION_NEW], "safe 2", None),
    ("inline trait function constructor", "client", "m", [CLIENT_TRAIT, *FUNCTION_NEW, INLINE_NEW],
     "safe 2", None),
    ("trait function constructor preserves a violation", "client", "m", [
        CLIENT_TRAIT, *FUNCTION_NEW, INLINE_NEW, ("self.n <= 1", "self.n == 0")],
     'violation ["false",1]', None),
    ("effect function constructor", "client", "m", FUNCTION_NEW,
     "refused effect operation new is no action", None),
    ("inline trait function constructor in a step", "client", "m", [
        CLIENT_TRAIT, *FUNCTION_NEW, (CLIENT_STEP, "State { ..self, net: Net::new() }")],
     "refused step: net takes an instance", None),
    ("trait function constructor in a step", "client", "m", [
        CLIENT_TRAIT, *FUNCTION_NEW, (CLIENT_STEP, "let net = Net::new(); State { ..self, net }")],
     "refused step: a constructor outside init", None),
    ("handler with local spec", "client", "m", BEHAVIOR, "safe 2", None),
    ("constraint after local spec", "client", "m", [
        *BEHAVIOR, ("spec = run;", "spec = run; constraints = [State::inv];")], "safe 2", None),
    ("property after local spec", "client", "m", [
        *BEHAVIOR, ("impl State {", "impl State { fn prop() -> Temporal { always(State::inv) }"),
        ("spec = run;", "spec = run; properties = [State::prop];")], "safe 2", None),
    ("trait with local spec sees a bad step", "client", "m", [
        CLIENT_TRAIT, *BEHAVIOR, ("self.n <= 1", "self.n == 0")], 'violation ["false",1]', None),
    ("local spec conflicts with a next setting", "client", "m", [
        *BEHAVIOR, ("spec = run;", "spec = run; next = State::step;")], "refused conflicting spec", None),
    ("local spec points to a missing declaration", "client", "m", [
        *BEHAVIOR, ("spec = run;", "spec = absent;")], "refused a spec of another file", None),
    ("trait instance returned second", "client", "m", TRAILING_INSTANCE, "safe 2", None),
    ("trait instance returned second keeps the update", "client", "m", [
        *TRAILING_INSTANCE, ("self.n <= 1", "self.n == 0")], 'violation ["false",1]', None),
    ("trait instance returned second is dropped", "client", "m", [
        *TRAILING_INSTANCE, (CLIENT_RETURN.replace("(h, r)", "(r, h)"),
                             "let (r, _) = self.net.send(1); (self, 0)")],
     "refused pair: the instance that send returns is dropped", None),
    ("moving trait function gives back the instance", "client", "m", [
        CLIENT_TRAIT, *SEND_FUNCTION], "safe 2", None),
    ("moving trait function changes the instance", "client", "m", [
        CLIENT_TRAIT, *SEND_FUNCTION, ("self.n <= 1", "self.n == 0")], 'violation ["false",1]', None),
    ("moving trait function cannot reuse the field", "client", "m", [
        CLIENT_TRAIT, *SEND_FUNCTION,
        ("let n = h.count();", "let (j, v) = self.net.send(0); let n = h.count();")],
     "refused pair: the instance of net is used twice", None),
    ("moving trait function allows a later guard", "client", "m", [
        CLIENT_TRAIT, *SEND_FUNCTION, ("let n = h.count();", "require true; let n = h.count();")],
     "safe 2", None),
    ("moving function on an effect", "client", "m", SEND_FUNCTION,
     "refused effect operation send is no action", None),
    ("trait receiver through if", "client", "m", [CLIENT_TRAIT, CHOOSE_NET], "safe 2", None),
    ("trait receiver through match", "client", "m", [
        CLIENT_TRAIT, MATCH_NET, ("net: h", "net: g"), ("self.n <= 1", "self.n == 0")],
     'violation ["false",1]', None),
    ("trait receiver cannot reuse a field after if", "client", "m", [
        CLIENT_TRAIT, CHOOSE_NET, ("let n = h.count();", "let (g, _) = self.net.send(1); let n = h.count();")],
     "refused pair: the instance of net is used twice", None),
    ("trait receiver cannot reuse a local after match", "client", "m", [
        CLIENT_TRAIT, MATCH_NET, ("net: h", "net: g"),
        ("let n = g.count();", "let (k, _) = h.send(1); let n = g.count();")],
     "refused pair: h is stale", None),
    ("trait receiver checks the second arm", "client", "m", [
        CLIENT_TRAIT, MATCH_NET, ("net: h", "net: g"), ("false => h", "false => self.net")],
     "refused pair: the instance of net is used twice", None),
    ("trait unpack beside data", "client", "m", [CLIENT_TRAIT, *UNPACK_NET], "safe 2", None),
    ("trait unpack binds both names together", "client", "m", [
        *UNPACK_BOTH, ("self.n <= 1", "self.n == 0")], 'violation ["false",1]', None),
    ("trait unpack cannot move one local twice", "client", "m", [
        *UNPACK_BOTH, ("= (h, k)", "= (h, h)")], "refused pair: h is stale", None),
    ("trait unpack cannot reuse the old name", "client", "m", [
        CLIENT_TRAIT, *UNPACK_NET, ("let n = g.count();", "let (k, _) = h.send(1); let n = g.count();")],
     "refused pair: h is stale", None),
    ("trait unpack leaves effects restricted", "client", "m", UNPACK_NET,
     "refused pair: a value reads a handler, a state or an action", None),
    ("plain trait followed by a guarded borrow", "client", "m", [
        CLIENT_TRAIT, ("fn count(&self) -> Int;", "action peek(&self) -> Int; fn count(&self) -> Int;"),
        ("fn count(&self) -> Int {", "action peek(&self) -> Int { require true; self.flight.len() } fn count(&self) -> Int {"),
        (CLIENT_STEP, "let (h, r) = self.net.send(1); let n = h.peek(); State { ..self, net:h,n:n }")],
     "refused step: peek may stop after a trait move", None),
    ("plain trait followed by a possibly empty choice", "client", "m", [
        CLIENT_TRAIT, (CLIENT_STEP, "let (h, r) = self.net.send(1); any k in {1} - {self.n} { State { ..self, net:h } }")],
     "refused step: a choice after an operation", None),
    ("match inside an effect pair", "client", "m", [
        (CLIENT_RETURN, "(match Sent::Delivered { Sent::Delivered => self, Sent::Lost => self, }, 0)")],
     "refused pair: a pair must give the state directly", None),
    ("block inside an effect pair", "client", "m", [
        (CLIENT_RETURN, "({ let x = 0; self }, 0)")],
     "refused pair: a pair must give the state directly", None),
    ("plain trait calls a guarded action after a move", "client", "m", [
        CLIENT_TRAIT, ("(Bag { flight: self.flight | {to} }", "require to == 1; (Bag { flight: self.flight | {to} }"),
        (CLIENT_STEP, "let (h,r) = self.net.send(1); let (g,q) = h.send(1); State { ..self, net:g }")],
     "refused step: send may stop after a trait move", None),
    ("plain trait calls a total action after a move", "client", "m", [
        CLIENT_TRAIT, (CLIENT_STEP, "let (h,r) = self.net.send(1); let (g,q) = h.send(1); State { ..self, net:g }")],
     "safe 2", None),
    ("plain trait calls a guarded wrapper after a move", "client", "m", [
        CLIENT_TRAIT, ("impl State {", """impl State {
    action guarded(self) -> State { require true; self }
    action wrap(self) -> State { self.guarded() }"""),
        (CLIENT_STEP, "let (b, k) = self.pair(); b.wrap()")],
     "refused step: wrap may stop after a trait move", None),
    ("plain trait calls a guarded top-level action after a move", "client", "m", [
        CLIENT_TRAIT, ("struct State {", "action gate(x: Int) -> Int { require x == 0; x }\nstruct State {"),
        (CLIENT_STEP, "let (h, r) = self.net.send(1); let y = gate(self.n); State { ..self, net: h, n: y }")],
     "refused step: gate may stop after a trait move", None),
    ("plain trait calls a guarded helper method action after a move", "client", "m", [
        CLIENT_TRAIT, ("struct State {",
                       "struct Helper { v: Int }\n"
                       "impl Helper { action gate(self) -> Int { require self.v == 0; self.v } }\n"
                       "struct State {"),
        (CLIENT_STEP, "let (h, r) = self.net.send(1); let y = Helper { v: self.n }.gate(); State { ..self, net: h, n: y }")],
     "refused step: gate may stop after a trait move", None),
    ("plain trait calls a guarded helper static action after a move", "client", "m", [
        CLIENT_TRAIT, ("struct State {",
                       "struct Helper { v: Int }\n"
                       "impl Helper { action gate(x: Int) -> Int { require x == 0; x } }\n"
                       "struct State {"),
        (CLIENT_STEP, "let (h, r) = self.net.send(1); let y = Helper::gate(self.n); State { ..self, net: h, n: y }")],
     "refused step: gate may stop after a trait move", None),
    *((f"plain trait calls a guarded {kind} after a move", "client", "m", [
        CLIENT_TRAIT, ("struct State {",
                       "struct Helper { v: Int }\n"
                       f"impl Helper {{ action gate({param}) -> Int {{ require {x}.v == 0; {x}.v }} }}\n"
                       "struct State {"),
        (CLIENT_STEP, f"let (h, r) = self.net.send(1); let y = {call}; State {{ ..self, net: h, n: y }}")],
       "refused step: gate may stop after a trait move", None)
      for kind, param, x, call in [
          ("qualified method", "self", "self", "Helper::gate(Helper { v: self.n })"),
          ("positional dot action", "value: Helper", "value", "Helper { v: self.n }.gate()"),
      ]),
    ("plain trait calls a guarded variant method action after a move", "client", "m", [
        CLIENT_TRAIT, ("struct State {",
                       "impl Sent { action gate(self) -> Int { require self == Sent::Delivered; 1 } }\n"
                       "struct State {"),
        (CLIENT_STEP, "let (h, r) = self.net.send(1); let y = r.gate(); State { ..self, net: h, n: y }")],
     "refused step: gate may stop after a trait move", None),
    ("plain trait calls a guarded top-level action after a state action", "client", "m", [
        CLIENT_TRAIT, ("struct State {", "action gate(x: Int) -> Int { require x == 0; x }\nstruct State {"),
        (CLIENT_STEP, "let (s2, k) = self.pair(); let y = gate(k); State { ..s2, n: y }")],
     "refused step: gate may stop after a trait move", None),
    ("plain trait calls a guarded top-level action in a branch after a move", "client", "m", [
        CLIENT_TRAIT, ("struct State {", "action gate(x: Int) -> Int { require x == 0; x }\nstruct State {"),
        (CLIENT_STEP, "let (h, r) = self.net.send(1); match r { "
                      "Sent::Delivered => State { ..self, net: h }, "
                      "Sent::Lost => { let y = gate(self.n); State { ..self, net: h, n: y } }, }")],
     "refused step: gate may stop after a trait move", None),
    ("plain trait calls a top-level action with an empty choice after a move", "client", "m", [
        CLIENT_TRAIT, ("struct State {", "action pick(x: Int) -> Int { let y = one_of({1} - {x}); y }\nstruct State {"),
        (CLIENT_STEP, "let (h, r) = self.net.send(1); let y = pick(self.n); State { ..self, net: h, n: y }")],
     "refused step: pick may stop after a trait move", None),
    ("plain trait calls a guarded constructor after a move in init", "client", "m", [
        CLIENT_TRAIT,
        ("action new() -> Bag { Bag { flight: {} } }", "action new() -> Bag { require true; Bag { flight: {} } }"),
        ("struct State { n: Int, net: any Net }", "struct State { n: Int, left: any Net, right: any Net }"),
        ("action init() -> State { let net = Net::new(); State { n: 0, net } }",
         "action init() -> State { let a = Net::new(); let (a2, r) = a.send(1); let b = Net::new(); State { n: 0, left: a2, right: b } }"),
        (CLIENT_RETURN, "let (h, r) = self.left.send(1); let n = h.count(); (State { ..self, left: h }, n)"),
        (CLIENT_STEP, "State { ..self }")],
     "refused init: new may stop after a trait move", None),
    ("plain trait calls total helper actions after a move", "client", "m", [
        CLIENT_TRAIT, ("struct State {",
                       "action bump(x: Int) -> Int { any { x, 1 } }\n"
                       "struct Helper { v: Int }\n"
                       "impl Helper { action keep(self) -> Int { self.v } action pass(x: Int) -> Int { x } }\n"
                       "struct State {"),
        (CLIENT_STEP, "let (h, r) = self.net.send(1); let a = bump(self.n); "
                      "let b = Helper::pass(a); let c = Helper { v: b }.keep(); State { ..self, net: h, n: c }")],
     "safe 3", None),
    ("plain trait calls a guarded top-level action before a move", "client", "m", [
        CLIENT_TRAIT, ("struct State {", "action gate(x: Int) -> Int { require x == 0; x }\nstruct State {"),
        (CLIENT_STEP, "let y = gate(self.n); let (h, r) = self.net.send(1); State { ..self, net: h, n: y }")],
     "safe 2", None),
    ("plain trait calls a total constructor after a move in init", "client", "m", [
        CLIENT_TRAIT,
        ("struct State { n: Int, net: any Net }", "struct State { n: Int, left: any Net, right: any Net }"),
        ("action init() -> State { let net = Net::new(); State { n: 0, net } }",
         "action init() -> State { let a = Net::new(); let (a2, r) = a.send(1); let b = Net::new(); State { n: 0, left: a2, right: b } }"),
        (CLIENT_RETURN, "let (h, r) = self.left.send(1); let n = h.count(); (State { ..self, left: h }, n)"),
        (CLIENT_STEP, "State { ..self }")],
     "safe 1", None),
    ("plain trait calls a pure function sharing a name with a guarded method action", "client", "m", [
        CLIENT_TRAIT, ("struct State {",
                       "struct Helper { v: Int }\n"
                       "impl Helper { action f(self) -> Int { require false; 0 } }\n"
                       "fn f(x: Int) -> Int { x }\n"
                       "struct State {"),
        (CLIENT_STEP, "let (h, r) = self.net.send(1); let y = f(self.n); State { ..self, net: h, n: y }")],
     "safe 2", None),
    ("branch inside an effect pair", "client", "m", [
        (CLIENT_RETURN, "(if self.n == 0 { self } else { self }, 0)")],
     "refused pair: a pair must give the state directly", None),
    ("branch inside a plain trait pair", "client", "m", [
        CLIENT_TRAIT, (CLIENT_RETURN, "(if self.n == 0 { self } else { self }, 0)")],
     "safe 1", None),
    ("branch around an effect pair", "client", "m", [
        (CLIENT_RETURN, "if self.n == 0 { (self, 0) } else { (self, 1) }")],
     "safe 1", None),
    *((f"handler alias: {label}", "client", "m", [
        ("effect Net", f"{kind} Net"),
        (CLIENT_STEP, f"let (h, r) = self.net.send(1); {alias} State {{ ..self, net: h }}")],
       want, None) for label, kind, alias, want in [
           ("same name", "effect", "let h = h;", "refused step: h already names an instance"),
           ("earlier name", "effect", "let q = h; let h = q;", "refused step: h already names an instance"),
           ("shadowed", "effect", "let q = h; let h = 1; let h = q;", "safe 2"),
           ("plain trait", "trait", "let q = h; let h = q;", "safe 2"),
       ]),
    ("constructor alias reuses a handler name", "client", "m", [
        ("Net::new(); State", "Net::new(); let net = net; State")],
     "refused init: net already names an instance", None),
    ("guard after consuming a plain trait", "client", "m", [
        CLIENT_TRAIT, (CLIENT_STEP, "let (h, r) = self.net.send(1); require h.count() == 1; State { ..self, net: h }")],
     "refused step: a guard after an operation", None),
    *((f"state action argument: {label}", "client", "m", [
        ("effect Net", f"{kind} Net"), CLIENT_CALLS, (CLIENT_STEP, step)], want, None)
      for label, kind, step, want in [
          ("tail", "trait", "self.put(self.net.count())", ARG_REFUSED),
          ("bound", "trait", "let b = self.put(self.net.count()); b", ARG_REFUSED),
          ("paired", "trait", "let (b, k) = self.pass(self.net.count()); b", ARG_REFUSED),
          ("local", "trait", "let b = self; b.put(b.net.count())", ARG_REFUSED),
          ("whole state", "trait", "self.put(self.data())", ARG_REFUSED),
          ("if", "trait", "if self.n == 0 { self } else { self.put(self.net.count()) }", ARG_REFUSED),
          ("match", "trait", "match Sent::Delivered { Sent::Delivered => self, "
           "Sent::Lost => self.put(self.net.count()), }", ARG_REFUSED),
          ("any", "trait", "any { self, self.put(self.net.count()) }", ARG_REFUSED),
          ("direct data", "trait", "self.put(self.n)", "safe 1"),
          ("earlier borrow", "trait", "let k = self.net.count(); self.put(k)", "safe 1"),
          ("effect", "effect", "self.put(self.net.count())", "safe 1"),
      ]),
    ("trait slots exchange a returned instance", "literal_order", "m", [
        *TWO_WIRES, SWAP_WIRES], "safe 3", None),
    ("trait slots expose the exchanged value", "literal_order", "m", [
        *TWO_WIRES, SWAP_WIRES, ("self.n >= 0", "self.right.count() == 0")], 'violation ["false",0]', None),
    ("trait slots cannot copy the same field twice", "literal_order", "m", [
        *TWO_WIRES, ("n: self.n", "left: self.right, right: self.right")],
     "refused step: right keeps a stale instance", None),
    ("trait slots cannot copy an implicit field", "literal_order", "m", [
        *TWO_WIRES, ("n: self.n", "left: self.right")],
     "refused step: right keeps a stale instance", None),
    # Plain traits move in declaration order in a full literal, in written order in an update.
    ("literal puts the handler before its borrow", "literal_order", "m", [
        NET_FIRST], INIT_READ_REFUSED, None),
    ("literal borrows before placing the handler", "literal_order", "m", [
        ("n: h.count(), net: h", "net: h, n: h.count()")], "safe 1", None),
    ("literal uses shorthand before a nested borrow", "literal_order", "m", [
        NET_FIRST, ("let h =", "let net ="),
        ("State { n: h.count(), net: h }", "Self { n: if true { net.count() } else { 0 }, net }")],
     INIT_READ_REFUSED, None),
    *((f"literal reads the {slot} of two slots", "literal_order", "m", [
        ("n: Int,\n    net: any Net,", "left: any Net, n: Int, right: any Net,"),
        ("let h = Net::new();", "let left = Net::new(); let right = Net::new();"),
        ("n: h.count(), net: h", f"right, n: {slot}.count(), left")], want, None)
      for slot, want in [("left", INIT_READ_REFUSED), ("right", "safe 1")]),
    ("update borrows before explicit carry despite declaration order", "literal_order", "m", [
        NET_FIRST, ("n: h.count()", "n: 0"), ("n: self.n", "n: self.net.count(), net: self.net")],
     "safe 1", None),
    *((f"explicit carry {kind} {order}", "client", "m", [
        ("effect Net", f"{kind} Net"), (CLIENT_STEP, f"State {{ ..self, {fields} }}")],
       want, None) for kind, order, fields, want in [
           ("trait", "then borrow", "net: self.net, n: self.net.count()", f"refused step: a field {READS}"),
           ("trait", "after borrow", "n: self.net.count(), net: self.net", "safe 1"),
           ("effect", "then borrow", "net: self.net, n: self.net.count()", "safe 1"),
           ("effect", "after borrow", "n: self.net.count(), net: self.net", "safe 1"),
       ]),
    ("literal borrows before carry in declaration order", "client", "m", [
        CLIENT_TRAIT, (CLIENT_STEP, "State { net: self.net, n: self.net.count() }")],
     "safe 1", None),
    ("literal carries before borrow in declaration order", "client", "m", [
        CLIENT_TRAIT, ("n: Int, net: any Net", "net: any Net, n: Int"),
        (CLIENT_STEP, "State { n: self.net.count(), net: self.net }")],
     f"refused step: a field {READS}", None),
    ("literal misses a data field", "client", "m", [
        (CLIENT_STEP, "State { net: self.net }")],
     "refused step: a state literal needs every field", None),
    ("literal substitutes another field", "client", "m", [
        (CLIENT_STEP, "State { wrong: 0, net: self.net }")],
     "refused step: unknown state field wrong", None),
    ("literal returns a stale slot", "client", "m", [
        ("State { ..self, net: h }", "State { n: 0, net: self.net }")],
     "refused pair: net keeps a stale instance", None),
    ("explicit carry then borrow on a bound state", "client", "m", [
        CLIENT_TRAIT, ("State { ..s2, n: k }", "State { ..s2, net: s2.net, n: s2.net.count() }")],
     f"refused step: a field {READS}", None),
    ("explicit carry then pass self to a helper", "client", "m", [
        CLIENT_TRAIT, ("impl State {", "impl State { fn data(self) -> Int { self.n }"),
        (CLIENT_STEP, "State { ..self, net: self.net, n: self.data() }")],
     f"refused step: a field {READS}", None),
    ("unused effect type behind helpers", "post", "slot", SPARE, "safe 32", None),
    ("effect type reached through helpers", "post", "slot", [
        *SPARE, ("self.sent <= 2", "available() && self.sent <= 2")],
     "refused Spare names a handler, an effect or the state", None),
    ("another model reaches the effect type", "post", "slot", [
        *SPARE, ("model bag {", "model bag {\n    const Ready = available();"),
        ("model slot {", "model slot {\n    const Ready = true;"),
        ("struct Slot {", "const Ready: Bool;\nstruct Slot {")],
     "refused Spare names a handler, an effect or the state", None),
    *((f"pair borrows the returned {kind} instance", "client", "m", [
        ("effect Net", f"{kind} Net"),
        (CLIENT_RETURN, "let (h, r) = self.net.send(1); (State { ..self, net: h }, h.count())")],
       PAIR_REFUSED, None) for kind in ("effect", "trait")),
    ("pair borrows the returned state", "client", "m", [
        CLIENT_TRAIT, CLIENT_OTHER, (CLIENT_RETURN, "let s2 = self.other(); (s2, s2.net.count())")],
     PAIR_REFUSED, None),
    ("pair projects data from the returned state", "client", "m", [
        CLIENT_TRAIT, CLIENT_OTHER, (CLIENT_RETURN, "let s2 = self.other(); (s2, s2.n)")],
     "safe 2", None),
    ("derived state field follows a step", "client", "m", [
        CLIENT_DERIVED, ("self.n <= 1", "self.twice == self.n + self.n")], "safe 2", None),
    ("derived state field changes after a step", "client", "m", [
        CLIENT_DERIVED, ("self.n <= 1", "self.twice == 0")], 'violation ["false",1]', None),
    # A derived read passes the whole state, and so every plain trait field of it.
    ("derived read before a plain trait slot moves", "client", "m", [
        CLIENT_TRAIT, CLIENT_DERIVED, (SEND, "let x = self.twice; " + SEND)], "safe 2", None),
    *((f"derived read after a plain trait slot moves ({what})", "client", "m", [
        CLIENT_TRAIT, *edits, ("let n = h.count();", f"let n = {read};")], PAIR_VALUE_REFUSED, None)
      for what, edits, read in (("field", [CLIENT_DERIVED], "self.twice"),
                                ("field of the value", CLIENT_DERIVED_PART, "self.twice.a"))),
    ("derived read after an effect operation", "client", "m", [
        CLIENT_DERIVED, ("let n = h.count();", "let n = self.twice;")], "safe 2", None),
    *((f"derived read beside a carried trait slot ({what})", "client", "m", [
        CLIENT_TRAIT, CLIENT_DERIVED, *edits], want, None)
      for what, edits, want in (
          ("data field first", [(CLIENT_STEP, "State { net: self.net, n: self.twice }")], "safe 1"),
          ("slot field first", [("State { n: Int, net: any Net,", "State { net: any Net, n: Int,"),
                                (CLIENT_STEP, "State { net: self.net, n: self.twice }")],
           f"refused step: a field {READS}"),
          ("update", [(CLIENT_STEP, "State { ..self, net: self.net, n: self.twice }")],
           f"refused step: a field {READS}"))),
    ("derived read beside the returned state", "client", "m", [
        CLIENT_TRAIT, CLIENT_DERIVED, (CLIENT_RETURN, "(self, self.twice)")], PAIR_REFUSED, None),
    ("derived read in an argument of a state action", "client", "m", [
        CLIENT_TRAIT, CLIENT_DERIVED, CLIENT_CALLS, (CLIENT_STEP, "self.put(self.twice)")], ARG_REFUSED, None),
    *((f"derived read on {what} ({kind})", "client", "m", [
        ("effect Net", f"{kind} Net"), CLIENT_DERIVED, (CLIENT_STEP, moves + CLIENT_STEP.replace("self.", "s9."))],
       HELPER_REFUSED if kind == "trait" and stale else "safe 2", None)
      for kind in ("effect", "trait")
      for what, moves, stale in (
          ("the moved state", "let s9 = self; let x = self.twice; ", True),
          ("the current state", "let s9 = self; let x = s9.twice; ", False),
          ("a former state", "let s1 = self; let s9 = s1; let x = s1.twice; ", True))),
    ("derived state field exposes a handler", "client", "m", [
        ("net: any Net }", "net: any Net, count: Int = self.net.flight.len() }")],
     "refused derived field count: expected only data reads from self", None),
    ("derived state field exposes a handler via a helper", "client", "m", [
        ("net: any Net }", "net: any Net, count: Int = self.peek() }"),
        ("impl State {", "impl State { fn peek(self) -> Int { self.net.flight.len() }")],
     "refused derived field count: expected only data reads from self", None),
    ("helper reaches a taken slot through another helper", "client", "m", [
        CLIENT_TRAIT,
        ("impl State {", """impl State {
    fn peek(self) -> Int { self.net.count() }
    fn indirect(self) -> Int { self.peek() }"""),
        ("let n = h.count();", "let n = self.indirect();")],
     "refused pair: a value reads a handler, a state or an action", None),
    *((f"helper on moved self reads {what} ({kind})", "client", "m", [
        ("effect Net", f"{kind} Net"), CLIENT_OTHER,
        ("action pair(self)", f"fn peek(self) -> Int {{ {body} }}\n    action pair(self)"),
        ("let (s2, k) = self.pair();", "let s2 = self.other(); let k = self.peek();")],
       want, other) for kind, what, body, want, other in [
           ("trait", "a handler", "self.net.count()", HELPER_REFUSED, None),
           ("trait", "data", "self.n", HELPER_REFUSED, None),
           ("effect", "data", "self.n", "safe 2", None),
           # The reader also forbids indirect effect reads on a stale receiver.
           ("effect", "a handler", "self.net.count()", HELPER_REFUSED, "safe 3"),
       ]),
    ("unselected effect wrapper", "post", "slot", ALTERNATE_CLOCK, "safe 32", None),
    ("unselected effect wrapper leaves a failing invariant", "post", "slot_loses",
     ALTERNATE_CLOCK, 'violation ["false",2]', None),
    ("wildcard alone leaves an unbound effect wrapper", "post", "slot", [
        *ALTERNATE_CLOCK, ("type Clock = Outer;", "type Clock = any Clock;")],
     "refused Outer names a handler, an effect or the state", None),
    ("unbound effect wrapper", "post", "slot", CLOCK_WRAPPER,
     "refused Outer names a handler, an effect or the state", None),
    ("selected effect wrapper", "post", "slot", [*CLOCK_WRAPPER, SELECT_OUTER],
     "refused Outer names a handler, an effect or the state", "safe 32"),
    ("borrowed action on a wrapper", "post", "slot", [
        *WRAPPED_CLOCK, (NOW, f"let k = self.clock.peek(); {NOW}")], "safe 32", None),
    ("borrowed action and the pair returned by a wrapper disagree", "post", "slot", [
        *WRAPPED_CLOCK, (NOW, f"let k = self.clock.peek(); {NOW}"),
        ("(Outer { inner }, t)", "(Outer { inner }, t + 1)"),
        ("sent: self.sent + 1, net: n, clock: d",
         "sent: if t == k { self.sent + 1 } else { 3 }, net: n, clock: d")],
     'violation ["false",1]', None),
    ("borrowed action explores the second result", "post", "slot", [
        *PEEK, (NOW, f"let k = self.clock.peek(); {NOW}"),
        ("sent: self.sent + 1, net: n, clock: d", "sent: k, net: n, clock: d")],
     'violation ["false",1]', None),
    ("borrowed total action after an effect operation", "post", "slot", [
        *PEEK, (NOW, f"{NOW} let k = c.peek();")],
     "safe 32", None),
    ("borrowed partial action after an effect operation", "post", "slot", [
        *PEEK, ("any { self.t, self.t + 3 }", "require self.t < 2; self.t"),
        (NOW, f"{NOW} let k = c.peek();")],
     "uncommitted", None),
    ("borrowed action on a moved field", "post", "slot", [
        *PEEK, (NOW, f"{NOW} let k = self.clock.peek();")],
     "refused stamp: the instance of clock is used twice", None),
    ("borrowed function on the returned instance", "post", "slot", [
        ("effect Clock {", "effect Clock {\n    fn time(&self) -> Int;"),
        ("impl Clock for Wrap {", "impl Clock for Wrap {\n    fn time(&self) -> Int { self.t }"),
        ("let (n, r) = self.net.send(t % 2);", "let (n, r) = self.net.send(c.time() % 2);")],
     "safe 32", None),
    ("trait read before a move", "post", "slot", [
        *PLAIN_CLOCK, (NOW, f"let ready = self.clock.ready(); require ready; {NOW}")], "safe 32", None),
    ("trait read in a guard", "post", "slot", [
        *PLAIN_CLOCK, (NOW, f"require self.clock.ready(); {NOW}")], "safe 32", None),
    ("unused inherent read beside a spec", "post", "slot", PRIVATE_CLOCK, "safe 32", None),
    ("unused inherent read leaves a failing invariant", "post", "slot", [
        *PRIVATE_CLOCK, ("self.sent <= 2", "self.clock.reading() == 0")], 'violation ["false",1]', None),
    ("inherent read through a trait slot", "post", "slot", [
        *PRIVATE_CLOCK, ("self.sent <= 2", "self.clock.secret() == 0")],
     "refused inherent methods beside a trait or spec read on Wrap", None),
    ("inherent read called by the implementation", "post", "slot", [
        *PRIVATE_CLOCK, ("self.t < 3", "self.secret() < 3")],
     "refused inherent methods beside a trait or spec read on Wrap", "safe 32"),
    ("trait spec by value in an invariant", "post", "slot", [
        *VALUE_SPEC, ("self.sent <= 2", "self.clock.reading() < 3")], "safe 32", None),
    ("trait spec by value sees the initial tick", "post", "slot", [
        *VALUE_SPEC, ("self.sent <= 2", "self.clock.reading() == 0")], 'violation ["false",1]', None),
    ("trait spec by value in a guard", "post", "slot", [
        *VALUE_SPEC, (NOW, f"require self.clock.reading() < 3; {NOW}")], f"refused stamp: a guard {READS}", None),
    ("trait spec by value exposed by another method", "post", "slot", [
        *VALUE_SPEC, ("self.t < 3", "self.reading() < 3")], "refused Wrap exposes a spec method", "safe 32"),
    ("trait spec in an invariant", "post", "slot", [
        *PLAIN_CLOCK, ("self.sent <= 2", "self.clock.reading() == 0")], 'violation ["false",1]', None),
    ("trait spec in a guard", "post", "slot", [
        *PLAIN_CLOCK, (NOW, f"require self.clock.reading() < 3; {NOW}")], f"refused stamp: a guard {READS}", None),
    ("trait guard reaches a spec through a borrow", "post", "slot", [
        *PLAIN_CLOCK, ("self.t < 3", "self.reading() < 3"),
        (NOW, f"require self.clock.ready(); {NOW}")], "refused Wrap exposes a spec method", None),
    ("trait instance field", "post", "slot", [
        *PLAIN_CLOCK, ("self.sent <= 2", "self.clock.t < 3")], f"refused few {READS}", None),
    ("trait read after move", "post", "slot", [
        *PLAIN_CLOCK, (NOW, f"{NOW} let ready = self.clock.ready();")],
     "refused stamp: the instance of clock is used twice", None),
    ("a handler returns its own Err", "post", "slot_loses", [
        ("type Sent = | Delivered | Full;", "type Sent = | Delivered | Err;"),
        ("(self, Sent::Full)", "(self, Sent::Err)"),
        ("Sent::Full =>", "Sent::Err =>")], 'violation ["false",2]', None),
    # A single name binds in a let, even when a constructor has that name.
    *((f"operation result bound as {name}", "post", "slot_loses", [
        ("let (n, r) = self.net.send(to);", f"let (n, {name}) = self.net.send(to);"),
        ("match r {", f"match {name} {{")], 'violation ["false",2]', None)
      for name in ("_sent", "Delivered")),
    # receivers
    ("the second operation runs on the old receiver", "init_order", "m", [
        ("h.add(by)",
         "self.right.add(by)")],
     "refused bump_right: the instance of right is used twice", None),
    ("a receiver is used after it is stale", "post", "slot", [
        ("let d = c.tick();\n"
         "        State { ..self",
         "let e = c.tick();\n"
         "        let d = c.tick();\n"
         "        State { ..self")],
     "refused stamp: c is stale", None),
    ("an operation runs on another field", "init_order", "m", [
        ("self.right.add(by)",
         "self.left.add(by)")],
     "refused bump_right: k does not belong into right", None),
    ("an older instance goes back", "init_order", "m", [
        ("let k = h2;",
         "let k = h;")],
     "refused bump_right: h is stale", None),
    ("an instance goes into another field", "init_order", "m", [
        ("Self { ..self, left: l }",
         "Self { ..self, right: l }")],
     "refused bump_left: l does not belong into right", None),
    ("an instance does not go back", "init_order", "m", [
        ("Self { ..self, left: l }",
         "Self { ..self }")],
     "refused bump_left: left keeps a stale instance", None),
    ("the last of two results does not go back", "post", "slot", [
        ("let d = c.tick();\n"
         "        State { ..self, sent: self.sent + 1, net: n, clock: d }",
         "State { ..self, sent: self.sent + 1, net: n }")],
     "refused stamp: clock keeps a stale instance", None),
    ("another name hides a receiver", "post", "slot", [
        ("let d = c.tick();\n"
         "        State { ..self",
         "let c = 1;\n"
         "        let d = c.tick();\n"
         "        State { ..self")],
     "refused stamp: c hides an instance", None),
    # Full literals must return each moved instance to its original slot.
    ("full state puts a log back at its key", "keyed_log", "tail", [
        ("..self, round: self.round + 1, logs: self.logs.update(k, h)",
         "seen: self.seen, round: self.round + 1, logs: self.logs.update(k, h)")],
     "safe 83", None),
    ("full state puts a log at another key", "keyed_log", "tail", [
        ("let h = self.logs[k].append(self.round + 1);", "let j = 1 - k; let h = self.logs[k].append(self.round + 1);"),
        ("..self, round: self.round + 1, logs: self.logs.update(k, h)",
         "seen: self.seen, round: self.round + 1, logs: self.logs.update(j, h)")],
     "refused write: h does not belong into logs", None),
    ("full state borrows before moving a trait", "client", "m", [
        CLIENT_TRAIT, (CLIENT_STEP, "let (h, r) = self.net.send(1); State { net: h, n: h.count() }")],
     "safe 2", None),
    ("full state moves a trait before borrowing", "client", "m", [
        CLIENT_TRAIT, ("n: Int, net: any Net", "net: any Net, n: Int"),
        (CLIENT_STEP, "let (h, r) = self.net.send(1); State { n: h.count(), net: h }")],
     f"refused step: a field {READS}", None),
    # keys
    ("unchanged handlers keep their original keys", "keyed_log", "mem", [
        ("let h = self.logs[k].append(self.round + 1);\n"
         "        State { ..self, round: self.round + 1, logs: self.logs.update(k, h) }",
         "State { ..self, round: self.round + 1, logs: self.logs }"),
        ("self.write(k),\n            self.read(k),\n            self.bump(k)", "self.write(k), self.read(k)")],
     "safe 4", None),
    ("unchanged handlers cannot replace a moved instance", "keyed_log", "mem", [
        ("round: self.round + 1, logs: self.logs.update(k, h)", "round: self.round + 1, logs: self.logs")],
     "refused write: logs keeps a stale instance", None),
    ("the instance goes back at another key", "keyed_log", "mem", [
        ("logs: self.logs.update(k, h) }\n"
         "    }\n"
         "\n"
         "    action read",
         "logs: self.logs.update(1 - k, h) }\n"
         "    }\n"
         "\n"
         "    action read")],
     "refused write: logs takes an instance", None),
    ("the instance goes back at a key of another name", "keyed_log", "mem", [
        ("        let h = self.logs[k].append(self.round + 1);\n"
         "        State { ..self, round: self.round + 1, logs: self.logs.update(k, h) }",
         "        let j = 1 - k;\n"
         "        let h = self.logs[k].append(self.round + 1);\n"
         "        State { ..self, round: self.round + 1, logs: self.logs.update(j, h) }")],
     "refused write: h does not belong into logs", None),
    ("the operation runs at an expression", "keyed_log", "mem", [
        ("self.logs[k].append(self.round + 1)",
         "self.logs[1 - k].append(self.round + 1)")],
     "refused write: the key of logs is no name", None),
    ("the key is hidden before the instance goes back", "keyed_log", "mem", [
        ("let (h, x) = self.logs[k].last();\n"
         "        State { ..self, seen: self.seen.update(k, x)",
         "let (h, k) = self.logs[k].last();\n"
         "        State { ..self, seen: self.seen.update(k, k)")],
     "refused read: k hides the key of an instance", None),
    ("a second instance of the map is taken", "keyed_log", "mem", [
        ("let g = h.append(x + 1);",
         "let g = self.logs[k].append(x + 1);")],
     "refused bump: an instance of logs is used twice", None),
    ("both the operation and the way back use the other key", "keyed_log", "mem", [
        ("        let h = self.logs[k].append(self.round + 1);\n"
         "        State { ..self, round: self.round + 1, logs: self.logs.update(k, h) }",
         "        let j = 1 - k;\n"
         "        let h = self.logs[j].append(self.round + 1);\n"
         "        State { ..self, round: self.round + 1, logs: self.logs.update(j, h) }")],
     "safe 103", None),
    # pairs
    ("the names of a pair are swapped", "keyed_log", "mem", [
        ("let (h, x) = self.logs[k].last();\n"
         "        State",
         "let (x, h) = self.logs[k].last();\n"
         "        State")],
     "refused read: a field reads a handler, a state or an action", None),
    ("the handler gives its pair in the other order", "keyed_log", "tail", [
        ("{ (self, self.last) }",
         "{ (self.last, self) }")],
     "unread gap: type mismatch at 1050", None),
    ("the handler declares its pair in the other order", "keyed_log", "tail", [
        ("action last(self) -> (Tail, Int)",
         "action last(self) -> (Int, Tail)")],
     "refused impl Log for Tail: signature of last", None),
    ("the effect declares its pair in the other order", "keyed_log", "tail", [
        ("action last(self) -> (Self, Int)",
         "action last(self) -> (Int, Self)")],
     "refused operation last returns no Self", None),
    ("the result of an operation is ignored", "post", "slot", [
        ("let (n, r) = self.net.send(t % 2);",
         "let (n, _) = self.net.send(t % 2);")],
     "safe 32", None),
    # bindings
    ("the handlers of two effects are swapped", "post", "slot", [
        ("model slot {\n"
         "    type Net = Slot;\n"
         "    type Clock = Wrap;",
         "model slot {\n"
         "    type Net = Wrap;\n"
         "    type Clock = Slot;")],
     "refused a binding to no handler", None),
    ("a model takes the other handler", "keyed_log", "mem", [
        ("type Log = Mem;",
         "type Log = Tail;")],
     "safe 83", None),
    ("an effect is not bound", "post", "slot", [
        ("model slot {\n"
         "    type Net = Slot;\n"
         "    type Clock = Wrap;",
         "model slot {\n"
         "    type Net = Slot;")],
     "refused an effect is not bound", None),
    ("an effect is bound twice", "post", "slot", [
        ("model slot {\n"
         "    type Net = Slot;",
         "model slot {\n"
         "    type Net = Slot;\n"
         "    type Net = Bag;")],
     "refused an effect bound twice", "safe 32"),
    ("one handler serves two effects", "post", "slot", [
        ("struct Wrap { t: Int }",
         "effect Other { action new() -> Self; }\n"
         "impl Other for Slot { action new() -> Slot { Slot { full: false, to: 0 } } }\n"
         "struct Wrap { t: Int }"),
        ("model slot {\n"
         "    type Net = Slot;",
         "model slot {\n"
         "    type Other = Slot;\n"
         "    type Net = Slot;")],
     "refused a handler bound twice", None),
    ("the model has a base", "post", "slot", [
        ("model slot {\n"
         "    type Net = Slot;",
         "model basis { type Net = Slot; }\n"
         "model slot {\n"
         "    ..basis;")],
     "refused a model with a base", "safe 32"),
    ("the effect is generic", "post", "slot", [
        ("effect Clock {",
         "effect Clock<A> {")],
     "refused generic effect Clock", None),
    # declarations
    ("a handler lacks an operation", "post", "slot", [
        ("    action tick(self) -> Wrap { Wrap { t: (self.t + 1) % 3 } }\n",
         "")],
     "refused impl Clock for Wrap: no tick", None),
    ("private action supplies a constructor", "post", "slot", [
        ("action new() -> Wrap { Wrap { t: 0 } }",
         "action new() -> Wrap { Wrap::empty() }\n    action empty() -> Wrap { Wrap { t: 0 } }")],
     "safe 32", None),
    ("private function changes the initial state", "post", "slot", [
        ("action new() -> Wrap { Wrap { t: 0 } }",
         "action new() -> Wrap { Wrap { t: Wrap::start() } }\n    fn start() -> Int { 1 }"),
        ("fn few(self) -> Bool { self.sent <= 2 }",
         "fn few(self) -> Bool { self.sent > 0 || self.clock.t == 1 }")],
     'violation ["false",1]', None),
    ("private action is no client operation", "post", "slot", [
        ("impl Clock for Wrap {", "impl Clock for Wrap {\n    action skip(self) -> Wrap { self }"),
        ("let d = c.tick();\n        State { clock:", "let d = c.skip();\n        State { clock:")],
     "refused init: Clock has no skip", None),
    ("private actions are forbidden on plain traits", "post", "slot", [
        ("effect Clock {", "trait Clock {"),
        ("impl Clock for Wrap {", "impl Clock for Wrap {\n    action skip(self) -> Wrap { self }")],
     "refused impl Clock for Wrap: other operations", None),
    ("a handler takes another type", "post", "slot", [
        ("action send(self, to: Id) -> (Slot, Sent)",
         "action send(self, to: Int) -> (Slot, Sent)")],
     "refused impl Net for Slot: signature of send", None),
    ("a handler names its parameter otherwise", "post", "slot", [
        ("action send(self, to: Id) -> (Slot, Sent) {\n"
         "        if self.full { (self, Sent::Full) } else { (Slot { full: true, to: to }",
         "action send(self, at: Id) -> (Slot, Sent) {\n"
         "        if self.full { (self, Sent::Full) } else { (Slot { full: true, to: at }")],
     "safe 32", None),
    ("a handler has a function for an operation", "post", "slot", [
        ("    action tick(self) -> Wrap {",
         "    fn tick(self) -> Wrap {")],
     "refused impl Clock for Wrap: signature of tick", None),
    ("a handler gives another type", "post", "slot", [
        ("action now(self) -> (Wrap, Int)",
         "action now(self) -> (Wrap, Id)")],
     "refused impl Clock for Wrap: signature of now", None),
    ("a handler asks the model", "post", "slot", [
        ("    action tick(self) -> Wrap { Wrap { t: (self.t + 1) % 3 } }",
         "    action tick(self) -> Wrap { Wrap { t: (self.t + State::none()) % 3 } }"),
        ("    fn few(self)",
         "    fn none() -> Int { 1 }\n"
         "    fn few(self)")],
     "refused Clock for Wrap names a handler, an effect or the state", "safe 32"),
    ("a field is a set of instances", "post", "slot", [
        ("net: any Net, lost: Int",
         "net: Set<any Net>, lost: Int")],
     "refused State names a handler, an effect or the state", None),
    ("a field is a pair with an instance", "post", "slot", [
        ("net: any Net, lost: Int",
         "net: (any Net, Int), lost: Int")],
     "refused State names a handler, an effect or the state", None),
    ("a field names an effect without any", "post", "slot", [
        ("net: any Net, lost: Int",
         "net: Net, lost: Int")],
     "refused State names a handler, an effect or the state", "safe 32"),
    ("a type has the name of an effect", "post", "slot", [
        ("effect Clock {",
         "struct Clock { x: Int }\n"
         "effect Clock {")],
     "refused a type declared twice", "safe 32"),
    ("return the latest state through two names", "post", "slot", [
        ("self.take(), self.stamp()", "self.take(), { let a = self.stamp(); let b = a; b }")],
     "safe 32", None),
    ("a moved state cannot be returned", "post", "slot", [
        ("self.take(), self.stamp()", "self.take(), { let a = self.stamp(); let b = a; a }")],
     "refused next: a step gives a state", None),
    ("a moved state cannot supply an update base", "post", "slot", [
        ("self.take(), self.stamp()", "self.take(), { let a = self.stamp(); State { ..self, sent: a.sent } }")],
     "refused next: a step changes self, and init does not", None),
    # after an operation
    ("a guard follows an operation", "post", "slot", [
        ("let d = c.tick();\n"
         "        State { ..self",
         "let d = c.tick();\n"
         "        require self.sent < 1;\n"
         "        State { ..self")],
     "refused stamp: a guard after an operation", None),
    ("a guard on the result follows an operation", "post", "slot", [
        ("let (n, to) = self.net.recv();\n"
         "        State",
         "let (n, to) = self.net.recv();\n"
         "        require to == 0;\n"
         "        State")],
     "refused take: a guard after an operation", None),
    ("unused choice after an operation", "post", "slot", UNUSED_CHOICE, "safe 32", None),
    ("a literal with duplicate computed elements retains a choice", "post", "slot", [
        ("State { ..self, sent: self.sent + 1, net: n, clock: d }",
         "any x in {self.sent + 1, self.sent + 1} { State { ..self, sent: x, net: n, clock: d } }")],
     "safe 32", "safe 32"),
    ("one_of still checks the continuation of a nonempty choice", "post", "slot", [
        ("State { ..self, sent: self.sent + 1, net: n, clock: d }",
         "let x = one_of({self.sent + 1, 3}); State { ..self, sent: x, net: n, clock: d }")],
     'violation ["false",1]', "invariant"),
    # Spock skips the walk of an action unused by every model. The reader
    # still applies the static range check even when no model reaches it.
    ("unused choice with a directly written range", "post", "slot", [
        *UNUSED_CHOICE, ("any k: Gap", "any k: 0..0")],
     "refused alternate: a choice after an operation", "safe 32"),
    ("unused choice reached through another action", "post", "slot", [
        *UNUSED_CHOICE, ("self.take(), self.stamp()", "self.via(), self.stamp()")],
     "refused alternate: a choice after an operation", "error"),
    ("unused choice probed by an invariant", "post", "slot", [
        *UNUSED_CHOICE, ("fn few(self) -> Bool { self.sent <= 2 }",
                         "fn few(self) -> Bool { !enabled(self.via()) }")],
     "refused alternate: a choice after an operation", "error"),
    ("a choice from the empty set follows an operation", "post", "slot", [
        ("State { ..self, sent: self.sent + 1, net: n, clock: d }",
         "any x in {} { State { ..self, sent: x, net: n, clock: d } }")],
     "refused stamp: a choice after an operation", None),
    ("a choice from an empty type follows an operation", "post", "slot", [
        ("type Id = 0..2;",
         "type Id = 0..2;\n"
         "type Gap = 0..0;"),
        ("State { ..self, sent: self.sent + 1, net: n, clock: d }",
         "any x: Gap { State { ..self, sent: x, net: n, clock: d } }")],
     "refused stamp: a choice after an operation", "error"),
    ("a match lacks an arm", "post", "slot", [
        ("            Sent::Full => State { ..self, sent: self.sent + 1, lost: self.lost + 1, net: n },\n",
         "")],
     "unread gap: match is not exhaustive at 1954", None),
    ("the second operation may block", "post", "slot", [
        ("let (n, r) = self.net.send(t % 2);",
         "let (n, r) = self.net.recv();")],
     "uncommitted", None),
    ("the second operation chooses from a set", "post", "bag", [
        ("let (n, r) = self.net.send(t % 2);",
         "let (n, r) = self.net.recv();")],
     "uncommitted", None),
    ("the second operation chooses from a type", "post", "slot", [
        ("action send(self, to: Id) -> (Slot, Sent) {\n"
         "        if",
         "action send(self, to: Id) -> (Slot, Sent) {\n"
         "        any q: Id {\n"
         "        if"),
        ("Sent::Delivered) }\n"
         "    }\n"
         "    action recv(self) -> (Slot",
         "Sent::Delivered) } }\n"
         "    }\n"
         "    action recv(self) -> (Slot")],
     "uncommitted", "safe 32"),
    ("a nonempty choice cannot hide a disabled second operation", "post", "slot", [
        ("let (n, r) = self.net.send(t % 2);",
         "let x = one_of({0, 1}); let (n, r) = self.net.recv();")],
     "uncommitted", None),
    ("the second operation chooses between two results", "post", "slot", [
        ("if self.full { (self, Sent::Full) } else { (Slot { full: true, to: to }, Sent::Delivered) }",
         "any { (Slot { full: true, to: to }, Sent::Delivered), (self, Sent::Full) }")],
     "safe 41", None),
    ("the guard is before the operation", "post", "slot", [
        ("let (n, to) = self.net.recv();\n"
         "        State",
         "require self.sent < 2;\n"
         "        let (n, to) = self.net.recv();\n"
         "        State")],
     "safe 21", None),
    ("the remainder by zero follows an operation", "post", "slot", [
        ("sent: self.sent + 1, net: n, clock: d",
         "sent: self.sent + 1 % self.lost, net: n, clock: d")],
     "violation [\"step\"]", None),
    ("the argument of an operation divides by zero", "post", "slot", [
        ("self.net.send(t % 2)",
         "self.net.send(t % self.lost)")],
     "violation [\"step\"]", None),
    ("the handler divides by zero", "post", "slot", [
        ("(self.t + 1) % 3",
         "(self.t + 1) % 0")],
     "unread stop: init faults", None),
    ("the argument of an operation is out of range", "post", "slot", [
        ("self.net.send(t % 2)",
         "self.net.send(t + 5)")],
     "violation [\"false\",0]", None),
    # inspection
    ("an action reads a handler", "post", "slot", [
        ("let (n, to) = self.net.recv();",
         "require self.net.full;\n"
         "        let (n, to) = self.net.recv();")],
     "refused take: a guard reads a handler, a state or an action", None),
    ("a helper reads a handler", "post", "slot", [
        ("    fn few(self) -> Bool { self.sent <= 2 }",
         "    fn few(self) -> Bool { self.sent <= 2 }\n"
         "    fn peek(self) -> Bool { self.net.full }"),
        ("let (n, to) = self.net.recv();",
         "require self.peek();\n"
         "        let (n, to) = self.net.recv();")],
     "refused peek reads a handler, a state or an action", None),
    ("a helper that nothing calls reads a handler", "post", "slot", [
        ("    fn few(self) -> Bool { self.sent <= 2 }",
         "    fn few(self) -> Bool { self.sent <= 2 }\n"
         "    fn peek(self) -> Bool { self.net.full }")],
     "safe 32", None),
    ("an invariant reads a handler", "post", "slot", [
        ("fn few(self) -> Bool { self.sent <= 2 }",
         "fn few(self) -> Bool { self.net.to <= 2 }")],
     "safe 32", None),
    ("an invariant fails through an observer", "post", "slot", [
        ("fn few(self) -> Bool { self.sent <= 2 }",
         "fn few(self) -> Bool { !self.occupied() }\n"
         "    fn occupied(self) -> Bool { self.net.full }")],
     'violation ["false",1]', None),
    ("an action reaches an observer through a helper", "post", "slot", [
        ("fn few(self) -> Bool { self.sent <= 2 }",
         "fn few(self) -> Bool { self.occupied() }\n"
         "    fn occupied(self) -> Bool { self.net.full }"),
        ("let (n, to) = self.net.recv();", "require self.few();\n        let (n, to) = self.net.recv();")],
     f"refused occupied {READS}", None),
    ("a step predicate reaches an observer through its second state", "post", "slot",
     [*second("step_properties", "next.few()"),
      ("fn few(self) -> Bool { self.sent <= 2 }", "fn few(self) -> Bool { self.net.to <= 2 }")],
     f"refused few {READS}", None),
    ("an invariant compares whole handlers", "post", "slot", [
        ("fn few(self) -> Bool { self.sent <= 2 }", "fn few(self) -> Bool { self.net == self.net }")],
     f"refused few {READS}", "safe 32"),
    # Handle judges the invariant. The temporal reader gets the property unchanged.
    ("a temporal observer names a state predicate", "post", "slot", [
        ("    fn few(self)", "    fn valid() -> Temporal { always(State::few) }\n    fn few(self)"),
        ("model slot {\n", "model slot {\n    properties = [State::valid];\n")],
     "safe 32", None),
    ("a temporal observer binds the state", "post", "slot", [
        ("    fn few(self)", "    fn valid() -> Temporal { always(fn(s: State) { s.sent <= 2 }) }\n    fn few(self)"),
        ("model slot {\n", "model slot {\n    properties = [State::valid];\n")],
     "safe 32", None),
    ("a temporal observer compares instances", "post", "slot", [
        ("    fn few(self)",
         "    fn valid() -> Temporal { always(fn(s: State) { s.net == s.net }) }\n    fn few(self)"),
        ("model slot {\n", "model slot {\n    properties = [State::valid];\n")],
     f"refused valid {READS}", "safe 32"),
    ("an action reads the instance it got back", "post", "slot", [
        ("State { ..self, got: self.got.update(to, true), net: n }",
         "State { ..self, got: self.got.update(to, n.full), net: n }")],
     "refused take: a field reads a handler, a state or an action", None),
    ("an action compares instances", "post", "slot", [
        ("let (n, to) = self.net.recv();",
         "require self.net == self.net;\n"
         "        let (n, to) = self.net.recv();")],
     "refused take: a guard reads a handler, a state or an action", None),
    ("a function takes the state", "post", "slot", [
        ("    fn few(self)",
         "    fn same(self, other: State) -> Bool { self.sent == other.sent }\n"
         "    fn few(self)")],
     "refused a parameter of same reads a handler, a state or an action", "safe 32"),
    ("an invariant asks whether a step is enabled", "post", "slot", [
        ("    fn few(self) -> Bool { self.sent <= 2 }",
         "    fn few(self) -> Bool { enabled(self.take()) == self.net.full }")],
     "safe 32", None),
    ("enabled observes the operation without consuming a message", "post", "slot", [
        ("fn few(self) -> Bool { self.sent <= 2 }",
         "fn few(self) -> Bool { enabled(self.net.recv()) == self.net.full }")],
     "safe 32", None),
    ("enabled observes a change after a send", "post", "slot", [
        ("fn few(self) -> Bool { self.sent <= 2 }",
         "fn few(self) -> Bool { !enabled(self.net.recv()) }")],
     'violation ["false",1]', None),
    ("enabled takes an argument from an observed field", "post", "slot", [
        ("fn few(self) -> Bool { self.sent <= 2 }",
         "fn few(self) -> Bool { enabled(self.net.send(self.net.to)) }")],
     "safe 32", None),
    ("enabled in a helper called from a guard", "post", "slot", [
        ("fn few(self) -> Bool { self.sent <= 2 }",
         "fn few(self) -> Bool { enabled(self.net.recv()) }"),
        ("let (n, to) = self.net.recv();", "require self.few(); let (n, to) = self.net.recv();")],
     f"refused few {READS}", None),
    # constructors
    ("a constructor runs outside init", "post", "slot", [
        ("let d = c.tick();\n"
         "        State { ..self",
         "let d = Clock::new();\n"
         "        State { ..self")],
     "refused stamp: a constructor outside init", None),
    ("a handler is built outside init", "post", "slot", [
        ("net: n, clock: d }\n"
         "    }\n"
         "\n"
         "    action next",
         "net: n, clock: Wrap { t: 0 } }\n"
         "    }\n"
         "\n"
         "    action next")],
     "refused stamp: clock takes an instance", None),
    ("init drops an instance", "post", "slot", [
        ("let d = c.tick();\n"
         "        State { clock: d",
         "let d = c.tick();\n"
         "        let e = Clock::new();\n"
         "        State { clock: d")],
     "refused init: an instance is dropped", None),
    ("init puts one instance in two fields", "init_order", "m", [
        ("right: a2, left: b",
         "right: a2, left: a2")],
     "refused init: a2 holds no instance", None),
    ("init puts one instance in a field and a map", "init_order", "m", [
        ("right: a2, left: b",
         "right: a2, left: c")],
     "refused init: c holds no instance", None),
    ("init puts back an older instance", "init_order", "m", [
        ("right: a2, left: b",
         "right: a, left: b")],
     "refused init: a holds no instance", None),
    ("init swaps the instances of two effects", "post", "slot", [
        ("State { clock: d,",
         "State { clock: n,"),
        ("lost: 0, net: n }",
         "lost: 0, net: d }")],
     "refused init: n is no instance of Clock", None),
    ("init runs and lists in another order", "post", "slot", [
        ("State { clock: d, got: { i -> false for i: Id }, sent: 0, lost: 0, net: n }",
         "State { net: n, sent: 0, clock: d, lost: 0, got: { i -> false for i: Id } }"),
        ("let c = Clock::new();\n"
         "        let n = Net::new();\n"
         "        let d = c.tick();",
         "let n = Net::new();\n"
         "        let c = Clock::new();\n"
         "        let d = c.tick();")],
     "safe 32", None),
    # handlers
    ("the result of a handler changes", "post", "bag", [
        ("Bag { flight: self.flight | {to} }, Sent::Delivered",
         "Bag { flight: self.flight | {to} }, Sent::Full")],
     "violation [\"false\",2]", None),
    ("a handler forgets its argument", "keyed_log", "tail", [
        ("Tail { Tail { last: x } }",
         "Tail { Tail { last: self.last } }")],
     "safe 4", None),
    # the rest
    # the second state of a step
    *(row for setting in ("step_properties", "step_constraints") for row in [
        (f"{setting}: a function takes the second state", "post", "slot",
         second(setting, "self.sent <= next.sent"), "safe 32", None),
        (f"{setting}: it compares handlers", "post", "slot",
         second(setting, "self.sent <= next.sent && self.net == next.net"), f"refused mono {READS}", None),
        (f"{setting}: it reads a field of a handler", "post", "slot",
         second(setting, "self.sent <= next.sent || next.net.full"), f"refused mono {READS}", None),
        (f"{setting}: it gives the second state another name", "post", "slot",
         second(setting, "{ let other = next; self.sent <= other.sent }"), f"refused mono {READS}", None),
        (f"{setting}: it asks whether the second state has a step", "post", "slot",
         second(setting, "enabled(next.take()) || self.sent <= next.sent"), f"refused mono {READS}", None),
    ]),
    ("a step constraint excludes a step", "post", "slot", second("step_constraints", "next.sent <= 1"), "safe 7", None),
    # This reader lists the step properties and leaves them open. V11Compose judges them (controls/compose).
    ("a step property is false", "post", "slot", second("step_properties", "self.sent < next.sent"), "safe 32",
     "step_property"),
    ("the step into an excluded state breaks a step property", "post", "slot",
     [*second("step_constraints", "next.sent <= 1"),
      ("    step_constraints = [State::mono];", "    step_constraints = [State::mono];\n"
       "    step_properties = [State::mono];")], "safe 7", "step_property"),
    ("a function takes two states and no setting lists it", "post", "slot",
     second("step_properties", "self.sent <= next.sent")[:1],
     f"refused a parameter of mono {READS}", "safe 32"),
    ("a handler has a function in another block", "post", "slot", [
        ("impl Net for Slot {",
         "impl Slot { fn free(self) -> Bool { !self.full } }\n"
         "impl Net for Slot {"),
        ("require self.full;\n"
         "        (Slot",
         "require !self.free();\n"
         "        (Slot")],
     "safe 32", None),
    ("a choice between two steps follows an operation", "post", "slot", [
        ("State { ..self, sent: self.sent + 1, net: n, clock: d }",
         "any {\n"
         "            State { ..self, sent: self.sent + 1, net: n, clock: d },\n"
         "            State { ..self, sent: 2, net: n, clock: d },\n"
         "        }")],
     "safe 32", None),
]

BUMPS = [
    '{"action": "State::init"}',
    '{"action": "State::bump_left", "args": [1], "ops": [{"op": "left.add", "args": [1], "res": 1}]}',
    '{"action": "State::bump_right", "args": [1], "ops": [{"op": "right.add", "args": [1], "res": 1}, '
    '{"op": "right.add", "args": [1], "res": 2}]}',
    '{"action": "State::bump_cell", "args": [1], "ops": [{"op": "cells.add", "on": 1, "args": [1], "res": 1}]}',
]
READS = [
    '{"action": "State::init"}',
    '{"action": "State::write", "args": [1], "ops": [{"op": "append", "on": 1, "args": [1]}]}',
    '{"action": "State::read", "args": [1], "ops": [{"op": "last", "on": 1, "res": 1}], '
    '"state": {"seen": {"0": 0, "1": 1}}}',
    '{"action": "State::read", "args": [0], "ops": [{"op": "last", "on": 0, "res": 0}]}',
]
CHAIN = [
    '{"action": "State::init"}',
    '{"action": "State::bump", "args": [1], "ops": [{"op": "last", "on": 1, "res": 0}, '
    '{"op": "append", "on": 1, "args": [1]}]}',
    '{"action": "State::read", "args": [1], "ops": [{"op": "last", "on": 1, "res": 1}]}',
]
# Name, source, models, lines, the line to change (from 1), text and replacement, and the line that diverges.
TRACES = [
    ("each field has its own counter", ["init_order::m", "two_counters::m"], BUMPS, None),
    ("the first add is on the left", ["init_order::m", "two_counters::m"], BUMPS, (2, "left.add", "right.add", 2)),
    ("the second add runs on what the first gave", ["init_order::m", "two_counters::m"], BUMPS,
     (3, '"res": 2', '"res": 1', 3)),
    ("the cell is the one of its key", ["init_order::m", "two_counters::m"], BUMPS, (4, '"on": 1', '"on": 0', 4)),
    ("a log per key", ["keyed_log::mem", "keyed_log::tail"], READS, None),
    ("a write goes to its key", ["keyed_log::mem", "keyed_log::tail"], READS, (2, '"on": 1', '"on": 0', 2)),
    ("the other log is still empty", ["keyed_log::mem", "keyed_log::tail"], READS, (4, '"res": 0', '"res": 1', 4)),
    ("two operations at one key", ["keyed_log::mem", "keyed_log::tail"], CHAIN, None),
    ("the second operation keeps the key", ["keyed_log::mem", "keyed_log::tail"], CHAIN,
     (2, '"op": "append", "on": 1', '"op": "append", "on": 0', 2)),
]


def lean(d: Path, name: str, text: str) -> tuple[int, str]:
    """A timeout stops the run and is never a refusal."""
    (d / f"{name}.lean").write_text(text)
    r = subprocess.run([LEAN, "-j1", "-M8000", "-s262144", "-DwarningAsError=true", "-o", f"{name}.olean",
                        f"{name}.lean"], cwd=d, capture_output=True, text=True, timeout=3600,
                       env=dict(os.environ, LEAN_PATH=f"{d}:{BUILD / 'lib'}"))
    (d / f"{name}.log").write_text(r.stdout + r.stderr)
    return r.returncode, r.stdout + r.stderr


def source_dir(name: str) -> Path:
    return Path("controls/handle") if (HERE / f"{name}.spock").is_file() else Path("spock/examples/effects")


def export(d: Path, name: str, out: str, edits: list[tuple[str, str]] = []) -> bool:
    """The graph of a source, with some places changed. False if the parser has no graph for it."""
    place = source_dir(name)
    (d / "src" / place).mkdir(parents=True, exist_ok=True)
    for path in (HERE if place == Path("controls/handle") else EFFECTS).glob("*.spock"):
        shutil.copy(path, d / "src" / place)
    path = d / "src" / place / f"{name}.spock"
    text = path.read_text()
    for old, new in edits:
        if text.count(old) != 1:
            raise SystemExit(f"{name}.spock has {text.count(old)} of {old!r}")
        text = text.replace(old, new)
    path.write_text(text)
    return dump(d / "src", str(place / f"{name}.spock"), d / out)


def dump(cwd: Path, path: str, out: Path) -> bool:
    r = subprocess.run([DUMP, path], cwd=cwd, capture_output=True, timeout=60)
    out.write_bytes(r.stdout)
    return r.returncode == 0 and "root" in json.loads(r.stdout)


def search(d: Path, graph: str, model: str, cert: str) -> str:
    """The line that the search prints, with spaces for tabs."""
    r = subprocess.run([LEAN, "-j1", "--run", OUT / "Run.lean", graph, model, "700", cert], cwd=d,
                       capture_output=True, text=True, timeout=600,
                       env=dict(os.environ, LEAN_PATH=str(BUILD / "lib")))
    lines = (r.stdout + r.stderr).strip().splitlines()
    return lines[-1].replace("\t", " ") if lines else "nothing"


def engine(cwd: Path, path: str, model: str) -> str:
    """The outcome of the Rust engine: `safe N`, `refused` before the search, `error` during it, or the failure."""
    r = subprocess.run([SPOCK, "check", path, "--model", model, "--json", "--no-cache", "--max-distinct", "3000"],
                       cwd=cwd, capture_output=True, text=True, timeout=600)
    found = [x for x in map(json.loads, (x for x in r.stdout.splitlines() if x.startswith("{"))) if "outcome" in x]
    if len(found) != 1:
        return "nothing"
    kind = found[0]["outcome"]["kind"]
    if kind == "ok":
        return f"safe {found[0]['distinct']}"
    return kind if kind != "error" else "error" if found[0]["distinct"] else "refused"


def words(result: str) -> str:
    """A result of the search in the words of `engine`."""
    kind, *rest = result.split(" ")
    if kind == "safe":
        return f"safe {rest[0]}"
    if kind == "violation":
        return {"step": "error", "deadlock": "deadlock", "false": "invariant"}[json.loads(rest[1])[0]]
    return "refused" if kind in ("refused", "unread", "uncommitted") else kind


def row(name: str, good: bool, seen: str) -> Row:
    return name, "ok" if good else "FAILED", seen


def models() -> list[Row]:
    d = OUT / "models"
    d.mkdir()
    for name in dict.fromkeys(name for name, _ in MODELS):
        export(d, name, f"{name}.json")
        listed = json.loads((d / f"{name}.json").read_text())["models"]
        if sorted(listed) != sorted(m for n, m in MODELS if n == name):
            raise SystemExit(f"MODELS and {name}.spock differ: {listed}")

    def run(job: tuple[tuple[str, str], str]) -> list[Row]:
        (name, model), want = job
        seen = search(d, f"{name}.json", model, f"{name}_{model}.cert.json")
        rows = [row(f"{name}::{model}", seen == want, seen)]
        if SPOCK:
            place = source_dir(name)
            says = engine(d / "src" / place, f"{name}.spock", model)
            # The engine reads programs of several files, so it checks the ring.
            good = says.startswith("safe ") if name == "token_ring" else says == words(want)
            rows.append(row(f"engine: {name}::{model}", good, says))
        return rows

    with ThreadPoolExecutor(limited(6)) as pool:
        return [r for rows in pool.map(run, MODELS.items()) for r in rows]


def cases() -> list[Row]:
    """The cases of the Rust front end, one model `m` each."""
    d = OUT / "cases"
    d.mkdir()
    verdicts = {}
    for line in (CASES / "effect_cases/VERDICTS").read_text().splitlines():
        name, reader, says = line.split("\t")
        if reader == "both":
            verdicts[name] = says
    paths = {p.stem: p for part in ("typed_cases", "effect_cases") for p in sorted((CASES / part).glob("*.spock"))}
    if set(paths) != set(verdicts):
        raise SystemExit(f"cases without a verdict: {set(paths) ^ set(verdicts)}")

    def run(name: str) -> Row:
        shutil.copy(paths[name], d)
        title, accepted = f"case: {name}", verdicts[name] == "ok"
        if not dump(d, f"{name}.spock", d / f"{name}.json"):
            return row(title, name == NO_SOURCE and not accepted, "no source")
        seen = search(d, f"{name}.json", "m", f"{name}.cert.json")
        if not accepted:
            return row(title, words(seen) == "refused", seen)
        if name in STRICTER:
            return row(title, seen == STRICTER[name], f"stricter: {seen}")
        if name in ENDLESS:
            return row(title, seen.startswith("large"), seen)
        says = engine(d, f"{name}.spock", "m") if SPOCK else words(seen)
        return row(title, words(seen) == says and words(seen) != "refused", f"{seen}, engine {says}")

    with ThreadPoolExecutor(limited(8)) as pool:
        return list(pool.map(run, verdicts))


def traces() -> list[Row]:
    d = OUT / "traces"
    d.mkdir()
    rows = []
    for i, (name, targets, lines, change) in enumerate(TRACES):
        lines, want = list(lines), "matches"
        if change:
            at, old, new, stops = change
            if old not in lines[at - 1]:
                raise SystemExit(f"line {at} of {name!r} has no {old!r}")
            lines[at - 1] = lines[at - 1].replace(old, new)
            want = f"diverges at {stops}"
        (d / f"{i}.jsonl").write_text("\n".join(lines) + "\n")
        for target in targets:
            file, model = target.split("::")
            r = subprocess.run([SPOCK, "trace", EFFECTS / f"{file}.spock", f"{i}.jsonl", "--model", model, "--json"],
                               cwd=d, capture_output=True, text=True, timeout=60)
            found = json.loads(r.stdout)["outcome"]
            seen = found["kind"] + (f" at {found['line']}" if "line" in found else "")
            rows.append(row(f"trace: {name}: {target}{' (changed)' if change else ''}", seen == want, seen))
    return rows


def theorems(module: str, space: str) -> list[Row]:
    """Compile a file of theorems beside the exported graphs, and audit every theorem in it."""
    d = OUT / "models"
    text = (LANE / f"{module}.lean").read_text()
    names = re.findall(r"^theorem (\w+)", text, re.M)
    code, out = lean(d, module, text)
    if code:
        return [(f"theorems of {module}", "FAILED", out[:300])]
    needs = {n: READERS if re.search("(Bound|Safe|Fails)$", n) else "" for n in names}
    return audit(d, f"{module}Audit", [module], {f"{space}.{n}": needs[n] for n in names})


READERS = "``F0.V11.Handle.normalize, ``F0.V11.readC"


def audit(d: Path, name: str, modules: list[str], roots: dict[str, str]) -> list[Row]:
    text = "".join(f"import {m}\n" for m in [*modules, "V11Audit"])
    code, out = lean(d, name, text + "".join(
        f'#eval auditRoot ``{n} [{need}] "{n}"\n' for n, need in roots.items()))
    # Lean breaks a long line of the report.
    seen = set(re.findall(r"AUDIT ([\w.']+): axioms \[[^\]]*\], legacy 0/0, search 0/0", " ".join(out.split())))
    return [row(f"audit: {n}", code == 0 and n in seen, "audited" if n in seen else out[:200]) for n in roots]


def soundness() -> list[Row]:
    """Audit every theorem of the modules of this lane, whatever model it is applied to."""
    d = OUT / "soundness"
    d.mkdir()
    rows = []
    for module in ("V11HandleCommit", "V11HandleRead", "V11HandleCert"):
        text = (LANE / f"{module}.lean").read_text()
        names = re.findall(r"^theorem ([\w.']+)", text, re.M)
        if len(names) != len(re.findall(r"\btheorem [\w.']+", text)) or not names:
            raise SystemExit(f"{module} has a theorem that the audit does not see")
        rows += audit(d, f"{module}Audit", [module], {f"F0.V11.Handle.{n}": "" for n in names})
    return rows


def data(model: str) -> str:
    return f"""import V11HandleQuote
import CanonicalQuote
{HEADER}
namespace F0.V11.HandleControl
open F0.V11.Handle
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
"""


def coverage(scope: str) -> str:
    """The scope that the search prints, as a term. It has no request here."""
    if scope == "-":
        return ".full"
    names = ", ".join(f'("{k}", {i})' for k, i in (x.split("@") for x in scope.split(",")))
    return f".projected [{names}] []"


def proof(kind: str, rest: list[str], model: str, limited: bool) -> str:
    """A proof of what the search says. A model that is `limited` has a constraint."""
    # The search prints no scope with a violation. Those models leave nothing out.
    why, scope = " ".join(rest), coverage(rest[-1]) if kind == "safe" else ".full"
    if kind == "refused":
        return f"theorem root : SilentH graph model := silentH_of_refused (why := {json.dumps(why)}) kernel_rfl%\n"
    text = f"""def normal : Normal := normal% "graph.json" "{model}"
theorem same : normalize graph model = .ok normal := kernel_rfl%
"""
    if kind == "unread":
        return text + "theorem root : SilentH graph model := silentH_of_unread same kernel_rfl%\n"
    text += f"""def program : Program := handled% "graph.json" "{model}"
def limits : List Constraint := {f'handledLimits% "graph.json" "{model}"' if limited else "[]"}
theorem reads : readC normal.graph model = .ok ⟨program, limits⟩ := kernel_rfl%
"""
    if kind == "uncommitted":
        return text + "theorem root : SilentH graph model := silentH_of_uncommitted same reads kernel_rfl%\n"
    text += f"""theorem bound : BoundH graph model ({scope}) normal ⟨program, limits⟩ :=
  ⟨same, reads, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
"""
    if kind == "safe":
        by = ("safeHC (all := states) bound kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)" if limited
              else "safeH (all := states) bound kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)")
        return text + f"""def states : Tree := tree% "cert.json"
theorem root : SafeH graph model ({scope}) :=
  {by}
"""
    return text + f"""theorem root : ViolationH graph model ({scope}) (trace% "cert.json") (failure% "cert.json") :=
  violationH bound kernel_rfl%
"""


def changed(spec: tuple[str, str, str, list[tuple[str, str]], str, str | None]) -> list[Row]:
    name, file, model, edits, want, other = spec
    d = OUT / re.sub(r"\W+", "_", name)
    d.mkdir()
    if not (export(d, file, "old.json") and export(d, file, "graph.json", edits)):
        return [(name, "FAILED", "no source")]
    seen = search(d, "graph.json", model, "cert.json")
    kind, *rest = seen.split(" ")
    # Of a trace only the failure is compared.
    short = " ".join([kind, *rest[1:]]) if kind == "violation" else f"safe {rest[0]}" if kind == "safe" else seen
    rows = [row(name, short == want, seen)]
    if SPOCK:
        place = d / "src" / source_dir(file)
        says = engine(place, f"{file}.spock", model)
        rows.append(row(f"engine: {name}", says == (other or words(seen)), says))
    if short != want:
        return rows
    limited = any("constraints =" in new for _, new in edits)
    code, out = lean(d, "Control", data(model) + proof(kind, rest, model, limited) + "end F0.V11.HandleControl\n")
    verdict = kind in ("safe", "violation")
    needs = READERS if verdict or kind in ("unread", "uncommitted") else "``F0.V11.Handle.normalize"
    rows += ([(f"proof: {name}", "FAILED", out[:300])] if code
             else audit(d, "ControlAudit", ["Control"], {"F0.V11.HandleControl.root": needs}))
    rows[-1] = (f"proof: {name}", *rows[-1][1:])
    if verdict:
        code, out = lean(d, "Old", data(model) + f"""def old : Normal := normal% "old.json" "{model}"
theorem root : normalize graph model = .ok old := kernel_rfl%
end F0.V11.HandleControl
""")
        rows.append(row(f"old normal form: {name}", bool(code) and "(kernel)" in out, "kernel type mismatch"
                        if "(kernel)" in out else out[:200]))
    return rows


# The modules of the lane that give a verdict its meaning.
MEANING = ["V11Value", "V11Float", "V11FloatRound", "V11FloatWider", "V11FloatCodec", "V11FloatLiteral",
           "V11Core", "V11Elab", "V11Link", "V11Admit", "V11System", "V11Constrain", "V11Handle",
           "V11HandleCommit", "V11HandleRead"]


def meaning() -> list[Row]:
    d = OUT / "meaning"
    d.mkdir()

    def check(name: str, extra: str = "") -> tuple[int, str]:
        allowed = ", ".join(f"`{m}" for m in MEANING)
        return lean(d, name, f"""import V11HandleRead
{extra}import Lean.Elab.Command
open Lean
run_cmd
  let more := (← getEnv).header.moduleNames.filter fun m =>
    "V11".isPrefixOf m.toString && !([{allowed}] : List Name).contains m
  unless more.isEmpty do throwError "the verdict rests on {{more}}"
  if (← getEnv).contains `F0.V11.Tree then throwError "the verdict knows certificates"
""")

    code, out = check("Meaning")
    rows = [row("the verdict rests on no proof checker", code == 0, out[:200] or "clean")]
    for module in ("V11HandleCert", "V11HandleQuote", "V11HandleSearch"):
        code, out = check(f"With{module}", f"import {module}\n")
        seen = "the verdict rests on" in out and module in out
        rows.append(row(f"the verdict with {module}", bool(code) and seen, "noticed" if seen else out[:200]))
    lean(d, "Search", "import V11HandleSearch\ntheorem root : 1 = 1 := rfl\n")
    code, out = lean(d, "SearchAudit", 'import Search\nimport V11Audit\n#eval auditRoot ``root [] "Search"\n')
    seen = "search or second reader" in out
    rows.append(row("audit: search import", bool(code) and seen, "noticed" if seen else out[:200]))
    lean(d, "Axiom", "axiom extra : 1 = 2\ntheorem root : 1 = 2 := extra\n")
    code, out = lean(d, "AxiomAudit", 'import Axiom\nimport V11Audit\n#eval auditRoot ``root [] "Axiom"\n')
    seen = "unexpected axiom extra" in out
    rows.append(row("audit: another axiom", bool(code) and seen, "noticed" if seen else out[:200]))
    return rows


def main() -> None:
    OUT.mkdir()
    (OUT / "Run.lean").write_text("import V11HandleSearch\ndef main := F0.V11.Search.mainH\n")
    rows = models() + cases() + (traces() if SPOCK else [])
    with ThreadPoolExecutor(limited(6)) as pool:
        proved = [pool.submit(theorems, "V11HandleTargets", "F0.V11.HandleTargets"),
                  pool.submit(theorems, "V11HandleControls", "F0.V11.HandleControls"),
                  pool.submit(soundness), pool.submit(meaning)]
        sources = [pool.submit(changed, s) for s in SOURCES]
        rows += [r for f in sources + proved for r in f.result()]
    with (OUT / "controls.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["control", "result", "observed"])
        writer.writerows(rows)
    for r in rows:
        print(*r, sep="\t")
    bad = [r for r in rows if r[1] != "ok"]
    print(f"{len(rows) - len(bad)} of {len(rows)} controls pass")
    raise SystemExit(bool(bad))


if __name__ == "__main__":
    main()
