"""Negative controls: every v1.1 rule, certificate field and audit check, broken in turn.

    python3 -B controls.py BUILD OUT LEAN DUMP

OUT must not exist yet. A source control changes one place in a model that the same run proves
or loads unchanged. It passes only if the search writes no certificate and the kernel proves
that the changed source has no verdict. For edits that became legal, require an audited safety
proof at the exact expected scope. A certificate control changes a certificate that the
same run accepts, and passes only if the kernel proves that the check returns false, or if Lean
rejects the file with the expected message.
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

from prove import HEADER, ROOT

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402
VALID = HERE / "controls/valid.spock"
TYPES = HERE / "controls/types.spock"
CONSTANT = HERE / "controls/constant.spock"
SHARED = HERE / "controls/shared.spock"
LIMITS = HERE / "controls/limits.spock"
CONTROLS = HERE / "controls"
SPECS = ROOT / "spock/specs"
BUILD, OUT, LEAN, DUMP = (Path(x).resolve() for x in sys.argv[1:5])

HOLDERS = "fn holders(t: Task) -> Result<Set<Key>, Int> {\n    let k = holder(t)?;\n    Ok({k})"
FLAGGED = """fn flagged(t: Task) -> Result<Key, Bool> {
    match holder(t) { Ok(k) => Ok(k), Err(_) => Err(false) }
}

"""

# Name, source, model, text to replace, replacement, reason the reader must give.
SOURCES = [
    ("an empty named range is no domain", CONTROLS / "bounds.spock", "vacant",
     "struct Basket { seen: Set<0..(-9223372036854775807 - 1)> }",
     "type Item = 3..3;\nstruct Basket { seen: Set<Item> }", "empty range"),
    ("grouped match, one alternative missing", VALID, "grouped",
     "Idle | Ready | Done(_) => true", "Idle | Done(_) => true", "match is not exhaustive"),
    ("alternatives bind different names", VALID, "grouped",
     "Held { owner, left: _ } | Done(owner)", "Held { owner, left: _ } | Done(who)",
     "alternatives bind different names"),
    ("alternatives bind different types", VALID, "grouped",
     "Held { owner, left: _ } | Done(owner)", "Held { left: owner, owner: _ } | Done(owner)",
     "alternatives bind different names"),
    ("alternative from another type", VALID, "grouped",
     "Idle | Ready | Done(_) => true", "Idle | Ready | Done(_) | None => true",
     "unknown constructor"),
    ("pattern names an unknown payload field", VALID, "grouped",
     "Held { owner, left } =>", "Held { owner, right } =>", "unknown payload field"),
    ("pattern omits a payload field", VALID, "grouped",
     "Held { owner, left } =>", "Held { owner } =>", "missing payload field"),
    ("pattern repeats a payload field", VALID, "grouped",
     "Held { owner, left: _ } |", "Held { owner, left: _, left: _ } |", "repeated payload field"),
    ("pattern has the wrong constructor", VALID, "grouped",
     "Held { owner, left } =>", "Kept { owner, left } =>", "unknown constructor"),
    ("positional pattern on a named payload", VALID, "grouped",
     "Held { owner, left } =>", "Held(owner, left) =>", "payload shape"),
    ("constructor value with an unknown field", VALID, "grouped",
     "Held { owner: k, left: 2 }", "Held { owner: k, right: 2 }", "unknown field"),
    ("constructor value without a field", VALID, "grouped",
     "Held { owner: k, left: 2 }", "Held { owner: k }", "missing field"),
    ("constructor value with a wrong type", VALID, "grouped",
     "Held { owner: k, left: 2 }", "Held { owner: 1, left: 2 }", "type mismatch"),
    ("require let that always matches", VALID, "guarded",
     "require let Done(k) = self.task; Self { ..self, task: Idle, seen: self.seen | {k} }",
     "require let k = self.task; Self { ..self, task: Idle }", "this pattern guards nothing"),
    ("require let with a wrong arity", VALID, "guarded",
     "require let Done(k)", "require let Done(k, _)", "pattern arity"),
    ("comprehension condition is not a Bool", VALID, "subsets",
     "if !(k in self.seen)", "if self.seen", "type mismatch"),
    ("comprehension element of a wrong type", VALID, "subsets",
     "{ k for k: Key if !(k in self.seen) }", "{ 1 for k: Key if !(k in self.seen) }", "type mismatch"),
    ("comprehension over an integer", VALID, "subsets",
     "{ k for k: Key if !(k in self.seen) }", "{ k for k in 3 if !(k in self.seen) }", "binder domain"),
    ("comprehension over an infinite type", VALID, "subsets",
     "{ k for k: Key if !(k in self.seen) }", "{ k for k: Int if k > 0 }", "binder type"),
    ("comprehension over a sequence", VALID, "subsets",
     "{ k for k: Key if !(k in self.seen) }", "{ k for k in self.log }", "sequence domain"),
    # One more than the engine takes, which refuses each of these as well.
    ("set binder past the engine's limit", LIMITS, "sets", "all s: Set<0..=12> { s.len() <= 13 }",
     "all s: Set<0..=20> { s.len() <= 21 }", "binder budget"),
    ("map binder past the engine's limit", LIMITS, "partial", "all m: Map<0..=7, Bool> { m.len() <= 8 }",
     "all m: Map<0..=15, Bool> { m.len() <= 16 }", "binder budget"),
    ("tuple binder past the engine's limit", LIMITS, "pairs", "all p: (0..=69, 0..=69) { p.0 + p.1 <= 138 }",
     "all p: (0..=4096, 0..=4095) { p.0 + p.1 <= 8191 }", "binder budget"),
    ("range binder past the engine's limit", LIMITS, "numbers", "all x: 0..=4999 { x < self.n }",
     "all x: 0..=16777216 { x < self.n }", "binder budget"),
    ("unknown method", VALID, "methods", "self.log.push(k)", "self.log.shove(k)", "method"),
    ("method of another collection", VALID, "methods", "self.log.push(k)", "self.seen.push(k)", "method"),
    ("method argument of a wrong type", VALID, "methods", "self.log.push(k)", "self.log.push(1)", "element type"),
    ("method argument missing", VALID, "methods", "self.count.update(k, self.count[k] + 1)",
     "self.count.update(k)", "method"),
    ("method on the wrong receiver", VALID, "methods", "self.total() < 2", "self.log.total() < 2", "method"),
    ("one_of over a scalar", VALID, "chosen", "one_of(self.fresh())", "one_of(self.total())", "one_of"),
    ("constructor belongs to another type", CONTROLS / "qualified_self.spock", "opens",
     "match Self::Open", "match Self::Locked", "Locked"),
    ("unknown name", VALID, "chosen", "let k = one_of(self.fresh());", "let kk = one_of(self.fresh());", "k"),
    ("two functions of one name", VALID, "chosen", "fn quiet(t: Task) -> Bool {",
     "fn owner(t: Task) -> Bool {", "ambiguous declaration"),
    ("an Option question mark in a Result set literal", VALID, "early",
     "let k = holder(t)?;\n    Ok({k})", "Ok({owner(t)?})", "unknown constructor"),
    # Only the error type of the helper is wrong. `early` still matches on the one that `holders` returns.
    ("a set literal propagating the wrong error type", VALID, "early", HOLDERS,
     FLAGGED + HOLDERS.replace("let k = holder(t)?;\n    Ok({k})", "Ok({flagged(t)?})"), "error type"),
    ("question mark on another error type", VALID, "early", HOLDERS,
     FLAGGED + HOLDERS.replace("holder(t)?", "flagged(t)?"), "error type"),
    ("match on a Result without Err", VALID, "early",
     "let k = holder(t)?;\n    Ok({k})", "match holder(t) { Ok(k) => Ok({k}) }", "match is not exhaustive"),
    ("a function with a built-in name", VALID, "chosen", "fn quiet(t: Task) -> Bool {",
     "fn one_of(t: Task) -> Bool {", "reserved name"),
    ("a variant value in an integer field", CONTROLS / "width_variant.spock", "increases",
     "n: 254u8", "n: u8::Start", "type mismatch"),
    ("one_of annotated with another type", TYPES, "choice", "let x: Int = one_of({1, 2});",
     "let x: Bool = one_of({1, 2});", "type mismatch"),
    ("one_of annotated with a width", TYPES, "choice", "let x: Int = one_of({1, 2});",
     "let x: u8 = one_of({self.i});", "type mismatch"),
    ("alternatives bind Nat and Int", TYPES, "grouped_types", "Right(Nat)", "Right(Int)",
     "alternatives bind different names"),
    ("next takes a different state", CONTROLS / "named_step.spock", "changes",
     "flip(previous: Switch)", "flip(previous: Other)", "action signature"),
    ("next takes the state twice", CONTROLS / "named_step.spock", "changes",
     "flip(previous: Switch)", "flip(self, previous: Switch)", "action signature"),
    ("init returns another type", TYPES, "elements", "model elements { init = State::init;",
     "model elements { init = State::zero;", "state type"),
    ("next returns another type", TYPES, "elements", "model elements { init = State::init; next = State::still;",
     "model elements { init = State::init; next = State::count;", "state type"),
    ("the state is not a struct", TYPES, "elements", "model elements { init = State::init; next = State::still; invariants = [State::ok]; }",
     "model elements { init = Phase::begin; next = Phase::turn; invariants = []; }", "state type"),
    ("an action returns an Int as a Nat", TYPES, "results", "action again() -> Int",
     "action again() -> Nat", "action type"),
    ("an action result is annotated as a Nat", TYPES, "results", "let x = State::again();",
     "let x: Nat = State::again();", "action type"),
    ("a fault in a range helper argument", CONTROLS / "bound_call.spock", "interval",
     "first()..past(1)", "first()..past(1 / 0)", "range bound fault"),
    *((f"a range bound overflows: {name}", CONTROLS / "bound_overflow.spock", "within", old, new, "range bound overflow")
      for name, old, new in (
          ("the type of a constant", "(0 - 1)..=(MAX - 1)", "(0 - 1)..=(MAX + 1)"),
          ("below, in the type of a constant", "(0 - 1)..=(MAX - 1)", "(-MAX - 2)..=(MAX - 1)"),
          ("addition in a field", "x: (-2 * 3)..=(2 * 3)", "x: (-2 * 3)..=(MAX + 1)"),
          ("only on the way", "x: (-2 * 3)..=(2 * 3)", "x: (-2 * 3)..=((MAX + 1) - MAX)"),
          ("multiplication", "x: (-2 * 3)..=(2 * 3)", "x: (-2 * 3)..=(10000000000 * 10000000000)"),
          ("a negative product", "x: (-2 * 3)..=(2 * 3)", "x: (MIN * 2)..=(2 * 3)"),
          ("negation of the least integer", "x: (-2 * 3)..=(2 * 3)", "x: (-2 * 3)..=(-(-MAX - 1))"),
          ("the end of a half-open range", "x: (-2 * 3)..=(2 * 3)", "x: (-2 * 3)..(MAX + 1)"),
          ("the lower end", "x: (-2 * 3)..=(2 * 3)", "x: (MIN - 1)..=(2 * 3)"),
          ("a set in a field", "Set<0..=(4 - 1)>", "Set<0..=(MAX + 1)>"),
          ("an option in a map", "Option<(-1)..=(0 - -1)>", "Option<(-1)..=(0 - MIN)>"),
          ("a payload", "One(0..=(1 + 2))", "One(0..=(MAX + 2))"),
          ("a set in a named payload", "Set<0..=(2 + 2)>", "Set<0..=(MAX + 2)>"),
          ("an alias", "(-MAX - 1)..=(-MAX)", "(-MAX - 2)..=(-MAX)"),
          ("an alias that nothing names", "0..=(6 - 1)", "0..=(MAX + 1)"),
          ("a generic alias that only an unnamed alias uses", "type NotNamed = 0..=(6 - 1);",
           "type Held<T> = (T, 0..=(MAX + 1));\ntype NotNamed = Held<Int>;"),
          ("a parameter of a function that nothing calls", "0..=(1 + 1)", "0..=(MAX + 1)"),
          ("the result of a function that nothing calls", "0..=(1 * 4)", "0..=(MAX * 4)"),
          ("the body of a function that nothing calls", "0..(5 - 2)", "0..(MAX - -2)"),
          ("an action that nothing takes", "0..=(3 + 3)", "0..=(MAX + 3)"),
          ("a branch that is never taken", "0..=(7 - 1)", "(MAX + 1)..=(MAX + 1)"),
          ("a choice", "(three() * 2)..=(-(-6))", "(MAX + 1)..=(MAX + 1)"),
          ("a call and one more", "(top() - 1)..=(top())", "(top() + 1)..=(top() + 1)"),
          ("a negated call", "(top() - 1)..=(top())", "(top() - 1)..=(-(-top() - 1))"))),
    # Spock reads these types before it knows a function.
    *((f"a range bound calls a function: {name}", CONTROLS / "bound_overflow.spock", "within", old, new, "range bound")
      for name, old, new in (
          ("a field", "x: (-2 * 3)..=(2 * 3)", "x: (-2 * 3)..=three()"),
          ("a set in a field", "Set<0..=(4 - 1)>", "Set<0..=three()>"),
          ("a payload", "One(0..=(1 + 2))", "One(0..=three())"),
          ("an alias", "(-MAX - 1)..=(-MAX)", "(-top())..=(-top())"),
          ("an alias that nothing names", "0..=(6 - 1)", "0..=three()"),
          ("a generic alias", "type NotNamed = 0..=(6 - 1);",
           "type Held<T> = (T, 0..=three());\ntype NotNamed = Held<Int>;"))),
    ("a range bound of another width", CONTROLS / "bound_overflow.spock", "within",
     "0..=(6 - 1)", "0..=BYTE", "range bound type"),
    ("two imported constructors without a type", CONTROLS / "left_ctor.spock", "at_cs",
     "Cs == self.pc", "Cs == Cs", "modules: unresolved name Cs"),
    ("a constant with the name of an imported constructor", CONSTANT, "shared",
     "self.other == labels::Pc::Cs", "self.other == Cs", "modules: ambiguous name Cs"),
    ("a shared constructor compared with a method result", SHARED, "untracked",
     "self.get() != labels::Pc::Out", "self.get() != Cs", "modules: ambiguous constructor Cs"),
    ("barriers: one grouped pc missing", SPECS / "barriers.spock", "six",
     "A6 | A7 | A8 | A9 | A10 => B1", "A6 | A8 | A9 | A10 => B1", "match is not exhaustive"),
    ("barriers: last group missing", SPECS / "barriers.spock", "six",
     "A11 | A12 => if self.gate_2 > 0 { B0 } else { B1 },", "", "match is not exhaustive"),
    ("barriers: a pc of the abstract barrier in a group", SPECS / "barriers.spock", "six",
     "A6 | A7 | A8 | A9 | A10 => B1", "A6 | B1 | A7 | A8 | A9 | A10 => B1", "modules: unresolved name B1"),
    ("lock_hs: wrong payload field", SPECS / "lock_hs.spock", "two_procs",
     "Stuttering { ctxt, val } => {\n                require", "Stuttering { ctxt, value } => {\n                require",
     "modules: unknown pattern field"),
    ("lock_hs: wrong constructor", SPECS / "lock_hs.spock", "two_procs",
     "Stuttering { ctxt, val } => {\n                require", "Top { ctxt, val } => {\n                require",
     "modules: unknown pattern field"),
]

C = CONTROLS / "constrained.spock"
T = CONTROLS / "texts.spock"
GOOD = "model good {\n    init = State::zero;\n    next = State::wrap;\n    constraints = [State::small];"
GRID = "{ (a, b) -> if a == b { 1 } else { 0 } for a: Key, b: Key }"


def filters(name: str, setting: str, why: str) -> tuple:
    return name, C, "good", GOOD, GOOD.replace("constraints = [State::small];", setting), why


def body(name: str, old: str, new: str, model: str, why: str) -> tuple:
    return name, T, model, old, new, why


SOURCES += [
    filters("no constraint in the list", "constraints = [];", "empty constraints"),
    filters("a constraint that is no path", "constraints = [small];", "constraint path"),
    filters("a constraint of another type", "constraints = [Other::small];", "constraint owner"),
    filters("an unknown constraint", "constraints = [State::tiny];", "missing or ambiguous method"),
    filters("a constraint that is an action", "constraints = [State::zero];", "constraint signature"),
    filters("two constraint settings", "constraints = [State::small]; constraints = [State::small];",
            "models: F0.Models.Error.duplicateEntry"),
    filters("a step constraint of one state",
            "constraints = [State::small]; step_constraints = [State::small];", "method signature"),
    filters("a constraint, then an empty list of step constraints",
            "constraints = [State::small]; step_constraints = [];", "empty step_constraints"),
    filters("an empty list of constraints, then a step constraint",
            "constraints = []; step_constraints = [State::small];", "empty constraints"),
    filters("a constraint and a terminal state",
            "constraints = [State::small]; terminal = [State::small];", "terminal path"),
    filters("a constraint and an unknown setting",
            "constraints = [State::small]; limits = [State::small];", "unknown: limits"),
    ("a constraint that returns an Int", C, "good", "fn small(self) -> Bool {\n        self.x <= 2",
     "fn small(self) -> Int {\n        self.x", "constraint signature"),
    ("a constraint with a parameter", C, "good", "fn small(self) -> Bool", "fn small(self, y: Int) -> Bool",
     "method signature"),
    ("a constraint without rules", C, "good", "self.x <= 2", "self.x ^ 2 == 0", "operator"),
    body("a character is a string", "mark: 'a'", 'mark: "a"', "lengths", "type mismatch"),
    body("a float of eight bits", "self.heat < 3.0", "self.heat < 3.0f8", "heats_bad", "operand types"),
    body("a literal of another width", "self.heat < 3.0", "self.heat < 3.0f64", "heats_bad", "operand types"),
    body("a float method that does not exist", "self.heat < 3.0", "self.heat.cbrt() < 3.0", "heats_bad", "method"),
    body("an argument for a root", "self.heat < 3.0", "self.heat.sqrt(3.0) < 3.0", "heats_bad", "method"),
    body("the least of two widths", "self.heat < 3.0", "self.heat.min(self.wide) < 3.0", "heats_bad",
         "type mismatch"),
    body("a conversion compared with its operand", "self.heat < 3.0", "self.heat.to_f64() < self.heat", "heats_bad",
         "operand types"),
    body("a float from the bits of another width", "self.heat < 3.0", "self.heat < f32::from_bits(0u8)", "heats_bad",
         "type mismatch"),
    body("a float from no Int", "self.heat < 3.0", "self.heat < f32::from_int()", "heats_bad", "argument count"),
    body("a float function that does not exist", "self.heat < 3.0", "self.heat < f32::epsilon()", "heats_bad", "call"),
    body("two widths of float", "self.heat < 3.0", "self.heat < self.wide", "heats_bad", "operand types"),
    body("table keys out of order", GRID, GRID.replace("(a, b) ->", "(b, a) ->"), "grids", "table key"),
    body("a table key that leaves out a binder", GRID, GRID.replace("(a, b) ->", "a ->"), "grids", "table key"),
    body("a table key given twice", GRID, GRID.replace("(a, b) ->", "(a, a) ->"), "grids", "table key"),
    body("two table binders of one name", GRID, GRID.replace("(a, b) ->", "(a, a) ->").replace("b: Key", "a: Key")
         .replace("a == b", "a == a"), "grids", "table key"),
    body("a computed table key", GRID, GRID.replace("(a, b) ->", "(a, A) ->"), "grids", "table key"),
]

ENDS = "model ends {\n    init = State::zero;\n    next = State::up;\n    terminal = State::done;"
EMPTIES = "model empties {\n    type Key = {a, b};"
SMALL, REPLY = "self.word[i] < SIZE", "fn good(r: Reply) -> Bool {"
SATURATE = "self.u.saturating_add(5) == 255 &&"


def terminal(name: str, setting: str, why: str) -> tuple:
    return name, CONTROLS / "terminal.spock", "ends", ENDS, ENDS.replace("terminal = State::done;", setting), why


def omitted(name: str, setting: str, why: str) -> tuple:
    return name, CONTROLS / "omitted.spock", "empties", EMPTIES, f"{EMPTIES}\n    {setting}", why


def own_ok(name: str, model: str, old: str, new: str, why: str) -> tuple:
    return name, CONTROLS / "own_ok.spock", model, old, new, why


def own_char(name: str, old: str, new: str, why: str) -> tuple:
    return name, CONTROLS / "own_char.spock", "words", old, new, why


HALVES = "self.sum.den == 2"


def own_rational(name: str, new: str, why: str, old: str = HALVES) -> tuple:
    return name, CONTROLS / "own_rational.spock", "halves", old, new, why


def saturate(name: str, new: str, why: str) -> tuple:
    return name, CONTROLS / "widths.spock", "w42", SATURATE, new, why


SOURCES += [
    ("an invariant on a different record", CONTROLS / "state_parameter.spock", "bounded",
     "fn bounded(s: State)", "fn bounded(s: Other)", "predicate signature"),
    terminal("an unknown terminal predicate", "terminal = State::finished;", "finished"),
    terminal("a terminal predicate of another type", "terminal = Small::done;", "terminal owner"),
    terminal("a terminal predicate that is a free function", "terminal = other;", "terminal path"),
    terminal("a list of terminal predicates", "terminal = [State::done];", "terminal path"),
    terminal("a terminal predicate that is a value", "terminal = true;", "terminal path"),
    terminal("a terminal predicate that returns an Int", "terminal = State::level;", "predicate signature"),
    terminal("a terminal predicate with a parameter", "terminal = State::at_least;", "predicate signature"),
    terminal("a terminal predicate that is an action", "terminal = State::up;", "up"),
    terminal("terminal without a deadlock check", "terminal = State::done; deadlock = false;",
             "terminal without deadlock"),
    terminal("two terminal settings", "terminal = State::done; terminal = State::done;",
             "models: F0.Models.Error.duplicateEntry"),
    ("a missing ranking guard", CONTROLS / "guarded_rank.spock", "countdown",
     "when(State::done,", "when(State::missing,", "modules: unresolved member missing"),
    ("a ranking keyword outside rankings", CONTROLS / "guarded_rank.spock", "countdown",
     "invariants = [State::bounded]", "invariants = [when]", "modules: unresolved name when"),
    ("unknown ranking guard", CONTROLS / "guarded.spock", "guarded",
     "when(State::top,", "when(State::missing,", "modules: unresolved member missing"),
    omitted("an empty list of step constraints", "step_constraints = [];", "empty step_constraints"),
    omitted("an empty list of constraints", "constraints = [];", "empty constraints"),
    omitted("an empty list for an unknown setting", "ranking = [];", "unknown: ranking"),
    omitted("a list instead of a log decoder", "log = [];", "unknown: log"),
    omitted("a misspelled inputs setting", "input = [];", "unknown: input"),
    omitted("two inputs settings", "inputs = []; inputs = [];", "models: F0.Models.Error.duplicateEntry"),
    ("a step property that is no property", CONTROLS / "omitted.spock", "empties", "step_properties = [];",
     "step_properties = [3];", "invalid or unsupported: step_properties"),
    ("a declared predicate missing from both invariant lists", CONTROLS / "expect_inductive.spock", "delivery",
     "expect = invariant(State::bounded);", "expect = invariant(State::idle);", "invalid or unsupported: expect"),
    ("a property expectation naming an inductive predicate", CONTROLS / "expect_inductive.spock", "delivery",
     "expect = invariant(State::bounded);", "expect = property(State::bounded);", "invalid or unsupported: expect"),
    ("an unknown inductive invariant", CONTROLS / "omitted.spock", "empties", "inductive = [];",
     "inductive = [State::none];", "invalid or unsupported: inductive"),
    own_ok("a Result beside an own Ok", "known", "self.reply != Some(Missing)",
           "{ let r: Result<Int, Int> = Err(1); self.reply != Some(Missing) }", "reserved name"),
    own_ok("a Result question mark beside an own Ok", "answered", REPLY,
           "fn pass(r: Result<Int, Int>) -> Result<Int, Int> { let x = r?; r }\n\n"
           f"{REPLY}\n    let y = pass(Err(1));", "reserved name"),
    own_ok("a match without the own Err", "answered", "| Missing | Failed(Int)", "| Missing | Err | Failed(Int)",
           "match is not exhaustive"),
    ("a Result beside an own Err", CONTROLS / "reading.spock", "r0", "fn half(",
     "type Status = | Err | Done;\nfn half(", "reserved name"),
    own_ok("a function named Ok", "known", REPLY, f"fn Ok(x: Int) -> Int {{ x }}\n\n{REPLY}", "reserved name"),
    own_ok("a constant named Ok", "known", "model known {", "const Ok: Int;\nmodel known { const Ok = 3;",
           "reserved name"),
    own_ok("a finite type with the element Ok", "known", "model known {",
           "type Extra;\nmodel known { type Extra = {Ok, No};", "reserved name"),
    ("a shadowed Result with type arguments", CONTROLS / "own_result.spock", "delivered",
     "reply: Result", "reply: Result<Int, Int>", "reserved name"),
    own_ok("an own Ok without its payload", "known", "signal: Ok(3)", "signal: Ok", "constructor arguments"),
    own_ok("an own Ok with the payload of another", "known", "reply: Some(Ok)", "reply: Some(Ok(3))",
           "constructor arguments"),
    own_ok("a match without the own Ok", "answered", "        Ok => true,\n", "", "match is not exhaustive"),
    own_char("an alias value compared with a character", SMALL, "self.word[i] != 'a'", "operand types"),
    own_char("a builtin constructor through an alias", SMALL, "Char::from_code(97) == None", "reserved name"),
    own_char("a character pattern on an alias value", SMALL, "match self.word[i] { 'a' => true, _ => false }",
             "pattern type"),
    own_char("a string pattern on an alias value", SMALL, 'match self.word[i] { "a" => true, _ => false }',
             "pattern type"),
    own_char("a qualified pattern through an alias", SMALL, "match self.word[i] { Char::A => true, _ => false }",
             "unknown constructor"),
    own_char("a builtin constructor beside a character pattern", SMALL,
             "match 'a' { 'a' => Char::from_code(97) == None, _ => false }", "reserved name"),
    own_char("a matched character with the alias as its type", SMALL,
             "let c: Char = 'a'; match c { 'a' => true, _ => false }", "type mismatch"),
    ("a bare Some for a source variant", CONTROLS / "option_names.spock", "paired",
     "reply: Reply::Some(7)", "reply: Some(7)", "type mismatch"),
    ("a qualified Some for an Option", CONTROLS / "option_names.spock", "paired",
     "other: Some(8)", "other: Reply::Some(8)", "type mismatch"),
    *((f"no such member: {name}", CONTROLS / "self_member.spock", "owns", "Door::half(2) == 2", new, why)
      for name, new, why in (("a call of the receiver", "Self::half(2) == 2", "call"),
                             ("a callback", "Some(2).map(Self::half) == Some(2)", "callback"),
                             ("an action", "enabled(Self::init())", "enabled"),
                             ("a call through an alias", "Hue::light(1)", "call"),
                             ("a constructor of another type", "Self::Red(1) == Self::Red(1)", "call"))),
    *((f"no type for a bare {name}", CONTROLS / f"{file}.spock", model, old, new,
       f"{name[:4]} without an expected type")
      for file, model, name, old, new in (
          ("bare_option", "holds", "Some in a let", "x: Reply = Some", "x = Some"),
          ("bare_option", "holds", "Some on the left", "self.reply == Some", "Some == self.reply"),
          ("bare_option", "holds", "Some on both sides", "self.reply == Some", "Some == Some"),
          ("bare_option", "holds", "Some in a set", "self.reply == Some", "self.reply in {Some}"),
          ("bare_option", "holds", "Some in a tuple", "self.reply == Some", "(Some, 1) == (self.reply, 1)"),
          ("bare_option", "holds", "Some in a match", "self.reply == Some", "match Some { Some => true, None => false }"),
          ("bare_option", "holds", "Some for an Option", "self.other == None", "self.other == Some"),
          ("bare_option", "holds", "None in a let", "z: Option<Int> = None", "z = None"),
          ("bare_option", "holds", "None on both sides", "None == self.other", "None == None"),
          ("bare_option", "holds", "None in a set", "None == self.other", "None in {None}"))),
    own_char("a struct named Char", "type Char = 0..SIZE;", "struct Char { x: Int }", "reserved name"),
    own_char("a variant type named Char", "type Char = 0..SIZE;", "type Char = | X | Y", "reserved name"),
    own_char("an own alias Rational", "type Char = 0..SIZE;",
             "type Char = 0..SIZE;\ntype Rational = 0..SIZE;", "reserved name"),
    own_char("an own variant type Rational", "type Char = 0..SIZE;",
             "type Char = 0..SIZE;\ntype Rational = | Half | Whole;", "reserved name"),
    own_rational("a decimal for an own Rational", "State { sum: 0.5, seen: {HALF} }", "type mismatch",
                 "State { sum: HALF, seen: {HALF} }"),
    own_rational("no builtin constructor through the record", "Rational::new(1, 2) == HALF", "call"),
    own_rational("no builtin from_int through the record", "Rational::from_int(1) == HALF", "call"),
    own_rational("a built-in rational beside an own Rational", "Rational::new(1, 2) == Rational::new(1, 2)", "call"),
    own_rational("an Int made rational beside an own Rational",
                 "Rational::from_int(1) == Rational::from_int(1)", "call"),
    own_rational("a method new of an own Rational", "Rational::new(1).den == 2", "call"),
    own_rational("rounding an own Rational", "self.sum.floor() == 0", "method"),
    own_rational("ordering an own Rational", "HALF <= self.sum", "operator"),
    ("a test instead of a model", CONTROLS / "driven.spock", "steady", "model steady {", "model steadier {",
     "graph identity"),
    ("a model with assumptions only", CONTROLS / "driven.spock", "steady",
     "model steady {\n    init = State::zero;\n    next = State::up;\n    invariants = [State::small];\n"
     "    deadlock = false;", "fn fits() -> Bool { 1 < 2 }\n\nmodel steady {\n    assumptions = [fits];",
     "init"),
    ("a test inside a model", CONTROLS / "driven.spock", "steady", "invariants = [State::small];",
     "invariants = [State::small]; test = steady_run;", "unknown: test"),
    saturate("saturating arithmetic on an Int", "self.x.saturating_add(5) == 255 &&", "method"),
    saturate("saturating arithmetic on two types", "self.u.saturating_add(self.i) == 255 &&", "type mismatch"),
    saturate("a saturating quotient", "self.u.saturating_div(5) == 255 &&", "method"),
]

RISING = ("model rising {\n    init = State::zero;\n    next = State::fan;\n    invariants = [State::small];\n"
          "    step_constraints = [State::rises];")
RISES = "fn rises(self, next: State) -> Bool {\n        self.x <= next.x"


def step(name: str, setting: str, why: str) -> tuple:
    return (name, CONTROLS / "stepped.spock", "rising", RISING,
            RISING.replace("step_constraints = [State::rises];", setting), why)


def predicate(name: str, new: str, why: str) -> tuple:
    return name, CONTROLS / "stepped.spock", "rising", RISES, new, why


SOURCES += [
    step("a step constraint that is no path", "step_constraints = [rises];", "constraint path"),
    step("a call instead of a step constraint path", "step_constraints = State::rises();", "constraint path"),
    step("a step constraint of another type", "step_constraints = [Other::rises];", "constraint owner"),
    step("an unknown step constraint", "step_constraints = [State::climbs];", "missing or ambiguous method"),
    step("a step constraint that is an action", "step_constraints = [State::jump];", "constraint signature"),
    step("a step constraint of three states", "step_constraints = [State::between];", "method signature"),
    step("a step constraint without self", "step_constraints = [State::pair];", "method signature"),
    step("a step constraint that borrows self", "step_constraints = [State::lent];", "constraint signature"),
    step("a step constraint that returns an Int", "step_constraints = [State::level];", "constraint signature"),
    step("a step constraint on an Int", "step_constraints = [State::above];", "step predicate signature"),
    step("a constraint of two states", "constraints = [State::rises];", "method signature"),
    step("two step constraint settings", "step_constraints = [State::rises]; step_constraints = [State::rises];",
         "models: F0.Models.Error.duplicateEntry"),
    step("a step constraint after a bad one", "step_constraints = [State::rises, State::climbs];",
         "missing or ambiguous method"),
    step("an action constraint", "step_constraints = [State::rises]; action_constraints = [State::rises];",
         "unknown: action_constraints"),
    predicate("a step constraint without rules",
              "fn rises(self, next: State) -> Bool {\n        self.x ^ next.x == 0", "operator"),
    predicate("a step constraint that reads no field of the target",
              "fn rises(self, next: State) -> Bool {\n        self.x <= next.y", "unknown field"),
]

CALM = "model calm { spec = before;"
BOTH = "fn both(self) -> Bool {"


def linked(name: str, old: str, new: str, why: str, model: str = "live") -> tuple:
    return name, CONTROLS / "linked.spock", model, old, new, why


def unseen(name: str, body: str, why: str) -> tuple:
    """One more function in the file. The linker reads it, though no model does."""
    return linked(name, BOTH, f"fn more(self) -> Bool {{ {body} }}\n    {BOTH}", why)


SOURCES += [
    ("a shared constructor without a type", CONTROLS / "shared_variants.spock", "lights",
     "State { lamp: On,", "let choice = On; State { lamp: choice,", "modules: ambiguous constructor On"),
    ("a shared constructor with a payload", CONTROLS / "shared_variants.spock", "lights",
     "| Idle | On", "| Idle | On(Int)", "modules: duplicate declaration"),
    ("a repeated constructor in one type", CONTROLS / "shared_variants.spock", "lights",
     "| Idle | On", "| On | On", "modules: duplicate declaration"),
    linked("two specs of one name", "spec before {", "spec live {", "modules: duplicate declaration"),
    linked("two models of one name", "model filled {", "model live {", "graph identity"),
    linked("a function with the name of a model", "model filled {",
           "fn filled(x: Int) -> Int { x }\nmodel filled {", "modules: duplicate declaration"),
    linked("a function with the name of a spec", "spec before {",
           "fn before(x: Int) -> Int { x }\nspec before {", "modules: duplicate declaration"),
    linked("a type with the name of a model", "type Shade =", "type calm = | On\ntype Shade =",
           "modules: duplicate declaration"),
    linked("two imports of one name", "{limit, calm}", "{limit, live as limit, calm}", "modules: ambiguous import"),
    linked("an import with the name of a module", "{limit, calm}", "{limit, calm as parts}",
           "modules: ambiguous import"),
    linked("a model is imported", "{limit, calm}", "{limit, calm, alone}", "modules: private model"),
    linked("an unknown import", "{limit, calm}", "{limit, calm, loud}", "modules: unresolved import name"),
    linked("an item that no model reads", "type Shade =", "test driven { model = live; }\ntype Shade =",
           "modules: unsupported declaration"),
    linked("a refinement of an unknown spec", "refines = [parts::live", "refines = [parts::loud",
           "modules: unresolved name loud"),
    linked("a refinement of an imported model", "refines = [parts::live", "refines = [parts::alone",
           "modules: unresolved name alone"),
    linked("a refinement of a model", "refines = [parts::live", "refines = [filled",
           "modules: wrong declaration kind filled"),
    linked("a refinement of a spec of another state", "refines = [parts::live", "refines = [before", "map signature"),
    linked("a model that runs a model", CALM, "model calm { spec = filled;", "modules: expected spec", "calm"),
    linked("an inner constructor of another type", "Held { color: Black, .. } => true",
           "Held { color: Grey, .. } => true", "constructor of another type"),
    linked("an inner constructor that no type has", "Held { color: Black, .. } => true",
           "Held { color: Red, .. } => true", "modules: unresolved name Red"),
    linked("an inner pattern for an unknown field", "Held { color: Black, .. } => true",
           "Held { hue: Black, .. } => true", "modules: unknown pattern field"),
    linked("an inner pattern leaves one case out", "Held { color: White, at } => at > 0,\n", "",
           "match is not exhaustive"),
    unseen("a shared constructor in a tuple", "match (Shade::Grey, 0) { (Black, _) => true, _ => false }",
           "modules: ambiguous constructor Black"),
    unseen("a name bound twice in a tuple", "let (a, a) = self.pair; a > 0", "modules: repeated binder"),
    unseen("a name bound twice at two depths",
           "match self.box { Full(Held { at, .. }, at) => true, _ => false }", "modules: repeated binder"),
    unseen("a local spelled like a constructor", "let (Black, b) = self.pair; b > 0", "modules: ambiguous name Black"),
    unseen("a let that may not match", "let (0, b) = self.pair; b > 0", "modules: unsupported destructuring"),
    unseen("a let that takes a constructor apart", "let Full(a, b) = self.box; true",
           "modules: unsupported destructuring"),
    unseen("None in a tuple", "match self.pair { (None, _) => true, _ => false }", "modules: expected Option"),
    unseen("a local outside its arm", "match self.pair { (a, 1) => true, (_, b) => a > 0 }",
           "modules: unresolved name a"),
    unseen("a local in its own initializer", "let (a, b) = (a, 1); b > 0", "modules: unresolved name a"),
]



def queued(name: str, old: str, new: str, why: str) -> tuple:
    return name, CONTROLS / "queued.spock", "steady", old, new, why


TAKES = "require let (n, Black) = self.queue.head();"
SOURCES += [
    queued("a push of a constructor of another type", "self.queue.push((1, Black))", "self.queue.push((1, Grey))",
           "type mismatch"),
    queued("a push with the components turned round", "self.queue.push((1, Black))", "self.queue.push((Black, 1))",
           "modules: ambiguous constructor Black"),
    queued("a push of three components", "self.queue.push((1, Black))", "self.queue.push((1, 1, Black))",
           "modules: ambiguous constructor Black"),
    queued("a shared constructor in an appended list", "self.queue.push((1, Black))", "self.queue ++ [(1, Black)]",
           "modules: ambiguous constructor Black"),
    queued("a shared constructor beside an index", TAKES, "require let (n, Black) = self.queue[0];",
           "modules: ambiguous constructor Black"),
    queued("a require let with the components turned round", TAKES, "require let (Black, n) = self.queue.head();",
           "modules: ambiguous constructor Black"),
    queued("a require let that takes another type apart", TAKES,
           "require let (n, Grey) = self.queue.head();", "constructor of another type"),
    queued("a require let that binds a name twice", TAKES, "require let (n, n) = self.queue.head();",
           "modules: repeated binder"),
    queued("a require let that reads its own name", TAKES, "require let (n, Black) = (n, self.queue.head().1);",
           "modules: unresolved name n"),
    queued("a require let of Some from no Option", "at }) = self.last;", "at }) = self.queue;",
           "modules: expected Option"),
    queued("a local that hides the queue", TAKES,
           "let queue = 1;\n        require let (n, Black) = queue.head();", "modules: ambiguous constructor Black"),
]



def nested(name: str, old: str, new: str, why: str) -> tuple:
    return name, CONTROLS / "nested.spock", "steady", old, new, why


def aside(name: str, body: str, why: str) -> tuple:
    """One more function in the file. The linker reads it, though no model does."""
    return nested(name, "fn dark() ->", f"fn same(c: parts::Color) -> parts::Color {{ c }}\n{body}\nfn dark() ->", why)


BLACK = "modules: ambiguous constructor Black"
ONE = "note: One(Black), last"
SOURCES += [
    # The arguments of a constructor.
    nested("an argument of another type", ONE, "note: One(Grey), last", "type mismatch"),
    nested("the arguments turned round", "note: Both(Black, White), last", "note: Both(White, Black), last",
           "modules: unresolved name White"),
    nested("one argument too many", ONE, "note: One(White, Black), last", BLACK),
    nested("an argument under a qualified constructor", ONE, "note: Note::One(Black), last", BLACK),
    aside("an extra argument of a function", "fn more() -> Bool { same(Black, Black) == parts::Color::White }", BLACK),
    aside("an argument under a local with the name of a constructor",
          "fn more(One: Int) -> Note { One(Black) }", BLACK),
    # The elements of a set or a list, and the set operators.
    nested("an element of another type", "{Held { color: Black, at } for", "{Held { color: Grey, at } for",
           "type mismatch"),
    aside("elements that nothing expects", "fn more() -> Bool { {Black for k in {0}}.len() == 1 }", BLACK),
    aside("elements of a list where a set is expected",
          "fn more() -> Set<parts::Color> { [Black for k in [0]] }", BLACK),
    aside("the condition of a comprehension",
          "fn more() -> Set<parts::Color> { {White for k in {0} if {Black}.len() == k} }", BLACK),
    nested("a set operator with another type", "self.seen | {Black}", "self.seen | {Grey}", "type mismatch"),
    nested("a set operator that nothing expects", "exists c in self.seen { c == Black },", "(self.seen - {Black}).is_empty(),",
           BLACK),
    # The elements of a sequence.
    nested("the elements of a sequence turned round", "(c == Black) == (s == Grey)", "(c == Grey) == (s == Black)",
           "operand types"),
    nested("the elements of an unknown sequence", "all (c, s) in self.log.elements()",
           "all (c, s) in (self.log ++ self.log).elements()", BLACK),
    nested("the elements of a set", "all (c, s) in self.log.elements()", "all (c, s) in {self.log.head()}.elements()",
           BLACK),
    aside("the elements that a struct's own method gives",
          "struct Crate { s: Shade }\nimpl Crate { fn elements(self) -> Set<Shade> { {self.s} } }\n"
          "fn more(b: Crate) -> Bool { exists c in b.elements() { c == Black } }", BLACK),
]

CLIMBS = "    step_properties = [State::rises];\n}\n\n// Holds: no property"


# The shared validator refuses all of these before v1.1 reads the setting. `listing_checks` in
# V11StepControls.lean asks the reader of the setting by itself.
def owed(name: str, setting: str, why: str = "invalid or unsupported: step_properties") -> tuple:
    return (name, CONTROLS / "step_props.spock", "climbs", CLIMBS,
            CLIMBS.replace("step_properties = [State::rises];", setting), why)


SOURCES += [
    owed("a step property of one state", "step_properties = [State::small];"),
    owed("a step property that borrows self", "step_properties = [State::lent];"),
    owed("a step property that returns an Int", "step_properties = [State::level];"),
    owed("a step property on an Int", "step_properties = [State::above];"),
    owed("a step property that is an action", "step_properties = [State::jump];"),
    owed("a step property of another type", "step_properties = [Other::rises];"),
    owed("an unknown step property", "step_properties = [State::climbs];"),
    owed("a step property that is no path", "step_properties = [rises];"),
    owed("a single one-state predicate", "step_properties = State::small;"),
    owed("a step property listed twice", "step_properties = [State::rises, State::rises];"),
    owed("a step property after a good one", "step_properties = [State::rises, State::small];"),
    owed("two step property settings", "step_properties = [State::rises]; step_properties = [State::falls];",
         "models: F0.Models.Error.duplicateEntry"),
]

DERIVED = CONTROLS / "derived.spock"
SOURCES += [
    ("a derived field is also stored", DERIVED, "consistent", "ready: Bool =",
     "ready: Bool, ready: Bool =", "ambiguous declaration"),
    ("a literal supplies a derived field", DERIVED, "consistent", "Dial { value: 0 }",
     "Dial { value: 0, hot: false }", "unknown field"),
    ("a method is not a derived field", DERIVED, "consistent", "require !self.ready;",
     "require !self.cold;", "unknown field"),
]


def expects(name: str, file: str, model: str, old: str, new: str, why: str) -> tuple:
    return name, CONTROLS / f"{file}.spock", model, old, new, why


PROBE = "Some(enabled(self.bump(d)))"
HALF = f"let d = half(self.n)?;\n        {PROBE}"
SOURCES += [
    # The keys of a map are read against its declared type.
    expects("a negative key for a Nat", "map_domain", "natural", "for k in {1} }", "for k in {-1} }", "a negative Nat"),
    expects("a negative key for a Nat beside another", "map_domain", "natural", "for k in {1} }",
            "for k in {1, self.n, -1} }", "a negative Nat"),
    # Spock takes some of these and checks no element. The reader has no such conversion, so it takes none.
    expects("a callback reads the integers of a value as naturals", "callback_types", "parameters",
            "fn(k, v: Seq<Int>) { k == 1 }", "fn(k, v: Seq<Nat>) { k == 1 }", "type mismatch"),
    expects("a callback reads the naturals of a value as integers", "callback_types", "parameters",
            "fn(k, v: Seq<Nat>)", "fn(k, v: Seq<Int>)", "callback parameter type"),
    expects("a callback reads a key at another type", "callback_types", "parameters",
            "fn(k: Seq<Int>, v)", "fn(k: Seq<Nat>, v)", "type mismatch"),
    expects("a callback reads the integers of an element as naturals", "callback_types", "parameters",
            "fn(v: Seq<Int>) { v[0]", "fn(v: Seq<Nat>) { v[0]", "type mismatch"),
    expects("a named callback reads integers as naturals", "callback_types", "parameters",
            "fn whole(v: Seq<Int>)", "fn whole(v: Seq<Nat>)", "callback parameter type"),
    # An action is no value, so it cannot move out of the call with its argument.
    expects("a question mark inside enabled", "enabled_try", "probed", HALF,
            "Some(enabled(self.bump(half(self.n)?)))", "expression"),
    expects("a guarded question mark inside enabled", "enabled_try", "probed", HALF,
            "Some(self.n != 3 && enabled(self.bump(half(self.n)?)))", "expression"),
    expects("a question mark inside steps_to", "enabled_try", "probed", HALF,
            "Some(steps_to(self.bump(half(self.n)?), State { n: self.n + 1 }))", "expression"),
]

SOURCES += [
    # Only the model names atoms, also where a label belongs to one domain.
    expects("a function names an atom", "typed_atom", "typed", "fn still(self) -> Bool { Source == Source }",
            "fn still(self) -> Bool { Source != alone }", "alone"),
    expects("a constant of the spec names an atom", "typed_atom", "typed", "const Same: Bool = Source == Source;",
            "const Same: Bool = Source != alone;", "alone"),
    expects("a constant of a linked spec names an atom", "spec_atom", "linked", "const Same: Bool = Source != Source;",
            "const Same: Bool = Source != alone;", "alone"),
    expects("an import is given an atom", "spec_atom", "linked", "const Flag = Source == Source;",
            "const Flag = Source == alone;", "alone"),
    # The body of a callback is a function.
    expects("a callback in a value of the model names an atom", "atom_order", "in_order",
            "(choose x in {left, right} { true }) == left", "{left, right}.any(fn(x) { x == left })", "left"),
    # Spock puts an atom before a constructor of the same name. The reader picks neither.
    expects("an atom that a constructor shares", "typed_atom", "typed", "const Source = alone;",
            "const Source = left;", "ambiguous atom"),
    expects("an order of atoms beside a variant with the labels", "atom_order", "reversed", "type Dir = up | down;",
            "type Dir = left | right;", "ambiguous atom"),
]

# Former refusals. Check both the reachable states and the scope of the resulting proof.
SAFE_EDITS = [
    ("an own type Result", CONTROLS / "own_ok.spock", "known", "type Signal =",
     "type Result = | Fine\ntype Signal =", 5, ".full"),
    ("a decimal beside an own Rational", CONTROLS / "own_rational.spock", "halves", HALVES, "0.5 == 0.5", 3, ".full"),
    ("to_rational beside an own Rational", CONTROLS / "own_rational.spock", "halves", HALVES,
     "self.sum.num.to_rational() == self.sum.num.to_rational()", 3, ".full"),
    ("an argument of a function", CONTROLS / "nested.spock", "steady", "fn dark() ->",
     "fn same(c: parts::Color) -> parts::Color { c }\nfn more() -> Bool { same(Black) == parts::Color::White }\n"
     "fn dark() ->", 17, ".full"),
    ("a string beside an own Char", CONTROLS / "own_char.spock", "words", SMALL, '"ab".len() == 2', 13, ".full"),
    ("character and string patterns beside an own Char", CONTROLS / "own_char.spock", "words", SMALL,
     """match "aλ" { "a" => false, "aλ" => match "aλ"[1] { 'λ' => true, _ => false }, _ => false }""", 13, ".full"),
    ("a range bound in a generic alias", CONTROLS / "bound_overflow.spock", "within", "type NotNamed = 0..=(6 - 1);",
     "type Held<T> = (T, 0..=(6 - 1));\ntype NotNamed = Held<Int>;", 2, ".full"),
    ("a set of structs that hold a rational", TYPES, "elements", "struct Box { r: Int }",
     "struct Box { r: Rational }", 1, ".full"),
    ("a set of structs that hold a string", TYPES, "elements", "struct Box { r: Int }",
     "struct Box { r: String }", 1, ".full"),
    ("a set of structs that hold a rational deeper", TYPES, "elements", "struct Crate { box: Box }",
     "struct Crate { box: Frac }", 1, ".full"),
    ("a table keyed by a variant that holds a rational", TYPES, "elements", "Low(Int)",
     "Low(Rational)", 1, ".full"),
    ("a set literal of rational structs", TYPES, "literals", "[Frac { r: Rational::new(1, 2) }]",
     "{Frac { r: Rational::new(1, 2) }}", 1, ".full"),
    ("a table literal with rational keys", TYPES, "literals",
     "{ 1 -> Frac { r: Rational::new(1, 2) } }", "{ Frac { r: Rational::new(1, 2) } -> 1 }",
     1, ".full"),
    ("question mark inside an expression", VALID, "early",
     "let k = holder(t)?;\n    Ok({k})", "Ok({holder(t)?})", 15, ".full"),
    ("a setting that only simulation reads", CONTROLS / "omitted.spock", "empties",
     EMPTIES, f"{EMPTIES}\n    inputs = [];", 4,
     '(.projected [("inputs", 1), ("inductive", 5), ("step_properties", 6), '
     '("properties", 7), ("fairness", 8), ("symmetry", 9)] [])'),
    ("the type String beside an own Char", CONTROLS / "own_char.spock", "words",
     ["last: Char,", "last: 0 }", "last: c }"],
     ["last: Char, name: String,", 'last: 0, name: "ab" }', "last: c, name: self.name }"], 13, ".full"),
    ("an own Rational that holds a string", CONTROLS / "own_rational.spock", "halves",
     ["den: Int,", "num: 1, den: 2 }", "den: self.den }", "num: 2, den: 4 }", "num: 2, den: 2 }"],
     ["den: Int,\n    name: String,", 'num: 1, den: 2, name: "a" }', "den: self.den, name: self.name }",
      'num: 2, den: 4, name: "a" }', 'num: 2, den: 2, name: "a" }'], 3, ".full"),
]

# More models that the run must prove unchanged.
PROVED_MODELS = [*(("terminal", m) for m in ("starts_done", "steps_on", "not_asked", "ranged", "cut_off",
                                             "constrained_end")),
                 *(("omitted", m) for m in ("fair", "ranked", "unlogged")), ("linked", "before"),
                 *(("self_member", m) for m in ("owns", "matches", "never_enabled")), ("bare_option", "holds"), ("map_domain", "natural"), ("callback_types", "parameters"),
                 ("enabled_try", "probed"), ("atom_order", "in_order"), ("typed_atom", "typed"), ("spec_atom", "linked"),
                 ("queued", "steady"), ("nested", "steady"), ("own_rational", "halves"), ("driven", "steady"),
                 ("bounds", "vacant"),
                 *(("texts", m) for m in ("half", "exponent", "melt", "square", "flip", "words_order", "words_joined",
                                           "words_set")),
                 *(("floats", m) for m in ("zeros", "tenths", "tenths_single", "eights", "works")),
                 *(("stepped", m) for m in ("one_way", "both", "both_turned", "falling")),
                 *(("limits", m) for m in ("ranged", "subsets", "tables", "numbers", "pairs", "sets", "partial",
                                           "some_keys", "deep", "wrapped", "boxed", "near")),
                 *(("written_types", m) for m in ("bound", "parts", "chosen", "listed"))]

# Models that must give no verdict, or whose failure must be reported and not missed.
# `runaway` never ends. The search stops for want of a stack.
RUNS = [("runtime", "runaway", "stops", "deep recursion"), ("runtime", "wide", "gap", "set budget"),
        ("derived", "stale", "violation", ["false", 0]), ("derived", "fault", "violation", ["fault", 0]),
        ("limits", "many_subsets", "gap", "set budget"),
        *(("limits", f"{m}_bad", "violation", ["false", 0])
          for m in ("ranged", "subsets", "tables", "numbers", "pairs", "sets", "partial", "some_keys", "deep", "wrapped",
                    "boxed", "near")),
        *(("runtime", m, "violation", ["step"])
          for m in ("overflow", "divides", "past_end", "no_key", "guard_fault")),
        ("named_step", "frozen", "violation", ["false", 0]),
        ("runtime", "leaves_range", "violation", ["false", 0]),
        *(("probes", m, "violation", ["fault", 0]) for m in ("in1", "ck", "rem1")),
        ("shared", "copied", "violation", ["false", 1]),
        ("shared", "untracked", "violation", ["false", 1],
         ("a shared constructor compared with a call", "copy(self.other) != labels::Pc::Out", "copy(self.other) != Cs")),
        ("texts", "lengths_bad", "violation", ["false", 0],
         ("strings are elements", "self.tag.len() != 3", 'self.tag in {"a"}')),
        ("qualified_self", "stays_shut", "violation", ["false", 0]),
        *(("self_member", m, "violation", ["false", 0]) for m in ("builds", "names_bare", "calls", "maps_over", "steps",
                                                                   "follows", "wrongly_enabled")),
        ("bare_option", "gone", "violation", ["false", 0]),
        ("names", "shadow_safe", "violation", ["false", 0]),
        ("names", "shadow_match", "violation", ["false", 0]),
        ("width_variant", "stuck", "violation", ["false", 0]),
        ("left_ctor", "not_at_cs", "violation", ["false", 0]),
        ("widths", "w15", "violation", ["fault", 0]),
        ("bound_call", "short", "violation", ["false", 0]),
        ("bounds", "natural", "violation", ["step"]),
        ("bounds", "outside", "violation", ["false", 0]),
        ("constrained", "unsatisfiable", "gap", "no start satisfies the constraints"),
        ("constrained", "masked_deadlock", "violation", ["deadlock"]),
        ("constrained", "order_fault", "violation", ["fault", 0]),
        *(("nat", m, "violation", ["fault", 0]) for m in ("field", "binding", "parameter", "result")),
        *(("nat", m, "violation", ["step"]) for m in ("action_result", "action_no_result")),
        ("nat", "constraint_nat", "gap", "constraint faults"),
        *(("written_types", f"{m}_bad", "violation", ["false", 0]) for m in ("bound", "parts", "chosen", "listed")),
        ("nat_constant", "constant", "violation", ["fault", 0]),
        ("shared_variants", "stopped", "violation", ["false", 0]),
        ("ambiguous", "ambiguous", "violation", ["false", 0]),
        *(("terminal", m, "violation", ["false", 0])
          for m in ("bad_end", "bad_start", "bad_beyond", "bad_on_the_way", "invariant_first")),
        *(("terminal", m, "violation", ["deadlock"]) for m in ("stuck", "half_done", "constrained_stuck")),
        ("state_parameter", "too_small", "violation", ["false", 0]),
        ("terminal", "faults", "violation", ["fault", 0]),
        ("terminal", "ranged_faults", "violation", ["fault", 1]),
        ("terminal", "step_faults", "violation", ["step"]),
        ("guarded_rank", "reaches_zero", "violation", ["false", 0]),
        ("expect_inductive", "stays_idle", "violation", ["false", 0]),
        ("omitted", "fair_bad", "violation", ["false", 0]),
        ("own_result", "stuck", "violation", ["false", 0]),
        ("guarded", "guarded_bad", "violation", ["false", 0]),
        ("own_ok", "not_ok", "violation", ["false", 0]), ("own_ok", "answered", "violation", ["false", 0]),
        ("option_names", "waiting", "violation", ["false", 0]),
        ("own_char", "large_letter", "violation", ["false", 1]),
        ("own_char", "leaves", "violation", ["false", 0]),
        ("own_rational", "too_big", "violation", ["false", 0]),
        ("own_rational", "not_one", "violation", ["false", 0]),
        ("driven", "climbs", "violation", ["false", 0]),
        ("queued", "taken", "violation", ["false", 0]),
        ("nested", "logged", "violation", ["false", 0]), ("nested", "dropped", "violation", ["false", 0]),
        ("widths", "w47", "violation", ["false", 0]),
        # The order of the atoms is that of the model.
        ("atom_order", "reversed", "violation", ["false", 0]),
        # The keys of a map have the type that the binder has.
        ("map_domain", "builtin", "violation", ["false", 0]), ("map_domain", "below", "violation", ["fault", 0]),
        ("stepped", "reaches", "violation", ["false", 0]), ("stepped", "stuck", "violation", ["deadlock"]),
        ("linked", "calm", "violation", ["false", 0]), ("linked", "filled", "violation", ["false", 0]),
        ("linked", "theirs", "violation", ["deadlock"]),
        ("floats", "zeros_bad", "violation", ["false", 1]),
        *(("floats", m, "violation", ["false", 0]) for m in ("nan_bad", "tenths_double_bad")),
        *(("floats", m, "violation", ["false", 1]) for m in ("eights_bad", "works_bad")),
        ("floats", "works_fault", "violation", ["fault", 0]),
        *(("texts", m, "violation", ["false", 0]) for m in ("lengths_bad", "marks_bad", "heats_bad",
                                                           "heats_equal_bad", "grids_bad")),
        *(("texts", m, "violation", ["fault", 0]) for m in ("letters_bad", "mark_order_bad", "stairs_bad"))]

# An engine report is only a hint. Each of these is one that the replay must turn down.
STEPS = [{"state": {"x": x}} for x in (0, 1, 2)]
WITNESSES = [
    ("witness: intact", STEPS, "violation\t3"),
    ("witness: a step is missing", [STEPS[0], STEPS[2]], "gap\tthe witness is no trace of the model"),
    ("witness: the start is missing", STEPS[1:], "gap\tthe witness is no trace of the model"),
    ("witness: it stops early", STEPS[:2], "gap\tthe witness ends in a clean state"),
    ("witness: it is out of order", [STEPS[1], STEPS[0], STEPS[2]], "gap\tthe witness is no trace of the model"),
    ("witness: it leaves the constraints", [*STEPS, {"state": {"x": 9}}], "gap\tthe witness is no trace of the model"),
    ("witness: it is empty", [], "gap\tempty witness"),
    ("witness: a field has another type", [*STEPS[:2], {"state": {"x": "2"}}], "witness: value"),
    ("witness: a field has another name", [*STEPS[:2], {"state": {"y": 2}}], "witness: property not found: x"),
]


def line(out: str, message: str) -> str:
    """The line of Lean's output that carries the message, or its first line."""
    lines = out.splitlines() or ["no output"]
    return next((x for x in lines if message in x), lines[0])[-140:]


def safe_name(text: str) -> str:
    return re.sub(r"\W+", "_", text)


def lean(d: Path, name: str, text: str, seconds: int = 900) -> tuple[int, str]:
    """A timeout stops the run and is never a refusal. The limit leaves room for a busy host."""
    (d / f"{name}.lean").write_text(text)
    r = subprocess.run([LEAN, "-j1", "-M8000", "-s262144", "-DwarningAsError=true", "-o",
                        f"{name}.olean", f"{name}.lean"], cwd=d, capture_output=True, text=True,
                       timeout=seconds, env=dict(os.environ, LEAN_PATH=f"{d}:{BUILD / 'lib'}"))
    (d / f"{name}.log").write_text(r.stdout + r.stderr)
    return r.returncode, r.stdout + r.stderr


def graph(d: Path, source: Path, text: str) -> None:
    """Export a source with the files it uses beside it."""
    src = d / "src/spock/specs"
    src.mkdir(parents=True)
    beside = [CONTROLS / f"{m}.spock" for m in ("labels", "parts", "given")]
    for path in beside if source.parent == CONTROLS else SPECS.glob("*.spock"):
        shutil.copy(path, src)
    (src / source.name).write_text(text)
    data = subprocess.run([DUMP, f"spock/specs/{source.name}"], cwd=d / "src",
                          capture_output=True, check=True, timeout=30).stdout
    (d / "graph.json").write_bytes(data)


def search(d: Path, model: str, *witness: str) -> str:
    (d / "Run.lean").write_text("import V11Search\ndef main := F0.V11.Search.main\n")
    r = subprocess.run([LEAN, "-j1", "--run", "Run.lean", "graph.json", model, "300", *witness], cwd=d,
                       capture_output=True, text=True, timeout=100,
                       env=dict(os.environ, LEAN_PATH=str(BUILD / "lib")))
    (d / "search.log").write_text(r.stdout + r.stderr)
    return (r.stdout + r.stderr).strip()


def refusal_messages() -> None:
    """The direct reader refuses these before handler normalization. Check the original source locations."""
    for example, model, text, kind in [
            ("keyed_log", "mem", "type Log = Mem", "type binding Log"),
            ("keyed_log", "tail", "type Log = Tail", "type binding Log"),
            ("token_ring", "fifo", "effect Net {", "effect Net")]:
        path = f"spock/examples/effects/{example}.spock"
        offset = (ROOT / path).read_bytes().index(text.encode())
        job = OUT / model
        job.mkdir(parents=True)
        (job / "graph.json").write_bytes(subprocess.check_output([DUMP, path], cwd=ROOT))
        message = search(job, model)
        expected = f"{kind} at {path} byte {offset}"
        if not message.startswith("refused\t") or expected not in message or (job / "cert.json").exists():
            raise AssertionError(f"{model}: expected refusal with {expected}, got {message}")
        print(model, message)


def data(model: str) -> str:
    return f"""import V11Cert
import V11Refuse
import CanonicalQuote
{HEADER}
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
"""


def audit(d: Path, root: str, module: str = "Control") -> bool:
    code, text = lean(d, f"{module}Audit", f"import {module}\nimport V11Audit\n"
                      f'#eval auditRoot ``{root} [``F0.V11.readC] "{root}"\n')
    return code == 0 and "legacy 0/0, search 0/0" in text


def source_control(spec: tuple) -> tuple[str, str, str]:
    name, source, model, old, new, why = spec
    d = OUT / safe_name(name)
    text = source.read_text()
    if text.count(old) != 1:
        return name, "BROKEN", f"{text.count(old)} matches"
    graph(d, source, text.replace(old, new))
    found = search(d, model)
    if not found.startswith("refused") or (d / "cert.json").exists():
        return name, "FAILED", found
    # The kernel cannot evaluate a text made by `repr`, so there the search alone reports it.
    refused = ("silent_of_unread kernel_rfl%" if why.startswith("models:") and why in found else
               f"silent_of_refused (why := {json.dumps(why)}) kernel_rfl%")
    code, out = lean(d, "Control", data(model) + f"\ntheorem silent : Silent graph model := {refused}\n")
    if code:
        return name, "FAILED", f"{found} (expected {why})"
    return name, "ok" if audit(d, "silent") else "FAILED", found.split("\t")[1]


def loaded(model: str) -> str:
    return data(model) + f"""def context : Context := ⟨program% "graph.json" "{model}", filters% "graph.json" "{model}"⟩
theorem bound : BoundC graph model context.base.scope context := ⟨kernel_rfl%, rfl⟩
"""


VIOLATION = """theorem root : ViolationC graph model context.base.scope (trace% "cert.json") (failure% "cert.json") :=
  violationC bound kernel_rfl%
"""
LOADS = "theorem root : ∃ c, BoundC graph model context.base.scope c := ⟨context, bound⟩\n"


def base(source: Path, model: str) -> tuple[str, str, str]:
    """The unchanged model: proved here if small, loaded otherwise."""
    name = f"unchanged {source.stem}::{model}"
    d = OUT / safe_name(name)
    graph(d, source, source.read_text())
    found = search(d, model)
    kind = found.splitlines()[-1].split("\t")[0]
    text = loaded(model)
    if kind == "safe":
        text += ('def t : Tree := tree% "cert.json"\ntheorem root : SafeC graph model context.base.scope := '
                 + ("safeC bound kernel_rfl% (kernel_rfl% : Tree.every (goodC context t) t = true)\n"
                    if "constraints" in found else
                    "safeC_of_safe (safe (p := context.base) ⟨kernel_rfl%, rfl⟩ kernel_rfl% "
                    "(kernel_rfl% : clean context.base t t = true))\n"))
    else:
        text += VIOLATION if kind == "violation" else LOADS
    code, _ = lean(d, "Control", text)
    good = code == 0 and audit(d, "root")
    return name, "ok" if good else "FAILED", kind


def safe_edit(name: str, source: Path, model: str, old: str | list[str], new: str | list[str], states: int,
              scope: str) -> tuple[str, str, str]:
    """Several edits are two lists."""
    d = OUT / safe_name(name)
    text = source.read_text()
    edits = [(old, new)] if isinstance(old, str) else zip(old, new, strict=True)
    for before, after in edits:
        if text.count(before) != 1:
            return name, "BROKEN", f"{text.count(before)} matches of {before}"
        text = text.replace(before, after)
    graph(d, source, text)
    found = search(d, model)
    if found.rpartition("\n")[2].split("\t")[:2] != ["safe", str(states)]:
        return name, "FAILED", found
    code, out = lean(d, "Control", loaded(model) + f"""
def t : Tree := tree% "cert.json"
theorem root : SafeC graph model {scope} :=
  safeC_of_safe (safe (p := context.base) (all := t) ⟨kernel_rfl%, kernel_rfl%⟩ kernel_rfl%
    (kernel_rfl% : clean context.base t t = true))
""")
    if code:
        return name, "FAILED", out[:300]
    if not audit(d, "root"):
        return name, "FAILED", "safety proof audit failed"
    return name, "ok", f"safe, {states} states, {scope}"


def runtime_control(file: str, model: str, kind: str, detail: str | list,
                    edit: tuple[str, str, str] | None = None) -> tuple[str, str, str]:
    """A model that loads, and whose start is a gap or whose run meets a fault."""
    name = f"{file}: {model}"
    source = CONTROLS / f"{file}.spock"
    src = source.read_text()
    if edit is not None:
        name, old, new = edit
        if src.count(old) != 1:
            return name, "BROKEN", f"{src.count(old)} matches"
        src = src.replace(old, new)
    d = OUT / safe_name(name)
    graph(d, source, src)
    said = search(d, model)
    found = said.splitlines()[-1].split("\t")
    text = loaded(model)
    if kind == "stops":
        # The kernel has no verdict on it either, so all that is proved is that the source has a meaning.
        if detail not in said or (d / "cert.json").exists() or "safe\t" in said:
            return name, "FAILED", " ".join(found)
        found = [kind, detail]
        text += LOADS
    elif kind in {"gap", "loads"}:
        if found[:2] != ["gap", detail] or (d / "cert.json").exists():
            return name, "FAILED", " ".join(found)
        text += LOADS if kind == "loads" else (
            "theorem root : Silent graph model := silent_of_stuck (c := context) kernel_rfl% kernel_rfl%\n")
    else:
        failure = json.loads((d / "cert.json").read_text())["failure"] if found[0] == kind else None
        if failure != detail:
            return name, "FAILED", f"{found} {failure}"
        text += VIOLATION
    code, out = lean(d, "Control", text)
    good = code == 0 and audit(d, "root")
    return name, "ok" if good else "FAILED", " ".join(found[:2]) if good else out[:200]


def witness_control(spec: tuple) -> tuple[str, str, str]:
    """The search follows a report of the engine only as far as the model does."""
    name, steps, want = spec
    d = OUT / safe_name(name)
    graph(d, C, C.read_text())
    (d / "engine.json").write_text(json.dumps({"trace": steps, "outcome": {"kind": "ok"}}))
    found = search(d, "masked_deadlock", "engine.json").splitlines()[-1]
    good = want in found and (d / "cert.json").exists() == want.startswith("violation")
    return name, "ok" if good else "FAILED", found


def theorems(module: str, space: str, sources: tuple[str, ...]) -> list[tuple[str, str, str]]:
    """Compile a file of theorems on fresh exports, and audit every theorem in it."""
    d = OUT / module
    d.mkdir()
    for name in sources:
        data = subprocess.run([DUMP, f"controls/{name}.spock"], cwd=HERE, capture_output=True, check=True).stdout
        (d / f"{name}.json").write_bytes(data)
    text = (HERE / f"{module}.lean").read_text()
    names = [n for n in re.findall(r"^theorem (\w+)", text, re.M)]
    code, out = lean(d, module, text)
    if code:
        return [(f"theorems of {module}", "FAILED", out[:300])]
    code, out = lean(d, "TheoremsAudit", f"import {module}\nimport V11Audit\n" + "".join(
        f'#eval auditRoot ``F0.V11.{space}.{n} [] "{n}"\n' for n in names))
    seen = set(re.findall(rf"AUDIT F0\.V11\.{space}\.(\w+): .* legacy 0/0, search 0/0", out))
    return [(f"theorem: {n}", "ok" if code == 0 and n in seen else "FAILED", "audited" if n in seen else out[:200])
            for n in names if not n.endswith("Bound")]


# Each file of theorems, its namespace, and the controls it reads.
THEOREMS = [("V11Controls", "Controls", ("constrained", "nat", "terminal", "omitted", "stepped", "linked", "driven")),
            ("V11StepControls", "StepControls", ("step_props",))]

# The modules of this directory that give a claim its meaning. None of them checks a certificate.
MEANING = ["V11Value", "V11Float", "V11FloatRound", "V11FloatWider", "V11FloatCodec", "V11FloatLiteral",
           "V11Core", "V11Elab", "V11Link", "V11Admit", "V11System", "V11Constrain"]


def statement() -> list[tuple[str, str, str]]:
    """No statement rests on a proof checker, and the check notices one that is added."""
    d = OUT / "statement"
    d.mkdir()

    def check(name: str, extra: str = "", root: str = "SourceStatementV11",
              meaning: list[str] = MEANING) -> tuple[int, str]:
        allowed = ", ".join(f"`{m}" for m in meaning)
        return lean(d, name, f"""import {root}
{extra}import Lean.Elab.Command
open Lean
run_cmd
  let more := (← getEnv).header.moduleNames.filter fun m =>
    "V11".isPrefixOf m.toString && !([{allowed}] : List Name).contains m
  unless more.isEmpty do throwError "the statement rests on {{more}}"
  if (← getEnv).contains `F0.V11.Tree then throwError "the statement knows certificates"
""")

    def lookups(name: str, root: str) -> tuple[int, str]:
        """The pinned walk finds a name by its spelling. `root` must not reach that part of it."""
        return lean(d, name, f"""import V11Link
import Lean.Elab.Command
open Lean
run_cmd
  let env ← getEnv
  let pinned := ["resolve", "scopes", "scope", "edge", "pattern", "walk", "walker", "collectTypes", "Scope.symbol",
    "Scope.path", "Scope.typePath", "Scope.valuePath", "Scope.setting", "Scope.function", "Scope.fields",
    "Scope.ctor", "Walker.binders", "Walker.visitBlock", "Walker.visitType", "Walker.kind"].map fun s =>
      s.splitOn "." |>.foldl Name.str `F0.Modules
  for n in pinned do unless env.contains n do throwError "no {{n}}"
  let mut todo := [``{root}]
  let mut seen : NameSet := {{}}
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    if pinned.contains n then throwError "looks names up by {{n}}"
    if let some c := env.find? n then
      todo := c.getUsedConstantsAsSet.toList.filter (fun n => [`F0, `Frontend].any (·.isPrefixOf n)) ++ todo
""")

    code, out = check("Statement")
    rows = [("the statement rests on no proof checker", "ok" if code == 0 else "FAILED", line(out, "rests on"))]
    code, out = lookups("Lookups", "F0.V11.Link.resolve")
    rows.append(("the fallback linker keeps to its own lookups", "ok" if code == 0 else "FAILED", line(out, "looks")))
    code, out = lookups("PinnedLookups", "F0.V11.Link.link")
    rows.append(("the pinned linker does not", "ok" if code and "looks names up by" in out else "FAILED",
                 line(out, "looks")))
    for module in ("V11Replay", "V11ConstrainCert", "V11Search"):
        code, out = check(f"With{module}", f"import {module}\n")
        seen = "the statement rests on" in out and module in out
        rows.append((f"the statement with {module}", "ok" if code and seen else "FAILED", line(out, "rests on")))
    steps = ("StepStatementV11", [*MEANING, "V11Step"])
    code, out = check("StepStatement", "", *steps)
    rows.append(("the step statement rests on no proof checker", "ok" if code == 0 else "FAILED",
                 line(out, "rests on")))
    code, out = check("WithV11StepCert", "import V11StepCert\n", *steps)
    seen = "the statement rests on" in out and "V11StepCert" in out
    rows.append(("the step statement with V11StepCert", "ok" if code and seen else "FAILED", line(out, "rests on")))
    maps = ("RefineStatementV11", [*MEANING, "V11Step", "V11Refine"])
    code, out = check("RefineStatement", "", *maps)
    rows.append(("the refinement statement rests on no proof checker", "ok" if code == 0 else "FAILED",
                 line(out, "rests on")))
    for module in ("V11RefineCert", "V11RefineSearch"):
        code, out = check(f"With{module}", f"import {module}\n", *maps)
        seen = "the statement rests on" in out and module in out
        rows.append((f"the refinement statement with {module}", "ok" if code and seen else "FAILED",
                     line(out, "rests on")))
    assumed = [*maps[1], "V11AssumeEval", "V11Assume"]
    normal = ["V11Handle", "V11HandleCommit", "V11HandleRead", "V11Specialize", "V11SpecializeRead"]
    composed = [*maps[1], *normal, "V11LinkImports", "V11Compose"]
    fairness = ["V11Temporal", "V11FairRefine", "V11Behavior"]
    for what, root, meaning, checkers in (
            ("assumption", "AssumeStatementV11", assumed, ("V11AssumeCert", "V11AssumeSearch")),
            ("language", "LanguageStatementV11", [*assumed, *normal],
             ("V11HandleCert", "V11HandleSearch", "V11SpecializeCert", "V11AssumeRules")),
            ("temporal", "TemporalStatementV11", [*maps[1], "V11Temporal"],
             ("V11TemporalCert", "V11TemporalQuote", "V11TemporalSearch")),
            ("composed", "ComposeStatementV11", composed,
             ("V11ComposeCert", "V11ComposeQuote", "V11ComposeSearch", "V11LinkImportsSearch")),
            ("fair", "FairRefineStatementV11", [*maps[1], "V11Temporal", "V11FairRefine"],
             ("V11FairRefineCert", "V11FairRefineQuote", "V11FairRefineSearch")),
            ("behavior", "BehaviorStatementV11", [*maps[1], *fairness],
             ("V11BehaviorCert", "V11BehaviorQuote", "V11BehaviorSearch")),
            ("placed behavior", "PlacedBehaviorStatementV11", [*composed, *fairness],
             ("V11BehaviorCert", "V11BehaviorSearch", "V11ComposeCert")),
            ("orbit", "OrbitStatementV11", [*MEANING, "V11Step", "V11Orbit"],
             ("V11OrbitCert", "V11OrbitQuote", "V11OrbitSearch")),
            ("ranking", "RankingStatementV11", [*maps[1], "V11Ranking", "V11Temporal"],
             ("V11StepCert", "V11Search"))):
        module_name = what.replace(" ", "")
        code, out = check(f"{module_name}Alone", "", root, meaning)
        rows.append((f"the {what} statement rests on no proof checker", "ok" if code == 0 else "FAILED",
                     line(out, "rests on")))
        for module in checkers:
            code, out = check(f"{module_name}With{module}", f"import {module}\n", root, meaning)
            seen = "the statement rests on" in out and module in out
            rows.append((f"the {what} statement with {module}", "ok" if code and seen else "FAILED",
                         line(out, "rests on")))
    return rows


# Certificate controls. Each is a statement about the accepted certificate of `guarded`, or a
# file that Lean must reject with the text given.
PROVED = [
    ("a state is missing", "theorem root : (program.starts.all short.has && clean program short short) = false"),
    ("a state is changed", "theorem root : (program.starts.all odd.has && clean program odd odd) = false"),
    ("states are out of order", "theorem root : (program.starts.all bent.has && clean program bent bent) = false"),
    ("the start state is missing", "theorem root : program.starts.all rootless.has = false"),
    ("an empty state set", "theorem root : program.starts.all Tree.leaf.has = false"),
    ("a v1.0 state is missing", "theorem root : agreeOn graph model program oldShort oldShort = false"),
]
TRACE = [
    ("the trace skips a state", "theorem root : broken program [last] failure = false"),
    ("the trace stops early", "theorem root : broken program first failure = false"),
    ("the trace reports another failure", "theorem root : broken program trace .deadlock = false"),
    ("the trace reports another slot", "theorem root : broken program trace (.predicateFalse 0) = false"),
    ("an empty trace", "theorem root : broken program [] failure = false"),
]
REJECTED = [
    ("a certificate of another policy", '"policy":"canonical-v11/1"', '"policy":"canonical-finite/1"',
     "certificate policy canonical-finite/1"),
    ("a certificate without a policy", '"policy":"canonical-v11/1",', "", "String expected"),
]


def certificates() -> list[tuple[str, str, str]]:
    results = []
    d = OUT / "certificate_base"
    graph(d, VALID, VALID.read_text())
    if "safe" not in search(d, "guarded"):
        return [("certificate base", "FAILED", "no certificate")]
    cert = json.loads((d / "cert.json").read_text())
    old = json.loads((d / "old.json").read_text()) if (d / "old.json").exists() else None
    states = cert["states"]
    start = next(i for i, v in enumerate(states) if v["a"][0]["k"] == 0 and v["a"][1] == [])

    def write(name: str, vs: list) -> None:
        (d / name).write_text(json.dumps(cert | {"states": vs}))

    gone = 5 if start != 5 else 6
    changed = json.loads(json.dumps(states))
    changed[gone]["a"][1] = [{"k": 7, "a": []}]
    write("short.json", states[:gone] + states[gone + 1:])
    write("odd.json", changed)
    write("bent.json", [states[-1], *states[1:-1], states[0]])
    write("rootless.json", states[:start] + states[start + 1:])
    head = data("guarded") + 'def program : Program := program% "graph.json" "guarded"\n'
    head += "".join(f'def {n} : Tree := tree% "{n}.json"\n' for n in ("short", "odd", "bent", "rootless"))
    jobs = []
    for i, (name, statement) in enumerate(PROVED):
        if "oldShort" in statement:
            continue
        jobs.append((name, d, f"Proved{i}", head + statement + " := kernel_rfl%\n"))
    # The scope and the graph are part of the claim.
    jobs.append(("a claim of another scope", d, "Scope", head + """
theorem root : ¬ SafeC graph model (.projected [("symmetry", 9)] []) :=
  (wrong_scope (c := ⟨program, []⟩) kernel_rfl% (by decide)).1
"""))
    t = OUT / "trace_base"
    graph(t, VALID, VALID.read_text())
    if "violation" not in search(t, "subsets_seen"):
        return [("trace base", "FAILED", "no trace")]
    trace_head = data("subsets_seen") + """def program : Program := program% "graph.json" "subsets_seen"
def trace : List V := trace% "cert.json"
def failure : SourceSem.Failure := failure% "cert.json"
def last : V := trace.head!
def first : List V := trace.tail
"""
    for i, (name, statement) in enumerate(TRACE):
        jobs.append((name, t, f"Trace{i}", trace_head + statement + " := kernel_rfl%\n"))
    # Agreement, on a v1.0 model of the corpus.
    a = OUT / "agreement_base"
    die = SPECS / "die_hard.spock"
    graph(a, die, die.read_text())
    search(a, "die_hard")
    olds = json.loads((a / "old.json").read_text())
    (a / "oldShort.json").write_text(json.dumps(olds[:3] + olds[4:]))
    jobs.append(("a v1.0 state is missing", a, "Old", data("die_hard") + """
def program : Program := program% "graph.json" "die_hard"
def oldShort : Old := old% "oldShort.json"
""" + PROVED[-1][1] + " := kernel_rfl%\n"))

    def run(job: tuple) -> tuple[str, str, str]:
        name, where, module, text = job
        code, out = lean(where, module, text)
        good = code == 0 and audit_checked(where, module)
        return name, "ok" if good else "FAILED", "check is false" if good else out[:200]

    def audit_checked(where: Path, module: str) -> bool:
        code, out = lean(where, f"{module}Audit", f"import {module}\nimport V11Audit\n"
                         f'#eval auditRoot ``root [] "{module}"\n')
        return code == 0 and "legacy 0/0, search 0/0" in out

    with ThreadPoolExecutor(limited(3)) as pool:
        results += pool.map(run, jobs)
    text = (d / "cert.json").read_text()
    for i, (name, a_, b_, message) in enumerate(REJECTED):
        if text.count(a_) != 1:
            results.append((name, "BROKEN", a_))
            continue
        (d / f"rejected{i}.json").write_text(text.replace(a_, b_))
        code, out = lean(d, f"Rejected{i}", head + f'def t : Tree := tree% "rejected{i}.json"\n')
        results.append((name, "ok" if code and message in out else "FAILED", line(out, message)))
    # A program literal does not fit another graph, nor a tampered state set a proof.
    kernel = [("the program of another model", d, 'theorem root : read graph "chosen" = .ok program := kernel_rfl%\n'),
              ("a proof over a changed state set", d,
               "theorem root : clean program short short = true := kernel_rfl%\n")]
    for i, (name, where, statement) in enumerate(kernel):
        code, out = lean(where, f"Kernel{i}", head + statement)
        results.append((name, "ok" if code and "(kernel)" in out else "FAILED", "kernel type mismatch"))
    audits = [
        ("audit: sorry", "theorem root : 1 = 1 := by sorry", "", "unexpected axiom sorryAx", False),
        ("audit: compiled evaluation", "theorem root : 2 + 2 = 4 := by native_decide", "", "unexpected axiom", True),
        ("audit: search import", "import V11Search\ntheorem root : 1 = 1 := rfl", "", "search or second reader", True),
        ("audit: second reader",
         "import Canonical\ntheorem root : SourceSem.load = SourceSem.load := rfl", "",
         "search or second reader", True),
        ("audit: unused reader", "theorem root : 1 = 1 := rfl", "``F0.V11.read", "does not use", True)]
    e = OUT / "audit_base"
    e.mkdir()
    for i, (name, text, needs, message, strict) in enumerate(audits):
        body = text if text.startswith("import") else "import V11Agree\n" + text
        (e / f"A{i}.lean").write_text(body + "\n")
        flags = [] if not strict else ["-DwarningAsError=true"]
        subprocess.run([LEAN, "-j1", *flags, "-o", f"A{i}.olean", f"A{i}.lean"], cwd=e, check=True,
                       capture_output=True, env=dict(os.environ, LEAN_PATH=str(BUILD / "lib")))
        code, out = lean(e, f"A{i}Audit", f"import A{i}\nimport V11Audit\n"
                         f'#eval auditRoot ``root [{needs}] "A{i}"\n')
        results.append((name, "ok" if code and message in out else "FAILED", line(out, message)))
    return results


def construct_locations() -> None:
    """Two calls to the same generic function in different actions, before specialization."""
    path = "spock/examples/generic_pipeline.spock"
    source = (ROOT / path).read_bytes()
    raw = subprocess.check_output([DUMP, path], cwd=ROOT)
    for model, action in [("calibrated_batch", "calibrate_clamped"), ("unclipped_gain", "calibrate_raw")]:
        job = OUT / model
        job.mkdir(parents=True)
        (job / "graph.json").write_bytes(raw)
        start = source.index(b"map_seq(", source.index(f"action {action}(".encode()))
        expected = f"generic function in State::{action} at {path} bytes {start}.."
        found = search(job, model)
        if not found.startswith("refused\t") or expected not in found or (job / "cert.json").exists():
            raise AssertionError(f"{model}: expected refusal with {expected}, got {found}")
        print(model, found)


def main() -> None:
    OUT.mkdir()
    models = sorted({(s, m) for _, s, m, *_ in SOURCES} | {(VALID, "subsets_seen"), (C, "cut_off")}
                    | {(CONTROLS / f"{s}.spock", m) for s, m in PROVED_MODELS})
    with ThreadPoolExecutor(limited(8)) as pool:
        certificate, meaning = map(pool.submit, (certificates, statement))
        proved = [pool.submit(theorems, *t) for t in THEOREMS]
        witnesses = [pool.submit(witness_control, w) for w in WITNESSES]
        bases = [pool.submit(base, s, m) for s, m in models]
        sources = [pool.submit(source_control, s) for s in SOURCES]
        edits = [pool.submit(safe_edit, *s) for s in SAFE_EDITS]
        runs = [pool.submit(runtime_control, *s) for s in RUNS]
        rows = [f.result() for f in bases + sources + edits + runs + witnesses]
        rows += [row for f in proved for row in f.result()] + certificate.result() + meaning.result()
    with (OUT / "controls.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["control", "result", "observed"])
        writer.writerows(rows)
    for row in rows:
        print(*row, sep="\t")
    bad = [r for r in rows if r[1] != "ok"]
    print(f"{len(rows) - len(bad)} of {len(rows)} controls pass")
    raise SystemExit(bool(bad))


if __name__ == "__main__":
    main()
