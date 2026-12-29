"""The library methods the reader handles, including text, Option and Result.

    python3 -B run.py BUILD OUT LEAN DUMP [SPOCK]

BUILD is a build with the modules of ../generic (just build there), and OUT must not exist yet. The run

- searches one model that holds and one that fails for each method that Spock accepts (METHODS), and compares the
  outcome with library.tsv, which so says what is read. With SPOCK it compares the Rust engine as well. That is
  observed evidence and never a verdict;
- searches the two models of two.spock, whose callbacks are in another file;
- proves each of the CASES in the kernel and audits the proof: a verdict where there is
  one, or that there is none. With SPOCK it compares the engine with each. Where the engine does say something, and
  nothing is read here, the case has what it says.

The helpers are those of ../generic/run.py, which has the same arguments.
"""
import csv
import json
import os
import re
import runpy
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
generic = runpy.run_path(str(HERE.parent / "generic/run.py"))
BUILD, OUT, LEAN, SPOCK = (generic[x] for x in ("BUILD", "OUT", "LEAN", "SPOCK"))
program, dump, engine, words, small, row, limited = (
    generic[x] for x in ("program", "dump", "engine", "words", "small", "row", "limited"))
Row = tuple[str, str, str]

# The state counts from 2 to 4. half is None at 3, and low is Err at 3 and 4.
HELP = """fn half(x: Int) -> Option<Int> { if x % 2 == 0 { Some(x / 2) } else { None } }
fn low(x: Int) -> Result<Int, Int> { if x < 3 { Ok(x) } else { Err(x) } }
fn inc(x: Int) -> Int { x + 1 }
fn natural(x: Nat) -> Int { x }
fn big(x: Int) -> Bool { x > 1 }
fn even(x: Int) -> Result<Int, Int> { if x % 2 == 0 { Ok(x) } else { Err(0) } }
"""
F = "let a: f32 = 2.5; "
# Of each type: the method, an expression with it, its value, and another value.
METHODS: dict[str, list[tuple[str, str, str, str]]] = {
    "Option": [
        ("is_some", "half(self.n).is_some()", "(self.n % 2 == 0)", "true"),
        ("is_none", "half(self.n).is_none()", "(self.n == 3)", "false"),
        ("unwrap_or", "half(self.n).unwrap_or(7)", "(if self.n == 3 { 7 } else { self.n / 2 })", "self.n / 2"),
        ("map", "half(self.n).map(fn(x) { x * 10 })", "(if self.n == 3 { None } else { Some(5 * self.n) })",
         "Some(5 * self.n)"),
        ("and_then", "half(self.n).and_then(half)", "(if self.n == 4 { Some(1) } else { None })", "None"),
        ("filter", "half(self.n).filter(fn(x) { x > 1 })", "(if self.n == 4 { Some(2) } else { None })",
         "half(self.n)"),
    ],
    "Result": [
        ("is_ok", "low(self.n).is_ok()", "(self.n < 3)", "true"),
        ("is_err", "low(self.n).is_err()", "(self.n >= 3)", "false"),
        ("unwrap_or", "low(self.n).unwrap_or(0)", "(if self.n < 3 { self.n } else { 0 })", "self.n"),
        ("map", "low(self.n).map(fn(x) { x > 1 })", "(if self.n < 3 { Ok(true) } else { Err(self.n) })", "Ok(true)"),
        ("map_err", "low(self.n).map_err(fn(e) { e > 3 })", "(if self.n < 3 { Ok(2) } else { Err(self.n == 4) })",
         "(if self.n < 3 { Ok(2) } else { Err(true) })"),
        ("and_then", "low(self.n + 1).and_then(even)", "Err(self.n + 1)", "Err(0)"),
    ],
    "Set": [
        ("len", "{1, self.n}.len()", "2", "1"), ("is_empty", "{self.n}.is_empty()", "false", "true"),
        ("subsets", "{1, self.n}.subsets().len()", "4", "3"),
        ("flatten", "{{1}, {self.n}}.flatten()", "{1, self.n}", "{1}"),
        ("min", "{1, self.n}.min()", "1", "2"), ("max", "{1, self.n}.max()", "self.n", "1"),
        ("map", "{1, self.n}.map(fn(x) { x + 1 })", "{2, self.n + 1}", "{2}"),
        ("filter", "{1, self.n}.filter(fn(x) { x > 1 })", "{self.n}", "{1}"),
        ("flat_map", "{self.n}.flat_map(fn(x) { {x, x + 1} })", "{self.n, self.n + 1}", "{self.n}"),
        ("any", "{1, self.n}.any(fn(x) { x > 1 })", "true", "false"),
        ("all", "{1, self.n}.all(fn(x) { x > 1 })", "false", "true"),
        ("count", "{1, self.n}.count(fn(x) { x > 1 })", "1", "2"),
        ("domain", "{(1, self.n)}.domain()", "{1}", "{self.n}"), ("range", "{(1, self.n)}.range()", "{self.n}", "{1}"),
        ("transpose", "{(1, self.n)}.transpose()", "{(self.n, 1)}", "{(1, self.n)}"),
        ("join", "{(1, self.n)}.join({(self.n, 5)})", "{(1, 5)}", "{(1, self.n)}"),
        ("closure", "{(1, self.n), (self.n, 5)}.closure()", "{(1, self.n), (self.n, 5), (1, 5)}", "{(1, 5)}"),
        ("rclosure", "{(1, self.n)}.rclosure({1, self.n})", "{(1, 1), (1, self.n), (self.n, self.n)}",
         "{(1, self.n)}"),
        ("reachable", "{(1, self.n)}.reachable(1)", "{1, self.n}", "{self.n}"),
    ],
    "Map": [
        ("len", "{1 -> self.n}.len()", "1", "0"), ("is_empty", "{1 -> self.n}.is_empty()", "false", "true"),
        ("keys", "{1 -> self.n}.keys()", "{1}", "{self.n}"),
        ("contains_key", "{1 -> self.n}.contains_key(1)", "true", "false"),
        ("remove", "{1 -> self.n}.remove(1).len()", "0", "1"),
        ("update", "{1 -> self.n}.update(1, 5)[1]", "5", "self.n"),
        ("map_values", "{1 -> self.n}.map_values(fn(v) { v + 1 })", "{1 -> self.n + 1}", "{1 -> self.n}"),
        ("filter", "{1 -> self.n}.filter(fn(k, v) { v > k }).len()", "1", "0"),
        ("any", "{1 -> self.n}.any(fn(k, v) { v > k })", "true", "false"),
        ("all", "{1 -> self.n}.all(fn(k, v) { v < k })", "false", "true"),
    ],
    "Seq": [
        ("len", "[1, self.n].len()", "2", "1"), ("is_empty", "[self.n].is_empty()", "false", "true"),
        ("push", "[1].push(self.n)", "[1, self.n]", "[self.n, 1]"), ("head", "[1, self.n].head()", "1", "self.n"),
        ("tail", "[1, self.n].tail()", "[self.n]", "[1]"),
        ("update", "[1, self.n].update(0, 5)", "[5, self.n]", "[1, 5]"),
        ("slice", "[1, self.n, 5].slice(1, 2)", "[self.n]", "[self.n, 5]"),
        ("elements", "[1, self.n, 1].elements()", "{1, self.n}", "{1}"),
        ("map", "[1, self.n].map(fn(x) { x + 1 })", "[2, self.n + 1]", "[1, self.n]"),
        ("fold", "[1, self.n].fold(0, fn(a, x) { a * 10 + x })", "10 + self.n", "self.n"),
        ("filter", "[1, self.n].filter(fn(x) { x > 1 })", "[self.n]", "[1]"),
        ("flat_map", "[1, self.n].flat_map(fn(x) { [x, x] })", "[1, 1, self.n, self.n]", "[1, self.n]"),
        ("find", "[1, self.n].find(fn(x) { x > 1 })", "Some(self.n)", "Some(1)"),
        ("any", "[1, self.n].any(fn(x) { x > 1 })", "true", "false"),
        ("all", "[1, self.n].all(fn(x) { x > 1 })", "false", "true"),
        ("count", "[1, self.n].count(fn(x) { x > 1 })", "1", "2"),
    ],
    "String": [
        ("len", '"ab".len()', "2", "1"), ("is_empty", '"ab".is_empty()', "false", "true"),
        ("chars", '"ab".chars()', "['a', 'b']", "['a']"), ("byte_len", '"ab".byte_len()', "2", "1"),
        ("bytes", '"ab".bytes().len()', "2", "1"), ("contains", '"ab".contains("b")', "true", "false"),
        ("starts_with", '"ab".starts_with("b")', "false", "true"),
        ("ends_with", '"ab".ends_with("b")', "true", "false"), ("concat", '"a".concat("b")', '"ab"', '"ba"'),
        ("slice", '"abc".slice(0, 1)', '"a"', '"ab"'), ("::from_chars", "String::from_chars(['a'])", '"a"', '"b"'),
    ],
    "Char": [
        ("code", "'a'.code()", "97", "98"), ("len_utf8", "'a'.len_utf8()", "1", "2"),
        ("is_ascii", "'a'.is_ascii()", "true", "false"), ("to_string", "'a'.to_string()", '"a"', '"b"'),
        ("::from_code", "Char::from_code(97)", "Some('a')", "Some('b')"),
    ],
    "Int": [
        ("to_rational", "self.n.to_rational()", "Rational::from_int(self.n)", "Rational::from_int(1)"),
        ("to_nat", "self.n.to_nat()", "self.n", "1"), ("to_u8", "self.n.to_u8()", "self.n.to_u8() + 0u8", "1u8"),
    ],
    "u8": [
        (f"{mode}_{name}", f"7u8.{mode}_{name}({by})", right, wrong) for mode, name, by, right, wrong in [
            ("wrapping", "add", "250u8", "1u8", "255u8"), ("wrapping", "sub", "8u8", "255u8", "0u8"),
            ("wrapping", "mul", "37u8", "3u8", "255u8"), ("wrapping", "shl", "9u8", "14u8", "0u8"),
            ("wrapping", "shr", "9u8", "3u8", "0u8"), ("saturating", "add", "250u8", "255u8", "1u8"),
            ("saturating", "sub", "8u8", "0u8", "255u8"), ("saturating", "mul", "37u8", "255u8", "3u8")]
    ] + [("to_int", "7u8.to_int()", "7", "8"), ("to_u16", "7u8.to_u16()", "7u16", "8u16")],
    "Rational": [
        (name, f"Rational::new(0 - 5, 2).{name}()", right, wrong) for name, right, wrong in [
            ("num", "0 - 5", "5"), ("den", "2", "1"), ("abs", "Rational::new(5, 2)", "Rational::new(1, 2)"),
            ("floor", "0 - 3", "0 - 2"), ("ceil", "0 - 2", "0 - 3"), ("trunc", "0 - 2", "0 - 3"),
            ("round", "0 - 3", "0 - 1"), ("is_int", "false", "true")]
    ] + [("::new", "Rational::new(2, 4)", "Rational::new(1, 2)", "Rational::new(2, 1)"),
         ("::from_int", "Rational::from_int(2)", "Rational::new(2, 1)", "Rational::new(1, 2)")],
    "f32": [
        (name, f"{{ {F}a.{name}({by}) }}", right, wrong) for name, by, right, wrong in [
            ("abs", "", "2.5f32", "1.0f32"), ("min", "1.0f32", "1.0f32", "2.5f32"), ("max", "1.0f32", "2.5f32", "1.0f32"),
            ("floor", "", "2.0f32", "3.0f32"), ("ceil", "", "3.0f32", "2.0f32"), ("trunc", "", "2.0f32", "3.0f32"),
            ("is_nan", "", "false", "true"), ("is_infinite", "", "false", "true"), ("is_finite", "", "true", "false"),
            ("total_eq", "a", "true", "false"), ("to_f8", "", "2.5f8", "1.0f8"), ("to_f16", "", "2.5f16", "1.0f16"),
            ("to_f32", "", "2.5f32", "1.0f32"), ("to_f64", "", "2.5f64", "1.0f64")]
    ] + [
        ("round", f"{{ {F}(a + 0.25f32).round() }}", "3.0f32", "2.0f32"),
        ("sqrt", f"{{ {F}(a + 1.5f32).sqrt() }}", "2.0f32", "4.0f32"),
        ("to_int", f"{{ {F}(a - 0.5f32).to_int() }}", "2", "3"),
        ("to_bits", "{ let a: f32 = 1.0; a.to_bits() }", "1065353216u32", "0u32"),
        ("::nan", "f32::nan().is_nan()", "true", "false"), ("::inf", "(f32::inf() > 1.0f32)", "true", "false"),
        ("::neg_inf", "(f32::neg_inf() > 1.0f32)", "false", "true"),
        ("::from_bits", "f32::from_bits(1065353216u32)", "1.0f32", "2.5f32"),
        ("::from_int", "f32::from_int(2)", "2.0f32", "1.0f32")],
}

SAFE, FALSE, FAULT = "safe 3 -", 'violation ["false",0] -', 'violation ["fault",0] -'
BAD = "(1 / (self.n - self.n))"
OK, ERR = "let r: Result<Int, Int> = Ok(", "let r: Result<Int, Int> = Err("
TWICE = "fn twice(f: fn(Int) -> Int, x: Int) -> Int { f(f(x)) }\n"
MAP = "fn map_seq<A, B>(xs: Seq<A>, f: fn(A) -> B) -> Seq<B> { xs.map(f) }\n"
# Name, functions, invariant, result and the engine's if it is not the same.
SHADOW_NONE = """
fn pass(opt: Option<Int>) -> Option<Int> {
    let None: Option<Int> = Some(42);
    let x = opt?;
    Some(x)
}
"""
SEQ_CALLBACKS = """struct Test { a: Int }
impl Test {
    fn positive(x: Int) -> Bool { 12 / x > 0 }
}
fn positive(x: Int) -> Bool { false }
"""
CASES: list[tuple[str, str, str, str, str | None]] = [
    ("sequence map keeps duplicates and order", SEQ_CALLBACKS,
     "[self.n, self.n, -1].map(Test::positive) == [true, true, false]", SAFE, None),
    ("sequence map changes element type", SEQ_CALLBACKS,
     "[self.n, -1].map(Test::positive) == [true, true]", FALSE, None),
    ("sequence map visits every position", SEQ_CALLBACKS,
     "[self.n, 0].map(Test::positive).len() == 2", FAULT, None),
    ("sequence all stops at false", SEQ_CALLBACKS, "![self.n, -1, 0].all(Test::positive)", SAFE, None),
    ("sequence any stops at true", SEQ_CALLBACKS, "[-1, self.n, 0].any(Test::positive)", SAFE, None),
    ("sequence any reaches a fault", SEQ_CALLBACKS, "[-1, 0, self.n].any(Test::positive)", FAULT, None),
    ("sequence empty callbacks", SEQ_CALLBACKS,
     "let xs: Seq<Int> = []; xs.all(Test::positive) && !xs.any(Test::positive) && xs.map(Test::positive).is_empty()",
     SAFE, None),
    ("empty payloads keep distinct tags", "type Mark = | Other | Off {} | On()\n",
     "match (if self.n == 3 { Off } else { Mark::On }) { Off => self.n == 3, On => self.n != 3, _ => false }",
     SAFE, None),
    ("empty payloads cannot swap arms", "type Mark = | Other | Off {} | On()\n",
     "match On { Mark::Off => true, _ => false }", FALSE, None),
    ("bare value needs its payload", "type Mark = | Off | On(Int)\n",
     "On == Off", "unread gap: constructor arguments at AT", None),
    ("bare pattern needs its payload", "type Mark = | Off | On { n: Int }\n",
     "match Off { On => false, _ => true }", "unread gap: constructor pattern at AT", None),
    ("try ignores local None on absence", SHADOW_NONE, "pass(None) == None", SAFE, None),
    ("try cannot return a local Some for absence", SHADOW_NONE, "pass(None) == Some(42)", FALSE, None),
    ("try ignores constructor names bound by parameters", """
fn pass(None: Option<Int>, Some: Int, opt: Option<Int>) -> Option<Int> {
    let x = opt?;
    opt
}
""", "pass(Some(42), 0, None) == None", SAFE, None),
    ("try keeps an error despite local constructor names", """
fn pass(r: Result<Int, Int>) -> Result<Int, Int> {
    let Err = 0;
    let Ok = 1;
    let x = r?;
    r
}
""", "let r: Result<Int, Int> = Err(7); pass(r) == r", SAFE, None),
    ("Option question mark beside an own Ok", """
type Reply = | Ok | Missing
fn first(s: Seq<Int>) -> Option<Int> {
    let x = Some(s[0])?;
    Some(x)
}
""", "first([self.n]) == Some(self.n)", SAFE, None),
    ("scalar Int receiver", "impl Int { fn dbl(self) -> Int { self * 2 } }\n",
     "self.n.dbl() == self.n * 2", SAFE, None),
    ("scalar Bool receiver inverts", "impl Bool { fn flip(self) -> Self { !self } }\n",
     "(self.n == 3).flip() == (self.n != 3)", SAFE, None),
    ("scalar arguments and a failing invariant", "impl Int { fn plus(self, x: Self) -> Self { self + x } }\n",
     "self.n.plus(1) < 5", FALSE, None),
    ("scalar dispatch distinguishes equal names", """
impl Int { fn measure(self) -> Int { self } }
impl Bool { fn measure(self) -> Int { if self { 7 } else { 0 } } }
""", "true.measure() == 7 && self.n.measure() == self.n", SAFE, None),
    ("scalar method can fault", "impl Int { fn inv(self) -> Int { 1 / self } }\n",
     "(self.n - 2).inv() == 1", FAULT, None),
    ("scalar Nat has no intrinsic to_nat", "impl Nat { fn to_nat(self) -> Nat { 0 } }\n",
     "let n: Nat = 2; n.to_nat() == n", FALSE, None),
    ("scalar Int conversion is intrinsic", "impl Int { fn to_nat(self) -> Nat { 0 } }\n",
     "self.n.to_nat() == self.n", SAFE, None),
    ("scalar bit conversion is intrinsic", "impl Int { fn to_u8(self) -> u8 { 0u8 } }\n",
     "self.n.to_u8().to_int() == self.n", SAFE, None),
    ("scalar alias receiver", "type Count = Int;\nimpl Count { fn dbl(self) -> Int { self * 2 } }\n",
     "self.n.dbl() == self.n * 2", SAFE, None),
    ("scalar Nat receiver", "impl Nat { fn small(self) -> Bool { self < 4 } }\n",
     "self.n.to_nat().small()", FALSE, None),
    ("postfix try skips a method argument on None", """
fn read(n: Int) -> Option<Seq<Int>> { if n == 2 { None } else { Some([n]) } }
fn calc(n: Int) -> Option<Int> { Some(read(n)?.push(8 / (n - 2))[1]) }
""", "calc(self.n) == (if self.n == 2 { None } else { Some(8 / (self.n - 2)) })", SAFE, None),
    ("postfix try evaluates the index on success", """
fn read(n: Int) -> Option<Seq<Int>> { Some([n]) }
fn calc(n: Int) -> Option<Int> { Some(read(n)?[0 / (n - 2)]) }
""", "calc(self.n).is_some()", FAULT, None),
    ("postfix try preserves Err before indexing", """
fn read(n: Int) -> Result<Seq<Int>, Int> { if n == 2 { Err(42) } else { Ok([n]) } }
fn calc(n: Int) -> Result<Int, Int> { Ok(read(n)?[0 / (n - 2)]) }
""", "calc(self.n) == (if self.n == 2 { Err(42) } else { Ok(self.n) })", SAFE, None),
    ("postfix try selects the tuple component in a binding", """
fn read(n: Int) -> Option<(Int, Int)> { Some((n, n + 1)) }
fn calc(n: Int) -> Option<Int> { let x = read(n)?.1; Some(x) }
""", "calc(self.n) == Some(self.n)", FALSE, None),
    ("postfix try projects a field", """
fn read(n: Int) -> Option<S> { if n == 3 { None } else { Some(S { n: n + 1 }) } }
fn calc(n: Int) -> Option<Int> { Some(read(n)?.n) }
""", "calc(self.n) == (if self.n == 3 { None } else { Some(self.n + 1) })", SAFE, None),
    ("guarded operand skips both a fault and a missing value", HELP + """
fn calc(n: Int) -> Option<Bool> { Some(n != 3 && 8 / (n - 3) < half(n)?) }
""", "calc(self.n) == Some(self.n == 2)", SAFE, None),
    ("guarded operand propagates None from an evaluated comparison", HELP + """
fn calc(n: Int) -> Option<Bool> { Some(n == 2 || half(n)? > 0) }
""", "calc(self.n).is_some()", FALSE, None),
    ("guarded operand preserves the first fallible argument", HELP + """
fn calc(n: Int) -> Result<Bool, Int> { Ok(n > 2 ==> low(n - 1)? < low(n)?) }
""", "calc(self.n) == (if self.n == 2 { Ok(true) } else { Err(3) })", SAFE, None),
    ("guarded operand evaluates a fault before a reached None", HELP + """
fn calc(n: Int) -> Option<Bool> { Some(n == 3 && 8 / (n - 3) < half(n)?) }
""", "calc(self.n).is_some()", FAULT, None),
    ("conditional try skips None on true or", """
fn read() -> Option<Bool> { None }
fn calc() -> Option<Bool> { Some(true || read()?) }
""", "calc() == Some(true)", SAFE, None),
    ("conditional try propagates None on false or", """
fn read() -> Option<Bool> { None }
fn calc(n: Int) -> Option<Bool> { Some(n == 2 || read()?) }
""", "calc(self.n).is_some()", FALSE, None),
    ("conditional try skips a fault on false and", """
fn read(n: Int) -> Option<Bool> { Some(8 / (n - 2) > 5) }
fn calc(n: Int) -> Option<Bool> { let x = n > 2 && read(n)?; Some(!x) }
""", "calc(self.n) == Some(self.n != 3)", SAFE, None),
    ("conditional try evaluates a fault on true and", """
fn read(n: Int) -> Option<Bool> { Some(8 / (n - 2) > 5) }
fn calc(n: Int) -> Option<Bool> { Some(n == 2 && read(n)?) }
""", "calc(self.n).is_some()", FAULT, None),
    ("conditional try preserves the implication error", """
fn read(n: Int) -> Result<Bool, Int> { Err(n + 10) }
fn calc(n: Int) -> Result<Bool, Int> { Ok(n > 2 ==> read(n)?) }
""", "calc(self.n) == (if self.n == 2 { Ok(true) } else { Err(self.n + 10) })", SAFE, None),
    ("conditional try evaluates the guard before None", """
fn read() -> Option<Bool> { None }
fn calc(n: Int) -> Option<Bool> { Some(8 / (n - 2) > 0 || read()?) }
""", "calc(self.n).is_some()", FAULT, None),
    ("conditional try keeps nested guards", """
fn read() -> Option<Bool> { None }
fn calc(n: Int) -> Option<Bool> { Some(n > 2 && (n == 3 || read()?)) }
""", "calc(self.n) == (if self.n == 4 { None } else { Some(self.n == 3) })", SAFE, None),
    ("right try preserves the error and both earlier operands", HELP + """
fn calc(n: Int) -> Result<Int, Int> { Ok((n + 1) - ((n * 2) - low(n)?)) }
""", "calc(self.n) == (if self.n == 2 { Ok(1) } else { Err(self.n) })", SAFE, None),
    ("right try evaluates a faulty left operand before None", """
fn read() -> Option<Int> { None }
fn calc(n: Int) -> Option<Int> { Some(8 / (n - 2) + read()?) }
""", "calc(self.n).is_none()", FAULT, None),
    ("right try takes the width of the payload in a binding", """
fn read(n: Int) -> Option<u8> { if n == 3 { None } else { Some(n.to_u8()) } }
fn calc(n: Int) -> Option<u8> { let value = 1 + read(n)?; Some(value) }
""", "calc(self.n) == Some((self.n + 1).to_u8())", FALSE, None),
    ("paired try preserves the first error and both success values", HELP + """
fn calc(n: Int) -> Result<Int, Int> { Ok(low(n)? + low(n - 1)?) }
""", "calc(self.n) == (if self.n == 2 { Ok(3) } else { Err(self.n) })", SAFE, None),
    ("paired try propagates only the second absence", HELP + """
fn calc(n: Int) -> Option<Int> { let x = half(n * 2)? - half(n)?; Some(x) }
""", "calc(self.n).is_some()", FALSE, None),
    ("paired try skips the second fault after a missing value", HELP + """
fn calc(n: Int) -> Option<Int> { Some(half(n)? + half(8 / (n - 3))?) }
""", "calc(self.n).is_some() == (self.n != 3)", SAFE, None),
    ("paired try evaluates a fault between payloads", HELP + """
fn calc(n: Int) -> Option<Int> { Some(half(n)? / (n - 2) + half(n + 1)?) }
""", "calc(self.n).is_none()", FAULT, None),
    ("nested try propagates an error payload", """
fn read(n: Int) -> Result<Int, Int> { if n == 2 { Err(n) } else { Ok(n) } }
fn calc(n: Int) -> Result<Int, Int> { Ok(read(n)? + 8 / (n - 2)) }
""", "calc(self.n).is_err() == (self.n == 2)", SAFE, None),
    ("nested try skips the other operand", """
fn read(n: Int) -> Option<Int> { if n == 2 { None } else { Some(n) } }
fn calc(n: Int) -> Option<Int> { Some(read(n)? + 8 / (n - 2)) }
""", "calc(self.n).is_some()", FALSE, None),
    ("nested try still evaluates the other operand on success", """
fn read(n: Int) -> Option<Int> { Some(n) }
fn calc(n: Int) -> Option<Int> { Some(read(n)? + 8 / (n - 2)) }
""", "calc(self.n).is_some()", FAULT, None),
    ("index try propagates None from the subscript", HELP + """
fn calc(n: Int) -> Option<Int> { Some([0, 1, 2][half(n)?]) }
""", "calc(self.n).is_some()", FALSE, None),
    ("index try evaluates the sequence before None", HELP + """
fn calc(n: Int) -> Option<Int> { Some([8 / (n - 3), 1, 2][half(n)?]) }
""", "calc(self.n).is_some()", FAULT, None),
    ("range try returns the error from the upper bound", HELP + """
fn calc(n: Int) -> Result<Set<Int>, Int> { Ok((n - 1)..=low(n)?) }
""", "calc(self.n) == (if self.n == 2 { Ok({1, 2}) } else { Err(self.n) })", SAFE, None),
    ("outer try preserves the failure of either call", HELP + """
fn classify(n: Int) -> Result<Int, Int> { if n == 1 { Err(10) } else { Ok(n) } }
fn calc(n: Int) -> Result<Int, Int> { Ok(classify(low(n)? - 1)?) }
""", "calc(self.n) == (if self.n == 2 { Err(10) } else { Err(self.n) })", SAFE, None),
    ("outer try propagates the second None", HELP + """
fn read(n: Int) -> Option<Option<Int>> { Some(half(n)) }
fn calc(n: Int) -> Option<Int> { Some(read(n)??) }
""", "calc(self.n).is_some()", FALSE, None),
    ("outer try skips the call after a missing argument", HELP + """
fn divide(n: Int) -> Option<Int> { Some(8 / n) }
fn calc(n: Int) -> Option<Int> { Some(divide(half(n)? * (n - 3))?) }
""", "calc(self.n) == (if self.n == 3 { None } else { Some(8 / ((self.n / 2) * (self.n - 3))) })",
     SAFE, None),
    ("constructor try keeps the result type of an earlier argument", HELP + """
fn take(a: Result<Int, Int>, b: Int) -> Int { a.unwrap_or(0) + b }
fn calc(n: Int) -> Option<Int> { Some(take(Ok(n + 1), half(n)?)) }
""", "calc(self.n) == (if self.n == 3 { None } else { Some(self.n + 1 + self.n / 2) })", SAFE, None),
    ("constructor try retains a payload fault before None", HELP + """
fn take(a: Result<Int, Int>, b: Int) -> Int { a.unwrap_or(0) + b }
fn calc(n: Int) -> Option<Int> { Some(take(Err(8 / (n - 3)), half(n)?)) }
""", "calc(self.n).is_some()", FAULT, None),
    ("constructor try keeps nested contextual payloads", HELP + """
fn take(a: Result<Result<Int, Int>, Int>, b: Int) -> Int { a.unwrap_or(Ok(0)).unwrap_or(1) + b }
fn calc(n: Int) -> Option<Int> { Some(take(Ok(Ok(n)), half(n)?)) }
""", "calc(self.n).is_some()", FALSE, None),
    ("argument try preserves earlier values", HELP + """
fn combine(a: Int, b: Int, c: Int) -> Int { 10 * a + 2 * b + c }
fn calc(n: Int) -> Result<Int, Int> { Ok(combine(n + 1, n - 1, low(n)?)) }
""", "calc(self.n) == (if self.n == 2 { Ok(34) } else { Err(self.n) })", SAFE, None),
    ("argument try evaluates a faulty argument before None", HELP + """
fn first(a: Int, b: Int) -> Int { a }
fn calc(n: Int) -> Option<Int> { Some(first(8 / (n - 3), half(n)?)) }
""", "calc(self.n).is_some()", FAULT, None),
    ("argument try propagates from a method argument", HELP + """
fn calc(n: Int) -> Option<Seq<Int>> { Some([n].push(half(n)?)) }
""", "calc(self.n).is_some()", FALSE, None),
    ("argument try evaluates the receiver before None", HELP + """
fn calc(n: Int) -> Option<Seq<Int>> { Some([8 / (n - 3)].push(half(n)?)) }
""", "calc(self.n).is_some()", FAULT, None),
    ("later try keeps distinct tuple components", HELP + """
fn calc(n: Int) -> Result<(Int, Int, Int), Int> { Ok((n + 1, n - 1, low(n)?)) }
""", "calc(self.n) == (if self.n == 2 { Ok((3, 1, 2)) } else { Err(self.n) })", SAFE, None),
    ("later try propagates from a set element", HELP + """
fn calc(n: Int) -> Option<Set<Int>> { Some({n, half(n)?}) }
""", "calc(self.n).is_some()", FALSE, None),
    ("later try evaluates a sequence element before None", HELP + """
fn calc(n: Int) -> Option<Seq<Int>> { Some([8 / (n - 3), half(n)?]) }
""", "calc(self.n).is_some()", FAULT, None),
    ("later try skips a subsequent map entry on None", HELP + """
fn calc(n: Int) -> Option<Map<Int, Int>> { Some({n -> half(n)?, 0 -> 8 / (n - 3)}) }
""", "calc(self.n) == (if self.n == 3 { None } else { Some({self.n -> self.n / 2, 0 -> 8 / (self.n - 3)}) })",
     SAFE, None),
    ("later try checks the previous map value before a missing key", HELP + """
fn calc(n: Int) -> Option<Map<Int, Int>> { Some({0 -> 8 / (n - 3), half(n)? -> n}) }
""", "calc(self.n).is_some()", FAULT, None),
    ("literal try skips a map value on None", HELP + """
fn calc(n: Int) -> Option<Map<Int, Int>> { Some({half(n)? -> 8 / (n - 3)}) }
""", "calc(self.n) == (if self.n == 3 { None } else { Some({self.n / 2 -> 8 / (self.n - 3)}) })",
     SAFE, None),
    ("literal try preserves Err before a tuple component", HELP + """
fn calc(n: Int) -> Result<(Int, Int), Int> { Ok((low(n)?, 8 / (n - 3))) }
""", "calc(self.n) == (if self.n == 2 { Ok((2, -8)) } else { Err(self.n) })", SAFE, None),
    ("literal try evaluates a later sequence element on success", HELP + """
fn calc(n: Int) -> Option<Seq<Int>> { Some([half(n)?, 8 / (n - 2)]) }
""", "calc(self.n).is_some()", FAULT, None),
    ("literal try propagates from a set in a binding", HELP + """
fn calc(n: Int) -> Option<Set<Int>> { let xs = {half(n)?, n}; Some(xs) }
""", "calc(self.n).is_some()", FALSE, None),
    ("literal try preserves the inclusive range endpoint", HELP + """
fn calc(n: Int) -> Option<Set<Int>> { Some(half(n)?..=n) }
""", "calc(self.n) == (if self.n == 3 { None } else { Some((self.n / 2)..=self.n) })", SAFE, None),
    ("record try returns Err before a later field", HELP + """
struct Quote { fee: Int, amount: Int }
fn quote(n: Int) -> Result<Quote, Int> {
    Ok(Quote { amount: low(n)?, fee: 8 / (n - 3) })
}
""", "quote(self.n) == (if self.n == 2 { Ok(Quote { fee: -8, amount: 2 }) } else { Err(self.n) })",
     SAFE, None),
    ("record try evaluates later fields on success", HELP + """
struct Quote { amount: Int, fee: Int }
fn quote(n: Int) -> Option<Quote> { Some(Quote { amount: half(n)?, fee: 8 / (n - 2) }) }
""", "quote(self.n).is_some()", FAULT, None),
    ("record try propagates a missing spread base", """
struct Quote { amount: Int, fee: Int }
fn base(n: Int) -> Option<Quote> {
    if n == 3 { None } else { Some(Quote { amount: n, fee: 0 }) }
}
fn quote(n: Int) -> Option<Quote> {
    let q = Quote { ..base(n)?, fee: 8 / (n - 3) };
    Some(q)
}
""", "quote(self.n) == (if self.n == 3 { None } else { Some(Quote { amount: self.n, fee: 8 / (self.n - 3) }) })",
     SAFE, None),
    ("record try retains the spread payload", """
struct Quote { amount: Int, fee: Int }
fn base(n: Int) -> Result<Quote, Int> { Ok(Quote { amount: n, fee: 1 }) }
fn quote(n: Int) -> Result<Quote, Int> { Ok(Quote { ..base(n)?, fee: 0 }) }
""", "quote(self.n) == Ok(Quote { amount: 2, fee: 0 })", FALSE, None),
    ("record try skips shorthand names", HELP + """
struct Reading { n: Int, value: Int }
fn read(n: Int) -> Option<Reading> { Some(Reading { n, value: half(n)? }) }
""", "read(self.n).is_none() == (self.n == 3)", SAFE, None),
    ("record try never jumps ahead of the base", """
struct Quote { amount: Int, fee: Int }
fn base(n: Int) -> Quote { Quote { amount: n, fee: 8 / (n - 2) } }
fn missing() -> Option<Int> { None }
fn quote(n: Int) -> Option<Quote> { Some(Quote { ..base(n), amount: missing()? }) }
""", "quote(self.n).is_none()", FAULT, None),
    ("option propagates inside a generic call", """
fn read(n: Int) -> Option<Int> { if n == 2 { None } else { Some(n) } }
fn id<T>(x: T) -> T { x }
fn calc(n: Int) -> Option<Int> { let x = read(n)?; Some(id(x)) }
""", "calc(self.n).is_none() == (self.n == 2)", SAFE, None),
    ("free actions preserve arguments", "action bump(s: S, n: Int) -> S { S { n: s.n + n } }\n", """
        steps_to(bump(self, 2), S { n: self.n + 2 })""", SAFE, None),
    ("free action respects a guard", "action allowed(s: S) -> S { require s.n < 4; s }\n", """
        enabled(allowed(self))""", FALSE, None),
    ("free action keeps all choices", "action fresh() -> S { any i in {2, 3} { S { n: i } } }\n", """
        steps_to(fresh(), S { n: 2 }) && steps_to(fresh(), S { n: 3 })""", SAFE, None),
    ("option propagates missing payload", """
fn first(n: Int) -> Option<Int> { if n == 2 { None } else { Some(n) } }
fn twice(n: Int) -> Option<Int> { let x = first(n)?; Some(8 / (x - 2)) }
""", "twice(self.n).is_none() == (self.n == 2)", SAFE, None),
    ("option propagates a second missing payload", """
fn keep(n: Int) -> Option<Int> { if n == 3 { None } else { Some(n) } }
fn twice(n: Int) -> Option<Int> { let x = keep(n)?; let y = keep(x + 1)?; Some(y) }
""", "twice(self.n).is_some()", FALSE, None),
    ("option still faults before returning", """
fn quotient(n: Int) -> Option<Int> { Some(8 / n) }
fn next_value(n: Int) -> Option<Int> { let x = quotient(n - 2)?; Some(x + 1) }
""", "next_value(self.n).is_some()", FAULT, None),
    ("qualified Some matches shorthand", "", "Option::Some(self.n) == Some(self.n)", SAFE, None),
    ("bits and or xor keep the high bit", "", """
        (192u8 & 129u8) == 128u8 && (128u8 | 1) == 129u8 && (7 ^ 255u8) == 248u8""", SAFE, None),
    ("bits signed operands use two's complement", "", """
        let a: i8 = -1;
        (a & 5) == 5 && (a ^ 127) == -128 && (a | 0) == -1""", SAFE, None),
    ("bits shift drops high bits", "", "(128u8 << 1) == 0u8 && (127i8 << 1) == -2", SAFE, None),
    ("bits signed shift extends the sign", "", """
        let a: i8 = -3;
        (a >> 1) == -1""", FALSE, None),
    ("bits shift by width fails", "", "(1u8 << 8u8) == 1u8", FAULT, None),
    ("bits negative shift fails", "", "(1i8 >> -1) == 0i8", FAULT, None),
    ("bits wrapping count is unsigned modulo width", "", """
        let x: i8 = -1;
        1i8.wrapping_shl(x) == -128 && x.wrapping_shr(9) == -1 && 128u8.wrapping_shr(15) == 1""", SAFE, None),
    ("bits cast preserves signed value", "", """
        let x: i8 = -127;
        x.to_i16() == -127 && 255u8.to_i16() == 255""", SAFE, None),
    ("bits narrowing cast fails", "", "256u16.to_u8() == 0u8", FAULT, None),
    ("bits negative unsigned cast fails", "", "let x: i8 = -1; x.to_u8() == 255", FAULT, None),
    ("bits probe determines literal set type", "", """
        let x: i8 = -1;
        x in {-128, -1, 127} && self.n.to_u8() in {2, 3, 4}""", SAFE, None),
    ("bits membership can fail", "", "self.n.to_u8() in {2, 4}", FALSE, None),
    ("bits full unsigned width", "", """
        let top = 1u64 << 63u64;
        top > 0u64 && (top >> 63) == 1u64 && (top ^ top) == 0u64""", SAFE, None),
    ("map annotations convert only visited entries", "", """
        {1 -> self.n, 2 -> -1}.any(fn(k, v: Nat) { k == 1 && v == self.n })""", SAFE, None),
    ("map annotations check the value before the body", "", """
        {1 -> self.n, 2 -> -1}.all(fn(k, v: Nat) { k == 2 || v == self.n })""", FAULT, None),
    ("map annotations check the key before filtering", "", """
        {2 - self.n -> 1}.filter(fn(k: Nat, v) { k == v }).is_empty()""", FAULT, None),
    ("map annotations keep the key and captured value distinct", "", """
        {1 -> 2, 2 -> self.n}.filter(fn(k: Nat, v: Nat) { k < v && v == self.n }) == {1 -> 2}""", FALSE, None),
    ("map domain uses the declared key width", "", """
        let m: Map<u8, Int> = {k -> k.to_int() + self.n for k in {1, 2}};
        m[2u8] == self.n + 2""", SAFE, None),
    ("map domain preserves signed keys", "", """
        let m: Map<i8, Int> = {k -> k.to_int() + self.n for k in {-1, 1}};
        m[-1i8] == self.n + 1""", FALSE, None),
    ("map domain types the empty set without computing values", "", """
        let m: Map<u8, Int> = {k -> k.to_int() / 0 for k in {}};
        m.is_empty()""", SAFE, None),
    ("map domain gives the predicate its element type", "", """
        let m: Map<u8, Bool> = {k -> {k}.all(fn(x) { x == 2u8 }) for k in {1, 2}};
        !m[1u8] && m[2u8]""", SAFE, None),
    ("map domain still faults on a missing key", "", """
        let m: Map<u8, Int> = {k -> self.n for k in {1}};
        m[2u8] == self.n""", FAULT, None),
    ("local set filter captures before shadowing", "", """
        let bound = self.n;
        let keep = fn(x: Int) { x <= bound };
        let bound = 0;
        {1, self.n, 5}.filter(keep) == {1, self.n}""", SAFE, None),
    ("local set count changes with the state", "", """
        let below = fn(x: Int) { x < self.n };
        {1, 2, 3}.count(below) < 3""", FALSE, None),
    ("local set flat map merges overlapping images", "", """
        let expand = fn(x: Int) { {x, x + 1} };
        {self.n, self.n + 1}.flat_map(expand) == {self.n, self.n + 1, self.n + 2}""", SAFE, None),
    ("local map filter receives key before value", "", """
        let keep = fn(k: Int, v: Int) { k + self.n > v };
        {1 -> 5, 3 -> 0}.filter(keep) == {3 -> 0}""", SAFE, None),
    ("local map values visits a faulting entry", "", """
        let divide = fn(v: Int) { self.n / v };
        {1 -> 2, 2 -> 0}.map_values(divide).len() == 2""", FAULT, None),
    ("map callbacks see entries in key order", "", """
        let m = {2 -> 0, 1 -> self.n};
        m.any(fn(k, v) { k == 1 || 1 / v > 0 }) && !m.all(fn(k, v) { k > 1 && 1 / v > 0 })""", SAFE, None),
    ("map callbacks see the final value", "", """
        {1 -> 0}.update(1, self.n).map_values(fn(x) { self.n / x }) == {1 -> 1}""", SAFE, None),
    ("map callbacks stop on an earlier fault", "", """
        {2 -> 1, 1 -> 0}.any(fn(k, v) { 1 / v > 0 })""", FAULT, None),
    ("map callbacks keep key and value distinct", "", """
        {1 -> 3, 2 -> 0}.filter(fn(k, v) { k > v }) == {1 -> 3}""", FALSE, None),
    ("map callbacks read captures after the entry", "", """
        let offset = self.n;
        {1 -> 3, 2 -> 0}.filter(fn(k, v) { k + offset > v }).map_values(fn(a) { a + offset })[2] == self.n""", SAFE, None),
    ("map callbacks visit every filtered entry", "", """
        {1 -> 1, 2 -> 0}.filter(fn(k, v) { k / v > 0 }).is_empty()""", FAULT, None),
    ("map callbacks skip empty inputs", "", """
        let m: Map<Int, Int> = {};
        m.all(fn(k, v) { k / v > 1 }) && !m.any(fn(k, v) { k / v > 1 }) &&
        m.map_values(fn(x) { 1 / x }).is_empty()""", SAFE, None),
    ("map callbacks accept named predicates", "fn larger(k: Int, v: Int) -> Bool { k > v }\n", """
        {1 -> 3, 2 -> 0}.filter(larger) == {2 -> 0}""", SAFE, None),
    ("collection set map removes duplicate images", "", """
        {1, 2, 3}.map(fn(x) { x % self.n }).len() == (if self.n == 2 { 2 } else { 3 })""", SAFE, None),
    ("collection set flat map unions overlaps", "", """
        {1, 2}.flat_map(fn(x) { {x, x + 1} }) == {1, 2, 3}""", SAFE, None),
    ("collection filters keep order and duplicates", "", """
        [3, 1, 2, 3].filter(fn(x) { x > 1 }) == [3, 2, 3] &&
        {3, 1, 2}.filter(fn(x) { x > 1 }) == {2, 3}""", SAFE, None),
    ("collection counts use the source multiplicity", "", """
        [1, 1, 2].count(fn(x) { x < 2 }) == {1, 1, 2}.count(fn(x) { x < 2 })""", FALSE, None),
    ("collection flat map preserves outer and inner order", "", """
        [2, 1, 2].flat_map(fn(x) { [x, x + self.n] }) == [2, 2 + self.n, 1, 1 + self.n, 2, 2 + self.n]""", SAFE, None),
    ("collection filter runs on later elements", "", """
        {1, 2}.filter(fn(x) { self.n / (2 - x) > 0 }).len() > 0""", FAULT, None),
    ("collection find stops at the first match", "", """
        [3, 0, 1].find(fn(x) { 6 / x > 1 }) == Some(3)""", SAFE, None),
    ("collection find fails before a match", "", """
        [0, 3].find(fn(x) { 6 / x > 1 }) == Some(3)""", FAULT, None),
    ("collection find without a match", "", """
        let xs: Seq<Int> = [];
        xs.find(fn(x) { 1 / x > 0 }).is_none() && [1, 2].find(fn(x) { x > self.n }).is_none()""", SAFE, None),
    ("relation frontier includes each seed and its cycle", "", """
        let r = {(1, 2), (2, 1), (3, 4)};
        r.reachable({1, 3, 5}) == {1, 2, 3, 4, 5} && r.reachable({}).is_empty()""", SAFE, None),
    ("relation frontier distinguishes a set node from a set of nodes", "", """
        let r = {({1}, {2}), ({2}, {3}), ({4}, {5})};
        r.reachable({1}) == {{1}, {2}, {3}} &&
        r.reachable({{1}, {4}}) == {{1}, {2}, {3}, {4}, {5}}""", SAFE, None),
    ("relation frontier preserves a disconnected start", "", """
        let r = {(1, 2), (2, 3)};
        r.reachable({1, self.n}) == {1, 2, 3}""", FALSE, None),
    ("relation frontier evaluates the seed even without edges", "", """
        let r: Set<(Int, Int)> = {};
        r.reachable({1 / (self.n - 2)}).is_empty()""", FAULT, None),
    ("relation projections remove duplicates", "", """
        let r = {(self.n, false), (self.n, true)};
        r.domain() == {self.n} && r.range() == {true, false} &&
        r.transpose() == {(false, self.n), (true, self.n)}""", SAFE, None),
    ("relation join uses the middle component", "", """
        {(0, 2), (1, 3)}.join({(self.n, 4)}) == {(0, 4)}""", FALSE, None),
    ("relation join skips the unused right side", "", """
        let r: Set<(Int, Int)> = {};
        r.join({(self.n, 1 / (self.n - 2))}).is_empty()""", SAFE, None),
    ("relation join evaluates a needed right side", "", """
        {(0, 2)}.join({(self.n, 1 / (self.n - 2))}).is_empty()""", FAULT, None),
    ("relation join distinguishes signed zero", "", """
        {(0, 0.0f32)}.join({(-0.0f32, 1)}).is_empty()""", SAFE, None),
    ("relation reflexivity only adds listed nodes", "", """
        {(1, 2), (2, 3)}.rclosure({4}) == {(1, 2), (2, 3), (1, 3), (4, 4)}""", SAFE, None),
    ("rational canonical components", "", """let r = Rational::new(6, 0 - 4);
        r.num() == 0 - 3 && r.den() == 2 && !r.is_int() && (r + r).is_int()""", SAFE, None),
    ("rational half ties go away from zero", "", """let r = Rational::new(0 - 5, 2);
        r.trunc() == 0 - 2 && r.round() == 0 - 3 && r.abs().round() == 3""", SAFE, None),
    ("rational truncate differs from floor", "", "Rational::new(0 - 1, self.n).trunc() == 0 - 1", FALSE, None),
    ("rational near half with a large denominator", "", """
        Rational::new(4611686018427387904, 9223372036854775807).round() == 1 &&
        Rational::new(0 - 4611686018427387903, 9223372036854775807).round() == 0""", SAFE, None),
    ("rational absolute value overflows", "", """
        Rational::from_int(0 - 9223372036854775807 - 1).abs().is_int()""", FAULT, None),
    ("rational minimum rounds exactly", "", """let n = 0 - 9223372036854775807 - 1;
        Rational::from_int(n).round() == n""", SAFE, None),
    ("rational zero denominator still faults", "", "Rational::new(1, self.n - 2).den() > 0", FAULT, None),
    ("text set picks the first scalar before length", "", """
        let first = choose s in {"z", "ab", "é"} { true };
        first == "ab" """, SAFE, None),
    ("text set rejects a length first choice", "", """
        let first = choose s in {"z", "ab"} { true };
        first == "z" """, FALSE, None),
    ("text conversion keeps character sequences in length order", "", """
        let first = choose cs in {"z".chars(), "ab".chars()} { true };
        first == ['z']""", SAFE, None),
    ("text set keeps prefixes and deduplicates computed elements", "", """
        let s = if self.n == 2 { "a" } else { "" };
        let xs = {s, "a", "", "a🦀".slice(0, 1)};
        xs.len() == 2 && s in xs && (choose x in xs { true }) == "" """, SAFE, None),
    ("text set compares nested record fields", "struct Box { r: String }", """
        let b = choose x in {Box { r: "水" }, Box { r: "éa" }} { true };
        b.r == "éa" """, SAFE, None),
    ("text set allows a user record named Rational", "struct Rational { name: String }", """
        Rational { name: "a" } in {Rational { name: "a" }}""", SAFE, None),
    ("text map visits the lexically first key before a fault", "", """
        let m = {"z" -> 0, "ab" -> self.n};
        m.any(fn(k, v) { k == "ab" || self.n / v > 0 })""", SAFE, None),
    ("text map cannot skip a fault on the first key", "", """
        let m = {"z" -> self.n, "ab" -> 0};
        m.any(fn(k, v) { k == "z" || self.n / v > 0 })""", FAULT, None),
    ("text map updates and removes computed keys", "", """
        let m = {"aé" -> 0, "z" -> 1}.update("a" ++ "é", self.n);
        let k = String::from_chars(['a', 'é']);
        m.len() == 2 && m[k] == self.n && m.remove(k).keys() == {"z"}""", SAFE, None),
    ("text cluster boundaries use two scalars", "", """
        let accent = Char::from_code(769).unwrap_or('x');
        let s = String::from_chars(['e', accent]);
        let i = self.n - 2;
        s.len() == 2 && s.byte_len() == 3 && s[1] == accent &&
        s.slice(0, i).concat(s.slice(i, 2)) == s &&
        s.ends_with(accent.to_string()) && !s.contains("é")""", SAFE, None),
    ("text cluster equality does not normalize", "", """
        let accent = Char::from_code(769).unwrap_or('x');
        let s = if self.n == 2 { "é" } else { "e".concat(accent.to_string()) };
        s == "é" """, FALSE, None),
    ("text cluster byte length is not a slice endpoint", "", """
        let accent = Char::from_code(769).unwrap_or('x');
        let s = String::from_chars(['e', accent]);
        s.slice(0, self.n) == s""", FAULT, None),
    ("text indexes count scalars", "", """let s = "é水🦀a";
        s[self.n - 1] == s.chars()[self.n - 1] && s.slice(1, 3) == "水🦀" """, SAFE, None),
    ("text index past the end", "", '"é"[1] == \'a\'', FAULT, None),
    ("text reversed slice", "", '"é".slice(1, 0) == ""', FAULT, None),
    ("text scalar round trip", "", """let s = String::from_chars(['🦀', 'a']);
        s == '🦀'.to_string() ++ "a" && s.concat("é") == "🦀aé" """, SAFE, None),
    ("text rejects invalid scalars", "", """Char::from_code(0 - self.n).is_none()
        && Char::from_code(55296).is_none() && Char::from_code(57343).is_none()
        && Char::from_code(1114112).is_none() && Char::from_code(4294967393).is_none()""", SAFE, None),
    ("text accepts scalar boundaries", "", """Char::from_code(55295).is_some()
        && Char::from_code(57344).is_some() && Char::from_code(1114111).is_some()
        && Char::from_code('🦀'.code()) == Some('🦀') && 'é' > 'z' && !'é'.is_ascii()""", SAFE, None),
    ("text is ordered lexically", "", """
        "abc" < "b" && "ab" <= "ab" && "abé" > "aba" && "a" >= "" && !("aa" < "a")""", SAFE, None),
    ("text length does not decide order", "", '"z" < "ab"', FALSE, None),
    ("text prefix suffix and middle", "", """let s = "aa🦀é";
        s.contains("a🦀") && s.starts_with("aa") && s.ends_with("🦀é")
        && !s.starts_with("aa🦀éé") && !s.ends_with("aa") && !s.contains("éé")""", SAFE, None),
    ("text empty substring", "", """let s = "";
        s.contains("") && s.starts_with("") && s.ends_with("") && !s.contains("x")""", SAFE, None),
    ("text evaluates the argument on an empty receiver", "", '"".contains("a".slice(0, 2))', FAULT, None),
    ("text UTF8 bytes", "", """let s = "aé水🦀";
        s.byte_len() == 10 && s.bytes() == [97u8, 195u8, 169u8, 230u8, 176u8, 180u8, 240u8, 159u8, 166u8, 128u8]
        && 'a'.len_utf8() == 1 && 'é'.len_utf8() == 2 && '水'.len_utf8() == 3 && '🦀'.len_utf8() == 4""", SAFE, None),
    *((f"{of} {x}, {says}", HELP, f"{e} == {v}", SAFE if says == "true" else FALSE, None)
      for of in ("Option", "Result") for x, e, right, wrong in METHODS[of] for says, v in (("true", right), ("false", wrong))),
    # The receiver comes first, and its fault stays whatever the method reads of it.
    ("a fault in the receiver of is_some", "", f"Some({BAD}).is_some()", FAULT, None),
    ("a fault in the receiver of is_none", "", f"!Some({BAD}).is_none()", FAULT, None),
    ("a fault in the receiver of is_ok", "", f"{OK}{BAD}); r.is_ok()", FAULT, None),
    ("a fault in the receiver of is_err", "", f"{ERR}{BAD}); r.is_err()", FAULT, None),
    ("a fault in the receiver of unwrap_or", "", f"Some({BAD}).unwrap_or(1) == 1", FAULT, None),
    ("a fault in the receiver of a map that drops it", "", f"Some({BAD}).map(fn(_) {{ 3 }}).is_some()", FAULT, None),
    # The callback runs for a payload and for nothing else. Its fault stays where nobody asks for its result.
    ("Option map does not run on None", "", f"let o: Option<Int> = None; o.map(fn(x) {{ {BAD} }}).is_none()", SAFE, None),
    ("Option map runs on Some", "", f"Some(1).map(fn(x) {{ {BAD} }}).is_some()", FAULT, None),
    ("Option and_then does not run on None", "",
     f"let o: Option<Int> = None; o.and_then(fn(x) {{ Some({BAD}) }}).is_none()", SAFE, None),
    ("Option and_then runs on Some", "", f"Some(1).and_then(fn(x) {{ Some({BAD}) }}).is_some()", FAULT, None),
    ("filter does not run on None", "", f"let o: Option<Int> = None; o.filter(fn(x) {{ {BAD} == 1 }}).is_none()", SAFE,
     None),
    ("filter runs on Some", "", f"Some(1).filter(fn(x) {{ {BAD} == 1 }}).is_none()", FAULT, None),
    ("Result map does not run on Err", "", f"{ERR}1); r.map(fn(x) {{ {BAD} }}).is_err()", SAFE, None),
    ("Result map runs on Ok", "", f"{OK}1); r.map(fn(x) {{ {BAD} }}).is_ok()", FAULT, None),
    ("map_err does not run on Ok", "", f"{OK}1); r.map_err(fn(x) {{ {BAD} }}).is_ok()", SAFE, None),
    ("map_err runs on Err", "", f"{ERR}1); r.map_err(fn(x) {{ {BAD} }}).is_err()", FAULT, None),
    ("Result and_then does not run on Err", "",
     f"{ERR}1); r.and_then(fn(x) -> Result<Int, Int> {{ Ok({BAD}) }}).is_err()", SAFE, None),
    ("Result and_then runs on Ok", "", f"{OK}1); r.and_then(fn(x) -> Result<Int, Int> {{ Ok({BAD}) }}).is_ok()", FAULT,
     None),
    # A type that the callback writes, or that a named function has, checks a value that goes into it.
    ("a natural parameter", "", "Some(0 - self.n).map(fn(x: Nat) { 1 }) == Some(1)", FAULT, None),
    ("an integer parameter", "", "Some(0 - self.n).map(fn(x: Int) { 1 }) == Some(1)", SAFE, None),
    ("a natural result", "", "Some(1).map(fn(x) -> Nat { x - self.n }).is_some()", FAULT, None),
    ("an integer result", "", "Some(1).map(fn(x) -> Int { x - self.n }).is_some()", SAFE, None),
    ("a natural parameter of a named function", HELP, "Some(0 - self.n).map(natural).is_some()", FAULT, None),
    ("a natural parameter on nothing", HELP, "let o: Option<Int> = None; o.map(natural).is_none()", SAFE, None),
    ("a natural payload that is kept", "", "let o: Option<Nat> = Some(3); o.filter(fn(x) { x > 1 }).unwrap_or(0) == 3",
     SAFE, None),
    # Scopes.
    ("a callback reads the state and a local", "", "let g = 5; Some(1).map(fn(x) { x + g + self.n }) == Some(6 + self.n)",
     SAFE, None),
    ("a parameter hides a local", "", "let g = 5; Some(1).map(fn(g) { g + g }) == Some(2)", SAFE, None),
    ("a parameter hides a local, the other value", "", "let g = 5; Some(1).map(fn(g) { g + g }) == Some(10)", FALSE, None),
    ("a parameter is gone after the callback", "", "let g = 5; Some(1).map(fn(g) { g }).is_some() && g == 5", SAFE, None),
    ("a callback in a callback", "",
     "Some(2).and_then(fn(x) { Some(3).map(fn(y) { 10 * x + y + self.n }) }) == Some(23 + self.n)", SAFE, None),
    ("the inner parameter hides the outer", "", "Some(2).and_then(fn(x) { Some(3).map(fn(x) { x }) }) == Some(2)", FALSE,
     None),
    ("a pair as a parameter", "", "Some((1, self.n)).map(fn((a, b)) { b - a }) == Some(self.n - 1)", SAFE, None),
    ("a pair as a parameter, turned", "", "Some((1, self.n)).map(fn((a, b)) { a - b }) == Some(self.n - 1)", FALSE, None),
    ("a parameter without a name", "", "Some(1).map(fn(_) { self.n }) == Some(self.n)", SAFE, None),
    ("a block with a let", "", "Some(1).map(fn(x) { let y = x + 1; y * y }) == Some(4)", SAFE, None),
    ("a chain", HELP, "low(self.n).map(fn(x) { x + 1 }).map_err(fn(e) { e * 2 }).unwrap_or(0) == "
     "(if self.n == 2 { 3 } else { 0 })", SAFE, None),
    ("an Option in an Option", "", "Some(Some(self.n)).and_then(fn(o) { o }) == Some(self.n)", SAFE, None),
    # Names of functions.
    ("the name of a function", HELP, "Some(self.n).map(inc) == Some(self.n + 1)", SAFE, None),
    ("the name of another function", HELP, "Some(self.n).filter(big) == None", FALSE, None),
    ("an associated function", "struct T { a: Int }\nimpl T { fn dec(x: Int) -> Int { x - 1 } }\n",
     "Some(self.n).map(T::dec) == Some(self.n - 1)", SAFE, None),
    # Beside what ../generic does.
    ("in a generic function", "fn keep<T>(o: Option<T>, d: T) -> T { o.filter(fn(x) { x != d }).unwrap_or(d) }\n",
     "keep(Some(self.n), 3) == self.n && keep(None, true)", SAFE, None),
    ("a type parameter in a callback", "fn twin<T>(o: Option<T>) -> Option<(T, T)> { o.map(fn(x: T) -> (T, T) { (x, x) }) }\n",
     "twin(Some(self.n)) == Some((self.n, self.n))", SAFE, None),
    ("in a closure that is a value", MAP, "let g = 1; map_seq([1, 3], fn(x) { Some(x).map(fn(y) { y + g + self.n }).unwrap_or(0) }) "
     "== [2 + self.n, 4 + self.n]", SAFE, None),
    ("a closure that is a value, in a callback", MAP,
     "Some(self.n).map(fn(x) { map_seq([1, 2], fn(y) { x * y }) }) == Some([self.n, 2 * self.n])", SAFE, None),
    # Only None and Err evaluate the default. Check selection, faults and captured locals.
    ("a default skipped on Some", "", f"Some(1).unwrap_or({BAD}) == 1", SAFE, None),
    ("a default skipped on Ok", "", f"{OK}1); r.unwrap_or({BAD}) == 1", SAFE, None),
    ("a default fault on None", "", f"let o: Option<Int> = None; o.unwrap_or({BAD}) == 1", FAULT, None),
    ("a default fault on Err", "", f"{ERR}1); r.unwrap_or({BAD}) == 1", FAULT, None),
    ("a default that becomes a natural", "", "let o: Option<Nat> = Some(1); o.unwrap_or(0 - self.n) == 1",
     SAFE, None),
    ("a default computed on None", HELP, "half(self.n).unwrap_or(self.n + 4) == "
     "(if self.n == 3 { 7 } else { self.n / 2 })", SAFE, None),
    ("a default computed on Err", HELP, "let k = self.n + 1; low(self.n).unwrap_or(k * 2) == self.n",
     FALSE, None),
    ("a default that is a field", "", "let o: Option<Int> = None; o.unwrap_or(self.n) == self.n", SAFE, None),
    ("a function in a local", "", "let f = fn(x: Int) { x + 1 }; Some(1).map(f) == Some(2)",
     SAFE, None),
    ("a parameter that holds a function", "fn use(f: fn(Int) -> Int) -> Bool { Some(1).map(f) == Some(2) }\n".replace("use", "ap"),
     "ap(fn(x) { x + 1 })", SAFE, None),
    ("a generic function as a callback", "fn id<T>(x: T) -> T { x }\n", "Some(1).map(id) == Some(1)",
     SAFE, None),
    ("generic callback on a set", "fn keep<T>(x: T) -> Bool { true }\n",
     "{self.n}.filter(keep) == {self.n}", SAFE, None),
    ("generic callback shadowed by a local", "fn keep<T>(x: T) -> Bool { true }\n",
     "let keep = fn(x: Int) { x < 4 }; {self.n}.filter(keep) == {self.n}", FALSE, None),
    ("generic callback changes the option", "fn absent<T>(x: T) -> Option<T> { None }\n",
     "Some(self.n).map(absent) == Some(Some(self.n))", FALSE, None),
    ("generic callback learns each payload", "fn wrap<T>(x: T) -> Option<T> { Some(x) }\n",
     "Some(self.n).and_then(wrap) == Some(self.n) && Some(true).and_then(wrap) == Some(true)", SAFE, None),
    ("generic callback filters a pair", "fn equal<T>(p: (T, T)) -> Bool { p.0 == p.1 }\n",
     "Some((self.n, 2)).filter(equal).is_some()", FALSE, None),
    ("generic callback maps the error", "fn pair<T>(x: T) -> (T, T) { (x, x) }\n",
     "let r: Result<Bool, Int> = Err(self.n); r.map_err(pair) == Err((self.n, self.n))", SAFE, None),
    ("generic callback keeps the error type", "fn pass<T>(x: T) -> Result<T, Bool> { Ok(x) }\n",
     "let r: Result<Int, Bool> = Ok(self.n); r.and_then(pass) == Ok(2)", FALSE, None),
    ("generic callback skips a fault", "fn crash<T>(x: T) -> Int { 1 / 0 }\n",
     "let r: Result<Int, Bool> = Err(true); r.map(crash) == Err(true)", SAFE, None),
    ("generic callback faults on success", "fn crash<T>(x: T) -> Int { 1 / 0 }\n",
     "let r: Result<Int, Bool> = Ok(self.n); r.map(crash).is_ok()", FAULT, None),
    ("generic callback hidden by a local", "fn id<T>(x: T) -> T { x }\n",
     "let id = fn(x: Int) { x + 1 }; Some(1).map(id) == Some(2)", SAFE, None),
    ("generic callback with an unknown type", "fn other<T, U>(x: T) -> Bool { true }\n",
     "Some(1).map(other).is_some()", "refused ok: cannot infer type parameter U for other", None),
    ("a closure between bars", "", "Some(1).filter(|x| x > 0).is_some()", "unread gap: callback at AT", None),
    ("callback try keeps the receiver error", HELP,
     "low(self.n).and_then(fn(x) -> Result<Int, Int> { let y = low(x)?; Ok(y) }).is_ok() == (self.n < 3)",
     SAFE, None),
    ("callback try returns None only from the callback", HELP,
     "Some(self.n).map(fn(x) -> Option<Int> { let y = half(x)?; Some(y + self.n) }) == "
     "(if self.n == 3 { Some(None) } else { Some(Some(self.n / 2 + self.n)) })", SAFE, None),
    ("callback try skips a fault after Err", HELP,
     "let r: Result<Int, Int> = Ok(self.n); "
     "r.and_then(fn(x) -> Result<Int, Int> { let y = low(x)?; Ok(8 / (y - 3)) }) == "
     "(if self.n == 2 { Ok(-8) } else { Err(self.n) })", SAFE, None),
    ("callback try propagates a missing value in the tail", HELP,
     "Some(self.n).and_then(fn(x) -> Option<Int> { Some(half(x)? + 1) }).is_some()", FALSE, None),
    ("callback try evaluates a fault after success", HELP,
     "Some(self.n).and_then(fn(x) -> Option<Int> { let y = half(x)?; Some(8 / (y - 1)) }).is_some()",
     FAULT, None),
    ("callback try refuses Nat to Int error coercion",
     "fn low_nat_err(x: Int) -> Result<Int, Nat> { if x < 3 { Ok(x) } else { Err(x.to_nat()) } }\n",
     "let r: Result<Int, Int> = Ok(self.n); "
     "r.and_then(fn(x) -> Result<Int, Int> { let y = low_nat_err(x)?; Ok(y) }).is_ok() == (self.n < 3)",
     "unread gap: error type at AT", None),
    ("callback try refuses Int to Nat error coercion", HELP,
     "let r: Result<Int, Nat> = Ok(self.n); "
     "r.and_then(fn(x) -> Result<Int, Nat> { let y = low(x)?; Ok(y) }).is_ok() == (self.n < 3)",
     "unread gap: error type at AT", None),
    ("callback try refuses range to Int error coercion",
     "fn low_range_err(x: Int) -> Result<Int, 0..10> { if x < 3 { Ok(x) } else { Err(x) } }\n",
     "let r: Result<Int, Int> = Ok(self.n); "
     "r.and_then(fn(x) -> Result<Int, Int> { let y = low_range_err(x)?; Ok(y) }).is_ok() == (self.n < 3)",
     "unread gap: error type at AT", None),
    ("callback try refuses Int to range error coercion", HELP,
     "let r: Result<Int, 0..10> = Ok(self.n); "
     "r.and_then(fn(x) -> Result<Int, 0..10> { let y = low(x)?; Ok(y) }).is_ok() == (self.n < 3)",
     "unread gap: error type at AT", None),
    ("callback try refuses guarded Nat to Int error coercion",
     "fn chk(x: Int) -> Result<Bool, Nat> { if x < 3 { Ok(true) } else { Err(x.to_nat()) } }\n",
     "let r: Result<Int, Int> = Ok(self.n); "
     "r.and_then(fn(x) -> Result<Bool, Int> { Ok(x > 0 && chk(x)?) }).is_ok() == (self.n < 3)",
     "unread gap: error type at AT", None),
    ("function try refuses Nat to Int error coercion",
     "fn low_nat_err(x: Int) -> Result<Int, Nat> { if x < 3 { Ok(x) } else { Err(x.to_nat()) } }\n"
     "fn pass(x: Int) -> Result<Int, Int> { let y = low_nat_err(x)?; Ok(y) }\n",
     "pass(self.n).is_ok() == (self.n < 3)", "unread gap: error type at AT", None),
    ("function try refuses Int to Nat error coercion",
     "fn low_neg(x: Int) -> Result<Int, Int> { if x < 3 { Ok(x) } else { Err(0 - x) } }\n"
     "fn pass(x: Int) -> Result<Int, Nat> { let y = low_neg(x)?; Ok(y) }\n",
     "pass(self.n).is_ok() == (self.n < 3)", "unread gap: error type at AT", None),
    ("function try refuses range to Int error coercion",
     "fn low_range_err(x: Int) -> Result<Int, 0..10> { if x < 3 { Ok(x) } else { Err(x) } }\n"
     "fn pass(x: Int) -> Result<Int, Int> { let y = low_range_err(x)?; Ok(y) }\n",
     "pass(self.n).is_ok() == (self.n < 3)", "unread gap: error type at AT", None),
    ("function try refuses Int to range error coercion",
     HELP + "fn pass(x: Int) -> Result<Int, 0..10> { let y = low(x)?; Ok(y) }\n",
     "pass(self.n).is_ok() == (self.n < 3)", "unread gap: error type at AT", None),
    ("function try refuses annotated Nat let on Int Result",
     HELP + "fn pass(x: Int) -> Result<Int, Int> { let y: Nat = low(x)?; Ok(y) }\n",
     "pass(self.n).is_ok() == (self.n < 3)", "unread gap: type mismatch at AT", None),
    ("callback try refuses annotated Int let on Nat Result",
     "fn low_nat_ok(x: Int) -> Result<Nat, Int> { if x < 3 { Ok(x.to_nat()) } else { Err(x) } }\n",
     "let r: Result<Int, Int> = Ok(self.n); "
     "r.and_then(fn(x) -> Result<Int, Int> { let y: Int = low_nat_ok(x)?; Ok(y) }).is_ok() == (self.n < 3)",
     "unread gap: type mismatch at AT", None),
    ("function try refuses Result tail payload coercion",
     HELP + "fn low_nat_ok(x: Int) -> Result<Nat, Int> { if x < 3 { Ok(x.to_nat()) } else { Err(x) } }\n"
     "fn pass(x: Int) -> Result<Int, Int> { let y = low(x)?; low_nat_ok(y) }\n",
     "pass(self.n).is_ok() == (self.n < 3)", "unread gap: branch types at AT", None),
    ("callback refuses Result return error coercion",
     "fn low_nat_err(x: Int) -> Result<Int, Nat> { if x < 3 { Ok(x) } else { Err(x.to_nat()) } }\n",
     "let r: Result<Int, Int> = Ok(self.n); "
     "r.and_then(fn(x) -> Result<Int, Int> { low_nat_err(x) }).is_ok() == (self.n < 3)",
     "unread gap: type mismatch at AT", None),
    ("explicit Err coerces Nat to Int without try", "",
     "let r: Result<Int, Int> = Ok(self.n); "
     "r.and_then(fn(x) -> Result<Int, Int> { if x < 3 { Ok(x) } else { Err(x.to_nat()) } }).is_ok() == (self.n < 3)",
     SAFE, None),
    ("function explicit Err coerces Nat to Int without try",
     "fn pass(x: Int) -> Result<Int, Int> { if x < 3 { Ok(x) } else { Err(x.to_nat()) } }\n",
     "pass(self.n).is_ok() == (self.n < 3)", SAFE, None),
    ("function try allows annotated Nat let on Option",
     HELP + "fn pass(x: Int) -> Option<Int> { let y: Nat = half(x)?; Some(y) }\n",
     "pass(self.n).is_some() == (self.n % 2 == 0)", SAFE, None),
    ("two parameters", "", "Some(1).filter(fn(x, y) { true }).is_some()", "unread gap: callback at AT", None),
    ("a function of two parameters", "fn two(x: Int, y: Int) -> Bool { true }\n", "Some(1).filter(two).is_some()",
     "unread gap: argument count at AT", None),
    ("an argument too many", "", "Some(1).is_some(1)", "unread gap: method at AT", None),
    ("no argument", "", "Some(1).unwrap_or() == 1", "unread gap: method at AT", None),
    ("a predicate that is no Bool", "", "Some(1).filter(fn(x) { x }).is_some()", "unread gap: type mismatch at AT", None),
    ("and_then without an Option", "", "Some(1).and_then(fn(x) { x }) == Some(1)",
     "unread gap: the result of a callback at AT", None),
    ("and_then with a Result on an Option", HELP, "Some(1).and_then(low) == Some(1)",
     "unread gap: the result of a callback at AT", None),
    ("and_then with another error type", "", f"{OK}1); r.and_then(fn(x) -> Result<Int, Bool> {{ Ok(x) }}).is_ok()",
     "unread gap: the error type of a callback at AT", None),
    ("a default of another type", "", "Some(1).unwrap_or(true) == 1", "unread gap: type mismatch at AT", None),
    ("None, of no type", "", "None.is_none()", "unread gap: None without an expected type at AT", None),
    ("a result of no type", "", "Some(1).map(fn(x) { None }).is_some()",
     "unread gap: None without an expected type at AT", None),
    ("map_err on an Option", "", "Some(1).map_err(fn(x) { x }).is_some()", "unread gap: method at AT", None),
    ("filter on a Result", HELP, "low(1).filter(fn(x) { true }).is_ok()", "unread gap: method at AT", None),
    ("a method of the source with the name of one", "impl<T> Option<T> { fn is_some(self) -> Bool { false } }\n",
     "Some(1).is_some()", SAFE, None),
    ("another method of the source", "impl<T> Option<T> { fn first(self) -> Bool { true } }\n", "Some(1).first()",
     "unread gap: method at AT", "safe 3"),
]

# Which type a value has where a type is written. Spock keeps the value's own type unless it has to rebuild the value.
KIND = "impl Nat { fn kind(self) -> Int { 1 } }\nimpl Int { fn kind(self) -> Int { 2 } }\n"
GIVEN = """let n: Nat = 1; let i: Int = self.n;
        let ns: Set<Nat> = {n}; let is: Set<Int> = {i}; let nq: Seq<Nat> = [n]; let iq: Seq<Int> = [i];
        """
PART = "fn part(x: Int) -> Option<Nat> { if x > 9 { None } else { Some(x.to_nat()) } }\n"
PARTS = PART + """fn whole(x: Int) -> Option<Int> { if x > 9 { None } else { Some(x) } }
fn parts(x: Int) -> Option<Set<Nat>> { if x > 9 { None } else { Some({1}) } }
fn few(x: Int) -> Option<0..=5> { if x > 9 { None } else { Some(1) } }
"""
# Name, statements and then a value, whether it is a `Nat`, and declarations.
KINDS: list[tuple[str, str, bool, str]] = [
    ("let Int from Nat", "let x: Int = n; x", True, ""),
    ("let Nat from Int", "let x: Nat = i; x", True, ""),
    ("let Int from a literal", "let x: Int = 1; x", False, ""),
    ("let through an alias", "let x: Count = n; x", True, "type Count = Int;\n"),
    ("let Int from a constant Nat", "let x: Int = ONE; x", True, "const ONE: Nat = 1;\n"),
    ("let Seq of Int from Seq of Nat", "let s: Seq<Int> = nq; s[0]", True, ""),
    ("let Set of Int from Set of Nat", "let s: Set<Int> = ns; s.min()", True, ""),
    ("let Set of Nat from Set of Int", "let s: Set<Nat> = is; s.min()", True, ""),
    ("let Map of Int from Map of Nat", "let m: Map<Nat, Nat> = {n -> n}; let q: Map<Int, Int> = m; q[1]", True, ""),
    ("let Option is rebuilt", "let o = Some(n); let q: Option<Int> = o; q.unwrap_or(0)", False, ""),
    ("let tuple, first part", "let t: (Int, Nat) = (n, i); t.0", True, ""),
    ("let tuple pattern", "let (a, b): (Int, Int) = (n, i); a", True, ""),
    ("let of an if", "let x: Int = if i == 2 { n } else { n + 1 }; x", True, ""),
    ("let of an if with an Int branch", "let x: Int = if i == 2 { n } else { i }; x", False, ""),
    ("let of an if between sequences", "let s: Seq<Int> = if i == 2 { nq } else { nq }; s[0]", True, ""),
    ("let of a match", "let x: Int = match i == 2 { true => n, false => n }; x", False, ""),
    ("let of a sequence literal", "let s: Seq<Int> = [n]; s[0]", False, ""),
    ("let of a map literal", "let m: Map<Int, Int> = {n -> n}; m[1]", False, ""),
    ("set comprehension", "let s: Set<Int> = {x for x in ns}; s.min()", True, ""),
    ("sequence comprehension", "let s: Seq<Int> = [x for x in nq]; s[0]", True, ""),
    ("map comprehension, value", "let m: Map<Int, Int> = {k -> n for k in is}; m[i]", True, ""),
    ("map comprehension, key", "let m: Map<Int, Int> = {k -> 0 for k in ns}; m.keys().min()", True, ""),
    ("union of Nat sets", "let s: Set<Int> = ns | ns; s.min()", True, ""),
    ("union reads its right side as the left one", "let s: Set<Int> = ns | is; s.min()", True, ""),
    ("union with a wider left side", "let s: Set<Int> = is | ns; s.min()", False, ""),
    ("difference has the type of its left side", "(ns - {i + 5}).min()", True, ""),
    ("intersection has the type of its left side", "(ns & {1, i}).min()", True, ""),
    ("concatenation", "let s: Seq<Int> = nq ++ nq; s[0]", True, ""),
    ("options side by side", "[Some(n), Some(n)][0].unwrap_or(0)", False, ""),
    ("Some where an Option is written", "let o: Option<Int> = Some(n); o.unwrap_or(0)", False, ""),
    ("callback parameter in place, set", "ns.map(fn(x: Int) { x }).min()", True, ""),
    ("callback parameter in place, option", "Some(n).map(fn(x: Int) { x }).unwrap_or(0)", True, ""),
    ("callback parameter in place, map", "{1 -> n}.map_values(fn(x: Int) { x })[1]", True, ""),
    ("callback parameter of a call, map", "nq.map(fn(x: Int) { x })[0]", False, ""),
    ("callback parameter of a call, flat_map", "nq.flat_map(fn(x: Int) { [x] })[0]", False, ""),
    ("result", "f(n)", False, "fn f(x: Nat) -> Int { x }\n"),
    ("result of a sequence", "f(nq)[0]", False, "fn f(x: Seq<Nat>) -> Seq<Int> { x }\n"),
    ("field", "Q { q: nq }.q[0]", False, "struct Q { q: Seq<Int> }\n"),
    ("constructor payload", "match V::A(n) { A(x) => x, B => 0 }", False, "type V = A(Int) | B;\n"),
    ("sequence with a type parameter", "let x: Int = n; h(x)[0]", False, "fn h<T>(x: T) -> Seq<T> { [x] }\n"),
]
CASES += [("type of " + name, KIND + functions,
           GIVEN + f"{lets}{semi} ({last.strip()}).kind() == {1 if nat else 2}", SAFE, None)
          for name, value, nat, functions in KINDS for lets, semi, last in [value.rpartition(";")]]
TO_NAT = "impl Nat { fn to_nat(self) -> Nat { 0 } }\n"
CASES += [
    ("a Nat behind an Int annotation has its own to_nat", TO_NAT, "let n: Nat = 1; let x: Int = n; x.to_nat() == 1", FALSE, None),
    ("elements behind an Int annotation have their own to_nat", TO_NAT,
     "let xs: Seq<Nat> = [1]; let s: Seq<Int> = xs; s[0].to_nat() == 1", FALSE, None),
    ("a union with a set of Nat faults on a negative element", "",
     "let n: Set<Nat> = {1}; let i: Set<Int> = {self.n - 3}; let s: Set<Int> = n | i; s.len() > 0", FAULT, None),
    ("type of a map comprehension's key in its value", KIND, GIVEN +
     "let m: Map<Nat, Int> = {k -> k.kind() for k in is}; m[i.to_nat()] == 1", SAFE, None),
    ("type of a parameter", KIND + "fn f(x: Int) -> Int { x.kind() }\n", GIVEN + "f(n) == 2", SAFE, None),
    ("type of a let in a generic function", KIND + "fn g<T>(t: T, n: Nat) -> Int { let x: Int = n; x.kind() }\n",
     GIVEN + "g(true, n) == 1", SAFE, None),
    ("type of a let in a closure", KIND, GIVEN + "let f = fn(x: Nat) { let y: Int = x; y.kind() }; f(n) == 1", SAFE, None),
    ("type of a let that a closure holds", KIND, GIVEN + "let x: Int = n; iq.map(fn(y) { x.kind() }) == [1]", SAFE, None),
    ("type of a payload taken out by a question mark",
     KIND + PART + "fn p(x: Int) -> Option<Int> { let y: Int = part(x)?; Some(y.kind()) }\n", "p(1) == Some(2)", SAFE, None),
    ("type of a let with a question mark in its value", KIND + PART +
     "fn p<T>(t: T, x: Int) -> Option<Int> { let y: Int = part(x)? + 1; Some(y.kind()) }\n", "p(true, 1) == Some(1)", SAFE, None),
    *((f"type of {name}, {says}", KIND + PART + "fn whole(x: Int) -> Option<Int> { if x > 9 { None } else { Some(x) } }\n"
       + f"fn p(x: Int, n: Nat) -> Option<Int> {{ {lets} }}\n", f"let n: Nat = 1; p(self.n, n) == Some({value})", want, None)
      for name, lets, right in (
          ("an unannotated if with a question mark", "let y = if x > 0 { part(x)? } else { n }; Some(y.kind())", 1),
          ("an if with a question mark and an Int arm", "let y = if x > 0 { part(x)? } else { x }; Some(y.kind())", 1),
          ("an if with question marks, the first an Int", "let y = if x < 0 { whole(x)? } else { part(x)? }; Some(y.kind())", 2),
          ("an annotated if with a question mark", "let y: Int = if x > 0 { part(x)? } else { x }; Some(y.kind())", 2),
          ("an operand with a question mark in it", "let y: Set<Int> = {part(x)?} | {n}; Some(y.min().kind())", 1),
          ("a part with a question mark in it", "let y: (Seq<Int>, Int) = ([part(x)?], x); Some(y.0[0].kind())", 1))
      for says, value, want in (("right", right, SAFE), ("wrong", 3 - right, FALSE))),
    *((f"a Nat arm beside a question mark, {how}", PART + f"fn p(x: Int, n: Nat) -> Option<Int> {{ {lets} Some(y) }}\n",
       "let n: Nat = 1; p(self.n, n).is_some()", "unread gap: branch types at AT", "error")
      for how, lets in (
          ("annotated", "let y: Int = if x > 9 { part(x)? } else { n };"),
          ("first", "let y: Int = if x < 9 { n } else { part(x)? };"),
          ("in an operand", "let y: Int = if x > 9 { part(x)? } else { [part(x)?][0] };"))),
    ("an if with a question mark converts to its first arm", PART +
     "fn p(x: Int) -> Option<Int> { let y = if x > 9 { part(x)? } else { x - 9 }; Some(y) }\n", "p(self.n).is_some()", FAULT, None),
    ("an annotated if with a question mark converts to the annotation", PART +
     "fn p(x: Int) -> Option<Int> { let y: Int = if x > 9 { part(x)? } else { x - 9 }; Some(y) }\n", "p(self.n).is_some()", SAFE, None),
    *((f"an if converts to its first arm, {how}", PARTS + f"fn p(x: Int, b: Bool, n: Nat) -> Option<Int> {{ let y = {value}; Some(1) }}\n",
       "let n: Nat = 1; p(self.n, false, n).is_some()", FAULT, None)
      for how, value in (
          ("a plain Nat and then a question mark", "if b { n } else { whole(0 - x)? }"),
          ("two question marks", "if b { part(x)? } else { whole(0 - x)? }"),
          ("sets", "if b { parts(x)? } else { {0 - x} }"))),
    ("an if keeps the range of its first arm", PARTS + "impl Int { fn tag(self) -> Int { 1 } }\n"
     "fn p(x: Int, b: Bool) -> Option<Int> { let y = if b { few(x)? } else { 10 }; Some(y.tag()) }\n", "p(self.n, true) == Some(1)",
     "unread gap: branch types at AT", None),
    ("a predicate of any in place", KIND, GIVEN + "nq.any(fn(x: Int) { x.kind() == 1 })", SAFE, None),
    ("a predicate of all in place", KIND, GIVEN + "ns.all(fn(x: Int) { x.kind() == 1 })", SAFE, None),
    ("a predicate of filter on a set in place", KIND, GIVEN + "ns.filter(fn(x: Int) { x.kind() == 1 }).len() == 1", SAFE, None),
    ("a predicate of filter on a sequence is a call", KIND, GIVEN + "nq.filter(fn(x: Int) { x.kind() == 2 }).len() == 1", SAFE, None),
    ("a predicate of a map in place", KIND, "{1 -> 2}.map_values(fn(v) { v.to_nat() }).all(fn(k: Int, v: Int) { v.kind() == 1 })", SAFE, None),
    ("a callback that leaves early is a call", KIND + PART, GIVEN +
     "Some(n).and_then(fn(x: Int) -> Option<Int> { let y = part(1)?; Some(x.kind()) }) == Some(2)", SAFE, None),
    ("a callback that cannot leave early is in place", KIND, GIVEN +
     "Some(n).and_then(fn(x: Int) -> Option<Int> { Some(x.kind()) }) == Some(1)", SAFE, None),
    ("a let refuses a sequence of Int as one of Nat", "", "let i: Seq<Int> = [1]; let s: Seq<Nat> = i; s.len() == 1",
     "unread gap: type mismatch at AT", None),
    ("a let refuses a map with Int keys as one with Nat keys", "",
     "let i: Map<Int, Int> = {1 -> 1}; let m: Map<Nat, Int> = i; m.len() == 1", "unread gap: type mismatch at AT", None),
    ("a let refuses a mapped sequence of Int as one of Nat", "", "let s: Seq<Nat> = [1].map(fn(x) { self.n }); s.len() == 1",
     "unread gap: type mismatch at AT", None),
    ("a callback refuses a sequence of another element type", "",
     "let n: Seq<Nat> = [1]; {n}.map(fn(x: Seq<Int>) { x.len() }) == {1}", "refused ok: the type of a callback parameter", None),
]

# Spock reads one side of an operator first. The type that this side then has, and not the one that is wanted of the
# result, is the type that the other side has to take on. Subtraction and intersection keep it, also inside elements.
ECHO = "fn echo<T>(x: T) -> T { x }\n"
CASES += [
    *((f"a generic operand beside Nat elements faults, {name}", ECHO, GIVEN + f"let u: {of} = {value}; u.len() > 0", FAULT, None)
      for name, of, value in (
          ("union", "Set<Int>", "ns | {echo(i - 9)}"),
          ("union with a literal", "Set<Int>", "ns | {echo(-1)}"),
          ("concatenation", "Seq<Int>", "nq ++ [echo(i - 9)]"),
          ("a chain", "Set<Int>", "ns | {echo(i)} | {echo(i - 9)}"))),
    *((f"{name} keeps Nat inside {of}, {says}", KIND, GIVEN +
       f"let s: Set<{t}> = {{{one}}}; (s {op} {{{other}}}).all(fn(x) {{ {read}.kind() == {k} }})", want, None)
      for of, t, one, minus, read in (
          ("sets", "Set<Nat>", "ns", "{i - 9}", "x.min()"),
          ("sequences", "Seq<Nat>", "nq", "[i - 9]", "x[0]"),
          ("tuples", "(Nat, Nat)", "(n, n)", "(i, i - 9)", "x.0"),
          ("maps", "Map<Nat, Nat>", "{1 -> n}", "{1 -> i - 9}", "x[1]"))
      for name, op, other in (("difference", "-", minus), ("intersection", "&", f"{one}, {minus}"))
      for says, k, want in (("right", 1, SAFE), ("wrong", 2, FALSE))),
]


def shown(result: str) -> str:
    """Without the place of a gap, which the text of HELP moves."""
    return re.sub(r"\bat \d+$", "at AT", result)


READ = """import V11SpecializeSearch
def main (args : List String) : IO Unit := do
  for path in args do
    IO.println s!"file\\t{path}"
    let _ ← F0.V11.Search.mainG [path, "m", "700", path ++ ".cert"]
"""


def library() -> list[Row]:
    """Two models for each method. A method counts as read only if both outcomes are the right ones."""
    d = OUT / "library"
    d.mkdir()
    (d / "Read.lean").write_text(READ)
    listed = [(of, x, says, f"{e} == {v}") for of, rows in METHODS.items() for x, e, right, wrong in rows
              for says, v in (("true", right), ("false", wrong))]

    def make(i: int) -> str:
        path = d / f"{i}.spock"
        path.write_text(program(HELP, listed[i][3]))
        if not dump(d, path.name, d / f"{i}.json"):
            raise SystemExit(f"no graph of {listed[i]}")
        return engine(d, path.name, "m") if SPOCK else ""

    with ThreadPoolExecutor(limited(4)) as pool:
        engines = list(pool.map(make, range(len(listed))))
    r = subprocess.run([LEAN, "-j1", "--run", "Read.lean", *(f"{i}.json" for i in range(len(listed)))], cwd=d,
                       capture_output=True, text=True, timeout=1800, env=dict(os.environ, LEAN_PATH=str(BUILD / "lib")))
    (d / "read.log").write_text(r.stdout + r.stderr)
    found: dict[str, str] = {}
    for line in r.stdout.splitlines():
        if line.startswith("file\t"):
            name = line.split("\t")[1]
        else:
            found[name] = line.replace("\t", " ")
    seen: dict[tuple[str, str], dict[str, str]] = {}
    rows = []
    for i, (of, x, says, _) in enumerate(listed):
        want = "safe 3" if says == "true" else "invariant"
        got = words(found.get(f"{i}.json", "nothing"))
        seen.setdefault((of, x), {})[says] = "yes" if got == want else "no" if got == "refused" else f"WRONG: {got}"
        if SPOCK:
            rows.append(row(f"engine: {of} {x}, {says}", engines[i] == want, engines[i]))
    table = [(of, x, " and ".join(sorted(set(v.values())))) for (of, x), v in seen.items()]
    with (OUT / "library.tsv").open("w") as f:
        csv.writer(f, delimiter="\t", lineterminator="\n").writerows([("type", "method", "read"), *table])
    with (HERE / "library.tsv").open() as f:
        committed = {(r["type"], r["method"]): r["read"] for r in csv.DictReader(f, delimiter="\t")}
    if set(committed) != set(seen):
        rows.append(row("library.tsv lists the methods", False, str(set(committed) ^ set(seen))))
    return rows + [row(f"{of} {x}", committed.get((of, x)) == read, f"read: {read}") for of, x, read in table]


def case(spec: tuple[str, str, str, str, str | None]) -> list[Row]:
    name, functions, body, want, other = spec
    if want.endswith("AT"):
        # The proof is about the refusal as it is. Only its text is compared here.
        d = OUT / ("look_" + re.sub(r"\W+", "_", name))
        d.mkdir()
        (d / "small.spock").write_text(program(functions, body))
        if not dump(d, "small.spock", d / "graph.json"):
            return [(name, "FAILED", "no source")]
        got = generic["search"](d, "graph.json", "m", "cert.json")
        if not shown(got).startswith(want.removesuffix("AT")):
            return [(name, "FAILED", got)]
        want = got
    return small((name, functions, body, want, other))


def linked() -> list[Row]:
    """The two models of two.spock, whose callbacks are in another file."""
    d = OUT / "linked"
    d.mkdir()
    # The linker needs a root with a name.
    (d / "src").mkdir()
    for name in ("two", "helper"):
        shutil.copy(HERE / f"{name}.spock", d / "src")
    if not dump(d, "src/two.spock", d / "graph.json"):
        return [("two files", "FAILED", "no source")]
    rows = []
    for model, want in (("holds", SAFE), ("fails", FALSE)):
        seen = generic["search"](d, "graph.json", model, f"{model}.cert.json")
        short = re.sub(r"^violation \d+", "violation", seen)
        rows.append(row(f"two files, {model}", short == want, seen))
        if SPOCK:
            says = engine(d, "src/two.spock", model)
            rows.append(row(f"engine: two files, {model}", says == words(seen), says))
    return rows


def main() -> None:
    OUT.mkdir()
    (OUT / "Run.lean").write_text("import V11SpecializeSearch\ndef main := F0.V11.Search.mainG\n")
    rows = library() + linked()
    with ThreadPoolExecutor(limited(6)) as pool:
        rows += [r for rs in pool.map(case, CASES) for r in rs]
    with (OUT / "controls.tsv").open("w") as f:
        csv.writer(f, delimiter="\t", lineterminator="\n").writerows([("control", "result", "observed"), *rows])
    for r in rows:
        print(*r, sep="\t")
    bad = [r for r in rows if r[1] != "ok"]
    print(f"{len(rows) - len(bad)} of {len(rows)} controls pass")
    raise SystemExit(bool(bad))


if __name__ == "__main__":
    main()
