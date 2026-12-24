//! The Rust side of the comparison, over the public interface of `spock_ir` and `spock_engine`.
//!
//!     float_parity ir REQUESTS RESULTS     answer each request, one a line, with `FloatVal`
//!     float_parity engine SOURCE MODEL     check a model on both backends, and print the floats of the trace

use std::fmt::Write as _;
use std::{env, fs, process};

use spock_engine::{Backend, Options, Outcome, check_on};
use spock_ir::Value;
use spock_ir::float::{FloatOp, FloatType, FloatVal, parse_literal};
use spock_syntax::lexer::{Tok, Token, lex};

fn width(text: &str) -> FloatType {
    match text {
        "8" => FloatType::F8,
        "16" => FloatType::F16,
        "32" => FloatType::F32,
        "64" => FloatType::F64,
        _ => panic!("width {text}"),
    }
}

fn answer(line: &str) -> String {
    let parts: Vec<&str> = line.split('\t').collect();
    if let ["lit", want, raw] = parts[..] {
        // A literal is one token of the lexer. The rest of `parse_literal`, signs and names, is for traces.
        let token = lex(raw).ok().and_then(|tokens| tokens.into_iter().next());
        if !matches!(token, Some(Token { tok: Tok::Float(text), .. }) if text == raw) {
            return "error".into();
        }
        let want = if want == "-" { FloatType::F64 } else { width(want) };
        return match parse_literal(raw, want) {
            Ok(v) => format!("{} {:x}", v.ty.bits(), v.bits),
            Err(_) => "error".into(),
        };
    }
    if let ["signed", _, raw] = parts[..] {
        return parse_literal(raw, FloatType::F64)
            .map_or("error".into(), |v| format!("{} {:x}", v.ty.bits(), v.bits));
    }
    let ty = width(parts[1]);
    if let ["fromInt", _, n] = parts[..] {
        return format!("{:x}", FloatVal::from_i64(ty, n.parse().expect("an i64")).bits);
    }
    let raw: Vec<u64> =
        parts[2..].iter().map(|x| u64::from_str_radix(x, 16).expect("hex")).collect();
    let v: Vec<FloatVal> = raw.iter().map(|x| FloatVal::from_bits(ty, *x)).collect();
    let bits = |x: FloatVal| format!("{:x}", x.bits);
    let unary = |op| bits(v[0].eval_unary(op));
    let binary = |op| bits(v[0].eval_binary(op, v[1]));
    match parts[0] {
        "add" => binary(FloatOp::Add),
        "sub" => binary(FloatOp::Sub),
        "mul" => binary(FloatOp::Mul),
        "div" => binary(FloatOp::Div),
        "rem" => binary(FloatOp::Rem),
        "min" => binary(FloatOp::Min),
        "max" => binary(FloatOp::Max),
        "neg" => unary(FloatOp::Neg),
        "abs" => unary(FloatOp::Abs),
        "floor" => unary(FloatOp::Floor),
        "ceil" => unary(FloatOp::Ceil),
        "round" => unary(FloatOp::Round),
        "trunc" => unary(FloatOp::Trunc),
        "sqrt" => unary(FloatOp::Sqrt),
        "eq" => v[0].ieee_eq(v[1]).to_string(),
        "ne" => (!v[0].ieee_eq(v[1])).to_string(),
        "lt" => v[0].ieee_lt(v[1]).to_string(),
        "le" => v[0].ieee_le(v[1]).to_string(),
        "gt" => v[0].ieee_gt(v[1]).to_string(),
        "ge" => v[0].ieee_ge(v[1]).to_string(),
        // The engine compares words, which are equal exactly if the bits are.
        "totalEq" => (v[0] == v[1]).to_string(),
        "isNaN" => v[0].is_nan().to_string(),
        "isInfinite" => v[0].is_infinite().to_string(),
        "isFinite" => v[0].is_finite().to_string(),
        // Rust has no method for this one.
        "isZero" => v[0].ieee_eq(FloatVal::from_bits(ty, 0)).to_string(),
        "toBits" | "fromBits" => bits(v[0]),
        "toInt" => to_int(v[0]),
        "nan" => bits(FloatVal::nan(ty)),
        "inf" => bits(FloatVal::inf(ty)),
        "negInf" => bits(FloatVal::neg_inf(ty)),
        "order" => format!("{:?}", v[0].total_cmp(v[1]))
            .to_lowercase()
            .replace("less", "lt")
            .replace("equal", "eq")
            .replace("greater", "gt"),
        op => match op.strip_prefix("to") {
            Some(target) => bits(FloatVal::from_f64(width(target), v[0].to_f64())),
            None => panic!("operation {op}"),
        },
    }
}

/// `spock_engine::float::eval` is private to its crate, so this repeats its `ToInt`. `run.py` also asks
/// the engine itself, for a sample of the results and for each kind of error.
fn to_int(v: FloatVal) -> String {
    let f = v.to_f64();
    if !f.is_finite() {
        return "not finite".into();
    }
    let t = f.trunc();
    if t < (i64::MIN as f64) || t >= 9223372036854775808.0 {
        return "out of range".into();
    }
    (t as i64).to_string()
}

fn engine(path: &str, model: &str) {
    let source = fs::read_to_string(path).expect("a source");
    let program = spock_types::load(path, &source, Some(model)).unwrap_or_else(|e| {
        eprintln!("{e:?}");
        process::exit(1)
    });
    let options = Options { workers: 1, progress: false, ..Options::default() };
    for (name, backend) in [("machine", Backend::MachineCode), ("vm", Backend::Vm)] {
        let outcome = check_on(&program, &options, backend).outcome;
        let (kind, what) = match &outcome {
            Outcome::Ok => ("ok", ""),
            Outcome::AssumptionViolated { name } => ("assumption", name.as_str()),
            Outcome::InvariantViolated { name, .. } => ("invariant", name.as_str()),
            Outcome::Error { message, .. } => ("error", message.as_str()),
            _ => ("other", ""),
        };
        println!("{name}\t{kind}\t{what}");
        for state in outcome.trace() {
            let mut line = format!("{name}\tstate");
            for value in &state.fields {
                match value {
                    Value::Float(f) => write!(line, "\t{}:{:x}", f.ty.bits(), f.bits),
                    Value::Int(n) => write!(line, "\t{n}"),
                    Value::Rational(r) => write!(line, "\t{r}"),
                    other => write!(line, "\t{other:?}"),
                }
                .expect("a string");
            }
            println!("{line}");
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["ir", requests, results] => {
            let text = fs::read_to_string(requests).expect("requests");
            let out: String = text.lines().map(|line| answer(line) + "\n").collect();
            fs::write(results, out).expect("results");
        }
        ["engine", source, model] => engine(source, model),
        _ => panic!("ir REQUESTS RESULTS, or engine SOURCE MODEL"),
    }
}
