//! Standalone controls for the decoder shared with the compiled transport.
#![deny(warnings)]

pub mod collections;

// This example exposes a module for CUTWIRE and a Cargo test harness only.
fn main() {}

#[cfg(test)]
mod tests {
    use crate::collections::{Limits, Refusal, decode};
    use spock_ir::{Program, Rational, Ty, Type, Value};

    const LIMITS: Limits = Limits { depth: 128, bytes: 16 << 20 };

    fn read(p: &Program, t: Ty, raw: &str) -> Result<Value, Refusal> {
        decode(p, t, raw, LIMITS, &|_| panic!("unexpected rational leaf"))
    }

    fn refused(p: &Program, t: Ty, raw: &str, reason: Refusal) {
        assert_eq!(read(p, t, raw), Err(reason), "{raw}");
        println!("PASS {} refused {reason:?}", p.show(t));
    }

    fn banks() -> Program {
        const SOURCE: &str = include_str!("../../../../specs/missionaries_and_cannibals.spock");
        spock_types::load("missionaries_and_cannibals.spock", SOURCE, Some("three_each")).unwrap()
    }

    // NativeMain.lean:157-161, V11Value.lean:6-11,210,381-393. Each
    // constructor is {k:index,a:args}, each pair is con 0 [key,value].
    // missionaries_and_cannibals.spock:13,27-37,60-66 fixes the initial
    // map and the Person indices. Expect East -> all six, West -> empty.
    const INITIAL: &str = r#"[
        {"k":0,"a":[{"k":0,"a":[]},[
            {"k":0,"a":[]},{"k":1,"a":[]},{"k":2,"a":[]},
            {"k":3,"a":[]},{"k":4,"a":[]},{"k":5,"a":[]}]]},
        {"k":0,"a":[{"k":1,"a":[]},[]]}
    ]"#;

    #[test]
    fn checkpoint() {
        let mut p = banks();
        let field = &p.state_fields()[1];
        assert_eq!(field.name, "who_is_on_bank");
        let t = field.ty;
        let Type::Map(k, v) = *p.ty(t) else { panic!("bank map") };
        let Type::Def(bank) = *p.ty(k) else { panic!("Bank") };
        let Type::Set(person) = *p.ty(v) else { panic!("people") };
        let Type::Def(person) = *p.ty(person) else { panic!("Person") };
        let east = Value::Ctor(bank, 0, vec![]);
        let west = Value::Ctor(bank, 1, vec![]);
        let people = Value::Set((0..6).map(|i| Value::Atom(person, i)).collect());
        let expected = Value::Map(vec![(east.clone(), people), (west, Value::Set(vec![]))]);
        let got = read(&p, t, INITIAL).unwrap();
        assert_eq!(got, expected);
        assert_eq!(got.show(&p), "{East -> {m1, m2, m3, c1, c2, c3}, West -> {}}");
        println!("PASS three_each {} {}", p.show(t), got.show(&p));
        let conflict = INITIAL.replace(r#"{"k":1,"a":[]},[]"#, r#"{"k":0,"a":[]},[]"#);
        refused(&p, t, &conflict, Refusal::ConflictingKey);

        let state = p.intern(Type::Def(p.state));
        let raw = format!(r#"{{"k":0,"a":[{{"k":0,"a":[]}},{}]}}"#, INITIAL);
        assert_eq!(read(&p, state, &raw), Ok(Value::Struct(p.state, vec![east, expected])));
        println!("PASS full initial state");
    }

    #[test]
    fn typed_pair_and_atom_refusals() {
        let p = banks();
        let t = p.state_fields()[1].ty;
        let empty = r#"{"k":0,"a":[{"k":0,"a":[]},[]]}"#;
        refused(&p, t, &format!("[{empty},{empty}]"), Refusal::DuplicateKey);
        refused(&p, t, &INITIAL.replace(r#""k":5"#, r#""k":6"#), Refusal::UnknownAtom);
        refused(&p, t, &INITIAL.replacen(r#""k":0"#, r#""k":1"#, 1), Refusal::WrongTag);
        refused(&p, t, r#"[{"k":0,"a":[{"k":0,"a":[]},[false]]}]"#, Refusal::ElementType);
        refused(&p, t, r#"[{"k":0,"a":[{"k":0,"a":[]}]}]"#, Refusal::MissingArgument);
        refused(&p, t, r#"[{"k":0,"a":[{"k":0,"a":[]},[],1]}]"#, Refusal::ExtraData);
        refused(&p, t, r#"[[0,[{"k":0,"a":[]},[]]]]"#, Refusal::ElementType);
        refused(&p, t, r#"[{"k":0,"a":[],"x":1}]"#, Refusal::ElementType);
        refused(&p, t, r#"[{"k":0,"k":0,"a":[]}]"#, Refusal::ElementType);
        refused(&p, t, "[] []", Refusal::ExtraData);
        refused(&p, t, "[", Refusal::InvalidJson);
        assert_eq!(read(&p, t, "[]"), Ok(Value::Map(vec![])));
    }

    #[test]
    fn shorter_first_then_elementwise() {
        let mut p = banks();
        let int = p.intern(Type::Int);
        let set = p.intern(Type::Set(int));
        let nested = p.intern(Type::Set(set));
        // V11Value.lean:51-54 orders [9] before [0,1], unlike Rust.
        assert!(vec![9] > vec![0, 1]);
        let short = Value::Set(vec![Value::Int(9)]);
        let long = Value::Set(vec![Value::Int(0), Value::Int(1)]);
        assert_eq!(
            read(&p, nested, "[[9],[0,1]]"),
            Ok(Value::Set(vec![short.clone(), long.clone()]))
        );
        refused(&p, nested, "[[0,1],[9]]", Refusal::SetOrder);
        refused(&p, nested, "[[0,2],[0,1]]", Refusal::SetOrder);
        refused(&p, nested, "[[1],[1]]", Refusal::DuplicateElement);
        refused(&p, nested, "[[1,1]]", Refusal::DuplicateElement);
        let map = p.intern(Type::Map(set, int));
        let a = r#"{"k":0,"a":[[9],3]}"#;
        let b = r#"{"k":0,"a":[[0,1],2]}"#;
        assert_eq!(
            read(&p, map, &format!("[{a},{b}]")),
            Ok(Value::Map(vec![(short, Value::Int(3)), (long, Value::Int(2))]))
        );
        refused(&p, map, &format!("[{b},{a}]"), Refusal::MapOrder);
        let maps = p.intern(Type::Set(map));
        assert!(read(&p, maps, &format!("[[{b}],[{a},{b}]]")).is_ok());
        refused(&p, maps, &format!("[[{a},{b}],[{b}]]"), Refusal::SetOrder);
        let c = r#"{"k":0,"a":[[9],4]}"#;
        assert!(read(&p, maps, &format!("[[{a}],[{c}]]")).is_ok());
        refused(&p, maps, &format!("[[{c}],[{a}]]"), Refusal::SetOrder);
        println!("PASS length before elements for nested sets, map keys and whole maps");
    }

    #[test]
    fn variants_and_sequences() {
        // V11Elab.lean:745,1566-1577 and lower.rs:2307-2354.
        let mut p = spock_types::load(
            "variants.spock",
            r#"
            struct State { x: Option<Int>, y: Result<Int, Bool> }
            impl State {
                action init() -> State { State { x: Some(1), y: Err(false) } }
                action next(self) -> State { self }
            }
            model variants { init = State::init; next = State::next; }
        "#,
            None,
        )
        .unwrap();
        let x = p.state_fields()[0].ty;
        let y = p.state_fields()[1].ty;
        let Type::Def(option) = *p.ty(x) else { panic!("Option") };
        let Type::Def(result) = *p.ty(y) else { panic!("Result") };
        let both = p.intern(Type::Tuple(vec![x, y]));
        let flag = p.intern(Type::Bool);
        let map = p.intern(Type::Map(flag, both));
        let raw = r#"[
            {"k":0,"a":[false,{"k":0,"a":[{"k":0,"a":[]},{"k":0,"a":[-2]}]}]},
            {"k":0,"a":[true,{"k":0,"a":[{"k":1,"a":[1]},{"k":1,"a":[false]}]}]}
        ]"#;
        assert_eq!(
            read(&p, map, raw),
            Ok(Value::Map(vec![
                (
                    Value::Bool(false),
                    Value::Tuple(vec![
                        Value::Ctor(option, 0, vec![]),
                        Value::Ctor(result, 0, vec![Value::Int(-2)])
                    ])
                ),
                (
                    Value::Bool(true),
                    Value::Tuple(vec![
                        Value::Ctor(option, 1, vec![Value::Int(1)]),
                        Value::Ctor(result, 1, vec![Value::Bool(false)])
                    ])
                ),
            ]))
        );
        refused(&p, x, r#"{"k":2,"a":[]}"#, Refusal::WrongTag);
        refused(&p, x, r#"{"k":1,"a":[]}"#, Refusal::MissingArgument);
        refused(&p, y, r#"{"k":1,"a":[0]}"#, Refusal::ElementType);
        let seq = p.intern(Type::Seq(flag));
        assert_eq!(
            read(&p, seq, "[true,false,true]"),
            Ok(Value::Seq(vec![Value::Bool(true), Value::Bool(false), Value::Bool(true)]))
        );
        let nat = p.intern(Type::Nat);
        refused(&p, nat, "-1", Refusal::ElementType);
        println!("PASS Map<Bool,(Option<Int>,Result<Int,Bool>)> and unchanged sequence");
    }

    #[test]
    fn machine_integers_are_exact_at_every_width() {
        use spock_ir::bitvec::{BitVecType, IntWidth, Signedness};

        let mut p = banks();
        for signedness in [Signedness::Unsigned, Signedness::Signed] {
            for width in [IntWidth::W8, IntWidth::W16, IntWidth::W32, IntWidth::W64] {
                let bv = BitVecType { width, signedness };
                let ty = p.intern(Type::BitVec(bv));
                let (lo, hi) = bv.bounds();
                let check = |n: i128| {
                    let Ok(Value::BitVec(v)) = read(&p, ty, &n.to_string()) else {
                        panic!("lost {n} at {bv}")
                    };
                    assert_eq!((v.ty(), v.to_int()), (bv, n));
                };
                if width == IntWidth::W8 {
                    for n in lo..=hi {
                        check(n);
                    }
                } else {
                    check(lo);
                    check(hi);
                }
                for n in [lo - 1, hi + 1] {
                    refused(&p, ty, &n.to_string(), Refusal::MachineIntegerRange);
                }
                for raw in ["-0", "1.0", "1e0", r#""1""#, "false", "100000000000000000000"] {
                    assert_eq!(read(&p, ty, raw), Err(Refusal::MachineInteger), "{bv}: {raw}");
                }
            }
        }
    }

    #[test]
    fn signed_keys_and_nested_unsigned_payloads() {
        use spock_ir::bitvec::{BitVec, BitVecType, IntWidth, Signedness};

        let mut p = banks();
        let signed = BitVecType { width: IntWidth::W8, signedness: Signedness::Signed };
        let unsigned = BitVecType { width: IntWidth::W64, signedness: Signedness::Unsigned };
        let key = p.intern(Type::BitVec(signed));
        let wide = p.intern(Type::BitVec(unsigned));
        let values = p.intern(Type::Set(wide));
        let map = p.intern(Type::Map(key, values));
        let a = r#"{"k":0,"a":[-1,[1,18446744073709551615]]}"#;
        let b = r#"{"k":0,"a":[0,[]]}"#;
        let v = |ty, n| Value::BitVec(BitVec::from_int(ty, n).unwrap());
        let payload = Value::Set(vec![v(unsigned, 1), v(unsigned, i128::from(u64::MAX))]);
        assert_eq!(
            read(&p, map, &format!("[{a},{b}]")),
            Ok(Value::Map(vec![(v(signed, -1), payload), (v(signed, 0), Value::Set(vec![]))]))
        );
        refused(&p, map, &format!("[{b},{a}]"), Refusal::MapOrder);
        refused(&p, map, &format!("[{a},{a}]"), Refusal::DuplicateKey);
        refused(&p, values, "[18446744073709551615,1]", Refusal::SetOrder);
        refused(&p, values, "[1,1]", Refusal::DuplicateElement);
        refused(&p, map, r#"[{"k":0,"a":[-129,[]]}]"#, Refusal::MachineIntegerRange);
        refused(&p, map, r#"[{"k":0,"a":[0,[-1]]}]"#, Refusal::MachineIntegerRange);
    }

    #[test]
    fn float_order_keys_preserve_bits_and_reject_noncanonical_nans() {
        use spock_ir::float::{FloatType, FloatVal};
        let mut p = banks();
        for width in [FloatType::F8, FloatType::F16, FloatType::F32, FloatType::F64] {
            let t = p.intern(Type::Float(width));
            let sign = 1u64 << (width.bits() - 1);
            let check = |bits: u64| {
                let key =
                    if bits >= sign { -1 - i128::from(bits - sign) } else { i128::from(bits) };
                let got = read(&p, t, &key.to_string());
                let value = FloatVal::from_bits(width, bits);
                if value.bits == bits {
                    assert_eq!(got, Ok(Value::Float(value)), "{width}: {key}");
                } else {
                    assert_eq!(got, Err(Refusal::FloatKey), "{width}: {key}");
                }
            };
            if width.bits() <= 16 {
                for bits in 0..2 * sign {
                    check(bits);
                }
            } else {
                for bits in [
                    0,
                    1,
                    sign,
                    sign + 1,
                    FloatVal::inf(width).bits,
                    FloatVal::neg_inf(width).bits,
                    width.canonical_nan_bits(),
                    width.canonical_nan_bits() + 1,
                    sign | width.canonical_nan_bits(),
                ] {
                    check(bits);
                }
            }
            for key in [i128::from(sign), -1 - i128::from(sign)] {
                assert!(read(&p, t, &key.to_string()).is_err());
            }
            for bad in ["false", "1.0", "0e1", "-0", "\"0\""] {
                refused(&p, t, bad, Refusal::ElementType);
            }
            let set = p.intern(Type::Set(t));
            let neg = Value::Float(FloatVal::from_bits(width, sign));
            let pos = Value::Float(FloatVal::from_bits(width, 0));
            assert_eq!(read(&p, set, "[-1,0]"), Ok(Value::Set(vec![neg, pos])));
            refused(&p, set, "[0,-1]", Refusal::SetOrder);
            refused(&p, set, "[-1,-1]", Refusal::DuplicateElement);
        }
    }

    #[test]
    fn unicode_scalars_and_lexicographic_strings() {
        let mut p = banks();
        let ch = p.intern(Type::Char);
        for code in [0, 0xd7ff, 0xe000, 0x10ffff] {
            assert_eq!(
                read(&p, ch, &code.to_string()),
                Ok(Value::Char(char::from_u32(code).unwrap()))
            );
        }
        let text = p.intern(Type::String);
        for bad in ["-1", "55296", "57343", "1114112"] {
            refused(&p, ch, bad, Refusal::UnicodeScalar);
            refused(&p, text, &format!(r#"{{"k":0,"a":[97,{bad}]}}"#), Refusal::UnicodeScalar);
        }
        let empty = r#"{"k":0,"a":[]}"#;
        let aa = r#"{"k":0,"a":[97,97]}"#;
        let b = r#"{"k":0,"a":[98]}"#;
        let set = p.intern(Type::Set(text));
        assert_eq!(
            read(&p, set, &format!("[{empty},{aa},{b}]")),
            Ok(Value::Set(["", "aa", "b"].map(|s| Value::String(s.into())).to_vec()))
        );
        refused(&p, set, &format!("[{b},{aa}]"), Refusal::SetOrder);
        refused(&p, text, r#"{"k":1,"a":[97]}"#, Refusal::WrongTag);
        refused(&p, text, r#"{"k":0,"a":[true]}"#, Refusal::ElementType);
        refused(&p, text, r#"{"k":0,"a":[97],"a":[]}"#, Refusal::ElementType);
        refused(&p, text, r#"{"k":0}"#, Refusal::ElementType);
        refused(&p, text, r#""hello""#, Refusal::ElementType);
        refused(&p, ch, r#""a""#, Refusal::ElementType);
        assert_eq!(
            decode(&p, text, aa, Limits { depth: 1, ..LIMITS }, &|_| unreachable!()),
            Err(Refusal::TooDeep)
        );
    }

    #[test]
    fn leaf_receives_exact_tag_and_failure_propagates() {
        let mut p = banks();
        let r = p.intern(Type::Rational);
        let set = p.intern(Type::Set(r));
        // V11Core.lean:225, ratTag for 0/1 is 2^189.
        let raw = r#"{"k":784637716923335095479473677900958302012794430558004314112,"a":[0,1]}"#;
        let input = format!("[{raw}]");
        let zero = Value::Rational(Rational::new(0, 1).unwrap());
        assert_eq!(
            decode(&p, set, &input, LIMITS, &|a| {
                assert_eq!(a.get(), raw);
                Ok(zero.clone())
            }),
            Ok(Value::Set(vec![zero.clone()]))
        );
        assert_eq!(
            decode(&p, set, &input, LIMITS, &|_| anyhow::bail!("leaf refused")),
            Err(Refusal::InvalidRational)
        );
        println!("PASS exact rational leaf, refusal propagated");
    }

    #[test]
    fn limits() {
        let mut p = banks();
        let t = p.state_fields()[1].ty;
        let exact = Limits { depth: 4, bytes: INITIAL.len() };
        let check = |limits| decode(&p, t, INITIAL, limits, &|_| unreachable!());
        assert!(check(exact).is_ok());
        assert_eq!(check(Limits { depth: 3, ..exact }), Err(Refusal::TooDeep));
        assert_eq!(check(Limits { bytes: INITIAL.len() - 1, ..exact }), Err(Refusal::TooLarge));
        let mut t = p.intern(Type::Int);
        for _ in 0..128 {
            t = p.intern(Type::Seq(t));
        }
        let deep = format!("{}0{}", "[".repeat(4096), "]".repeat(4096));
        assert_eq!(
            decode(
                &p,
                t,
                &deep,
                Limits { depth: usize::MAX, bytes: usize::MAX },
                &|_| unreachable!()
            ),
            Err(Refusal::TooDeep)
        );
        println!("PASS inclusive budgets, TooDeep, TooLarge and hard recursion cap");
    }

    #[test]
    fn constructor_depth_boundary() {
        // CheckBytes.lean:362,384-400: every V on the path consumes one
        // level. Neither JSON's "a" array nor the tag consumes another.
        let mut p = banks();
        let mut t = p.intern(Type::Int);
        let mut input = "0".to_owned();
        for _ in 0..127 {
            t = p.intern(Type::Tuple(vec![t]));
            input = format!(r#"{{"k":0,"a":[{input}]}}"#);
        }
        assert!(read(&p, t, &input).is_ok());
        t = p.intern(Type::Tuple(vec![t]));
        input = format!(r#"{{"k":0,"a":[{input}]}}"#);
        assert_eq!(read(&p, t, &input), Err(Refusal::TooDeep));
        println!("PASS constructor depth 128 accepted, 129 refused TooDeep");
    }
}
