use crate::fair_deadline::{Binding, Error, Index, PropertyOccurrence, Wire};
use spock_engine::{Ending, State, Value};
use spock_ir::ActionId;

fn witness(values: &[i64], t: usize, far: usize) -> Wire<usize> {
    Wire {
        property: PropertyOccurrence { position: 4, index: 0 },
        history: values
            .iter()
            .map(|&n| State { action: None, args: vec![], fields: vec![Value::Int(n)] })
            .collect(),
        ending: Ending::Prefix,
        back_to: None,
        t,
        far,
    }
}

fn decode(wire: &Wire<usize>) -> Result<Binding, Error> {
    Binding::decode(&serde_json::to_string(wire).unwrap())
}

#[test]
fn crossing_and_parking_keep_repeats_and_the_exact_trigger() {
    for (wire, alternative) in [
        (witness(&[0, 0, 1, 2], 0, 3), witness(&[0, 0, 1, 2], 1, 2)),
        (witness(&[0, 0], 0, 1), witness(&[0, 0], 1, 0)),
    ] {
        let original = Binding::try_from(wire.clone()).unwrap();
        let encoded = serde_json::to_string(&original).unwrap();
        let decoded = Binding::decode(&encoded).unwrap();
        assert_eq!(decoded.0, wire);
        assert_eq!(original.compare(&decoded), Ok(()));

        let other = decode(&alternative).unwrap();
        assert_eq!(other.0, alternative);
        assert_eq!(original.compare(&other), Err(Error::IndicesMismatch));
    }
}

#[test]
fn absent_and_null_back_to_bind_the_same_prefix() {
    let wire = witness(&[0, 0], 0, 1);
    let original = decode(&wire).unwrap();
    let mut fields = serde_json::to_value(&wire).unwrap();
    assert_eq!(fields.as_object_mut().unwrap().remove("back_to"), Some(serde_json::Value::Null));
    assert_eq!(Binding::decode(&fields.to_string()).unwrap(), original);
}

#[test]
fn property_history_and_ending_must_be_named_and_present() {
    let wire = witness(&[0], 0, 0);
    let positional = (&wire.property, &wire.history, &wire.ending, wire.back_to, wire.t, wire.far);
    let text = serde_json::to_string(&positional).unwrap();
    assert_eq!(Binding::decode(&text), Err(Error::ExpectedObject));
    for key in ["property", "history", "ending"] {
        let mut fields = serde_json::to_value(&wire).unwrap();
        fields.as_object_mut().unwrap().remove(key).unwrap();
        let error = Binding::decode(&fields.to_string()).unwrap_err();
        assert!(
            matches!(&error, Error::Malformed(message) if message.starts_with(&format!("missing field `{key}`"))),
            "{key}: {error:?}"
        );
    }
}

#[test]
fn both_indices_are_required_integer_tokens() {
    let text = serde_json::to_string(&witness(&[0, 0], 0, 1)).unwrap();
    for (field, which) in [(r#""t":0"#, Index::T), (r#""far":1"#, Index::Far)] {
        let missing = text.replace(&format!(",{field}"), "");
        assert_eq!(Binding::decode(&missing), Err(Error::Missing(which)));
        let (key, _) = field.split_once(':').unwrap();
        for (token, error) in [
            ("null", Error::Missing(which)),
            ("-1", Error::Negative(which)),
            ("-0", Error::Negative(which)),
            ("1.5", Error::NonInteger(which)),
            ("1.0", Error::NonInteger(which)),
            ("1e0", Error::NonInteger(which)),
            (r#""1""#, Error::NonInteger(which)),
            ("18446744073709551616", Error::Overflow(which)),
        ] {
            let invalid = text.replace(field, &format!("{key}:{token}"));
            assert_eq!(Binding::decode(&invalid), Err(error), "{invalid}");
        }
    }
}

#[test]
fn duplicate_fields_fail_before_last_value_can_win() {
    let text = serde_json::to_string(&witness(&[0, 0], 0, 1)).unwrap();
    for (field, duplicate, key) in [
        (r#""t":0"#, r#""\u0074":1"#, "t"),
        (r#""far":1"#, r#""far":0"#, "far"),
        (r#""back_to":null"#, r#""back_to":0"#, "back_to"),
        (r#""history":"#, r#""history":[]"#, "history"),
        (r#""index":0"#, r#""index":1"#, "index"),
        (r#""fields":"#, r#""fields":[]"#, "fields"),
        (r#""Int":0"#, r#""Int":1"#, "Int"),
    ] {
        let invalid = text.replacen(field, &format!("{duplicate},{field}"), 1);
        assert_eq!(
            Binding::decode(&invalid),
            Err(Error::InvalidKeys(format!("duplicate JSON key `{key}`"))),
            "{invalid}"
        );
    }
}

#[test]
fn checked_length_rejects_overflow_in_either_addition_and_out_of_range_indices() {
    for (t, far) in [(usize::MAX, 1), (1, usize::MAX), (usize::MAX, 0), (0, usize::MAX)] {
        assert_eq!(decode(&witness(&[0], t, far)), Err(Error::LengthOverflow));
    }
    for (t, far) in [(2, 0), (0, 2)] {
        assert_eq!(
            decode(&witness(&[0, 0], t, far)),
            Err(Error::WrongLength { expected: 3, actual: 2 })
        );
    }
}

#[test]
fn history_must_start_at_an_initial_state_and_reach_the_bound_endpoint() {
    assert_eq!(decode(&witness(&[], 0, 0)), Err(Error::EmptyHistory));
    let mut step = witness(&[0], 0, 0);
    step.history[0].action = Some(ActionId(1));
    assert_eq!(decode(&step), Err(Error::NotInitial));
    for shortened in [&[0, 0, 1], &[0, 1, 2]] {
        assert_eq!(
            decode(&witness(shortened, 0, 3)),
            Err(Error::WrongLength { expected: 4, actual: 3 })
        );
    }
}

#[test]
fn a_consistent_length_does_not_authorize_a_different_history() {
    let original = decode(&witness(&[0, 0, 1, 2], 0, 3)).unwrap();
    for other in [
        witness(&[0, 1, 2], 0, 2),
        witness(&[0, 0, 1], 0, 2),
        witness(&[0, 1, 0, 2], 0, 3),
        witness(&[0, 0, 1, 3], 0, 3),
    ] {
        assert_eq!(original.compare(&decode(&other).unwrap()), Err(Error::HistoryMismatch));
    }
}

#[test]
fn the_setting_position_and_entry_both_identify_the_property() {
    let wire = witness(&[0, 0], 0, 1);
    let original = decode(&wire).unwrap();
    for property in
        [PropertyOccurrence { position: 5, index: 0 }, PropertyOccurrence { position: 4, index: 1 }]
    {
        let other = decode(&Wire { property, ..wire.clone() }).unwrap();
        assert_eq!(original.compare(&other), Err(Error::PropertyMismatch));
    }
}

#[test]
fn only_a_prefix_without_a_back_edge_is_a_deadline_witness() {
    let mut wire = witness(&[0, 0], 0, 1);
    wire.back_to = Some(0);
    assert_eq!(decode(&wire), Err(Error::BackEdge));
    wire.back_to = None;
    for ending in [
        Ending::Stutters,
        Ending::Branch,
        Ending::Probability,
        Ending::Back { to: 0, step: wire.history[0].clone() },
    ] {
        wire.ending = ending;
        assert_eq!(decode(&wire), Err(Error::NotPrefix));
    }
}

fn malformed(text: &str, reason: &str) {
    let error = Binding::decode(text).unwrap_err();
    assert!(
        matches!(&error, Error::Malformed(message) if message.starts_with(reason)),
        "expected {reason:?}, got {error:?} for {text}"
    );
}

fn record() -> serde_json::Value {
    serde_json::to_value(witness(&[0, 0], 0, 1)).unwrap()
}

#[test]
fn rejects_positional_property_and_states_together() {
    let text = r#"{"property":[4,0],"history":[[null,[],[{"Int":0}]],[null,[],[{"Int":0}]]],"ending":"Prefix","back_to":null,"t":0,"far":1}"#;
    assert_eq!(Binding::decode(text), Err(Error::ExpectedObject));
}

#[test]
fn rejects_positional_property() {
    let mut data = record();
    data["property"] = serde_json::json!([4, 0]);
    assert_eq!(Binding::decode(&data.to_string()), Err(Error::ExpectedObject));
}

#[test]
fn rejects_positional_state() {
    let mut data = record();
    data["history"][1] = serde_json::json!([null, [], [Value::Int(0)]]);
    assert_eq!(Binding::decode(&data.to_string()), Err(Error::ExpectedObject));
}

#[test]
fn rejects_positional_float() {
    let mut data = record();
    data["history"][0]["fields"][0] = serde_json::json!({"Float": ["F64", 0]});
    assert_eq!(Binding::decode(&data.to_string()), Err(Error::ExpectedObject));
}

#[test]
fn rejects_positional_rational() {
    let mut data = record();
    data["history"][0]["fields"][0] = serde_json::json!({"Rational": [1, 2]});
    assert_eq!(Binding::decode(&data.to_string()), Err(Error::ExpectedObject));
}

#[test]
fn rejects_extra_state_field() {
    let mut data = record();
    data["history"][0]["extra"] = 1.into();
    assert_eq!(Binding::decode(&data.to_string()), Err(Error::UnexpectedField("extra".into())));
}

#[test]
fn rejects_extra_float_field() {
    let mut data = serde_json::to_value(witness(&[0], 0, 0)).unwrap();
    data["history"][0]["fields"][0] =
        serde_json::json!({"Float": {"ty": "F64", "bits": 0, "extra": 1}});
    assert_eq!(Binding::decode(&data.to_string()), Err(Error::UnexpectedField("extra".into())));
}

#[test]
fn rejects_extra_rational_field() {
    let mut data = serde_json::to_value(witness(&[0], 0, 0)).unwrap();
    data["history"][0]["fields"][0] =
        serde_json::json!({"Rational": {"num": 1, "den": 2, "extra": 1}});
    assert_eq!(Binding::decode(&data.to_string()), Err(Error::UnexpectedField("extra".into())));
}

#[test]
fn rejects_omitted_action_even_when_null_is_valid() {
    let mut data = record();
    data["history"][0].as_object_mut().unwrap().remove("action").unwrap();
    assert_eq!(Binding::decode(&data.to_string()), Err(Error::MissingField("action".into())));
}

#[test]
fn rejects_extra_field_deep_in_action_arguments() {
    let mut data = record();
    data["history"][1]["action"] = 3.into();
    data["history"][1]["args"] = serde_json::json!([{"Map": [
        [{"Int": 1}, {"Seq": [{"Rational": {"num": 1, "den": 2, "back_to": null}}]}]
    ]}]);
    assert_eq!(Binding::decode(&data.to_string()), Err(Error::UnexpectedField("back_to".into())));
}

#[test]
fn rejects_object_spelling_of_a_unit_variant() {
    let mut data = record();
    data["ending"] = serde_json::json!({"Prefix": null});
    assert_eq!(Binding::decode(&data.to_string()), Err(Error::WireMismatch));
}

#[test]
fn unknown_record_and_property_fields_are_rejected() {
    let mut data = record();
    data["extra"] = 1.into();
    malformed(&data.to_string(), "unknown field `extra`");
    let mut data = record();
    data["property"]["extra"] = 1.into();
    malformed(&data.to_string(), "unknown field `extra`");
}

#[test]
fn null_required_members_and_invalid_json_are_rejected() {
    for (key, reason) in [
        ("property", "invalid type: null, expected struct PropertyOccurrence"),
        ("history", "invalid type: null, expected a sequence"),
        ("ending", "expected value"),
    ] {
        let mut data = record();
        data[key] = serde_json::Value::Null;
        malformed(&data.to_string(), reason);
    }
    let text = serde_json::to_string(&witness(&[0, 0], 0, 1)).unwrap();
    malformed(&format!("{text} []"), "trailing characters");
    for (key, value) in [("t", 0), ("far", 1)] {
        for (token, reason) in [("+1", "expected value"), ("01", "invalid number")] {
            let bad = text.replace(&format!(r#""{key}":{value}"#), &format!(r#""{key}":{token}"#));
            malformed(&bad, reason);
        }
    }
}

#[test]
fn initial_arguments_are_invalid_and_later_actions_and_arguments_are_bound() {
    let mut wire = witness(&[0, 1], 0, 1);
    wire.history[0].args.push(Value::Int(8));
    assert_eq!(decode(&wire), Err(Error::NotInitial));
    wire.history[0].args.clear();
    wire.history[1].action = Some(ActionId(1));
    wire.history[1].args.push(Value::Int(8));
    let original = decode(&wire).unwrap();
    let mut changed = wire.clone();
    changed.history[1].action = Some(ActionId(2));
    assert_eq!(original.compare(&decode(&changed).unwrap()), Err(Error::HistoryMismatch));
    wire.history[1].args[0] = Value::Int(9);
    assert_eq!(original.compare(&decode(&wire).unwrap()), Err(Error::HistoryMismatch));
}

#[test]
fn all_value_variants_and_full_width_numbers_round_trip() {
    use spock_ir::float::{FloatType, FloatVal};
    use spock_ir::{Rational, TypeId};

    let mut wire = witness(&[0], 0, 0);
    wire.history[0].fields = vec![
        Value::Bool(true),
        Value::Int(i64::MAX),
        Value::Atom(TypeId(1), 2),
        Value::Struct(TypeId(2), vec![Value::Int(i64::MIN)]),
        Value::Ctor(TypeId(3), 1, vec![Value::Int(42)]),
        Value::Tuple(vec![Value::Char('λ'), Value::Bool(false)]),
        Value::Set(vec![Value::Int(0)]),
        Value::Seq(vec![Value::Int(1)]),
        Value::Map(vec![(Value::Int(0), Value::Int(1))]),
        Value::BitVec("18446744073709551615u64".parse().unwrap()),
        Value::Float(FloatVal::from_bits(FloatType::F64, 0xffef_ffff_ffff_ffff)),
        Value::Rational(Rational::new(1, 2).unwrap()),
        Value::Char('🦀'),
        Value::String("quoted \"string\"".into()),
    ];
    let binding = Binding::try_from(wire).unwrap();
    let encoded = serde_json::to_string_pretty(&binding).unwrap();
    assert_eq!(Binding::decode(&encoded).unwrap(), binding);
}

#[test]
fn oversized_domain_integers_cannot_round_to_valid_values() {
    let text = serde_json::to_string(&witness(&[0], 0, 0)).unwrap();
    for token in ["18446744073709551616", "-9223372036854775809"] {
        let bad = text.replace(r#""Int":0"#, &format!(r#""Int":{token}"#));
        malformed(&bad, "invalid type: floating point");
    }
    let extra = text.replace(r#""action":null"#, r#""action":null,"extra":18446744073709551616"#);
    assert_eq!(Binding::decode(&extra), Err(Error::UnexpectedField("extra".into())));
}

#[test]
fn ordinary_violation_serializes_the_exact_binding() {
    use crate::fair_deadline::violation;
    let example = witness(&[0, 0, 1, 2], 0, 3);
    let output =
        violation("quick".into(), example.property, example.history.clone(), 0, 3).unwrap();
    let json = serde_json::to_value(&output).unwrap();
    assert_eq!(json["kind"], "property");
    let received = Binding::decode(&json["witness"].to_string()).unwrap();
    assert_eq!(received.0, example);
    assert_eq!(
        violation("quick".into(), example.property, example.history, 1, 3).unwrap_err(),
        Error::WrongLength { expected: 5, actual: 4 }
    );
}
