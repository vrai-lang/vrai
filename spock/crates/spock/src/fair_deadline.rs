//! The ordinary fair-deadline witness. Binding checks the shape of the prefix.
//! Whether it starts legally and proves a miss needs the model and a joint continuation.

use serde::{Deserialize, Serialize};
use serde_json::{Value as Json, value::RawValue};
use spock_engine::{Ending, State};

/// Position of the effective properties setting and entry within that setting.
/// This occurrence only has meaning relative to a bound request and its source graph.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
struct PropertyOccurrence {
    position: usize,
    index: usize,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
struct Wire<I> {
    property: PropertyOccurrence,
    history: Vec<State>,
    ending: Ending,
    back_to: Option<usize>,
    t: I,
    far: I,
}

#[derive(Debug, Eq, PartialEq, Serialize)]
#[serde(transparent)]
struct Binding(Wire<usize>);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Index {
    T,
    Far,
}

#[derive(Debug, Eq, PartialEq)]
enum Error {
    InvalidKeys(String),
    ExpectedObject,
    UnexpectedField(String),
    MissingField(String),
    WireMismatch,
    Malformed(String),
    Missing(Index),
    Negative(Index),
    NonInteger(Index),
    Overflow(Index),
    NotPrefix,
    BackEdge,
    EmptyHistory,
    NotInitial,
    LengthOverflow,
    WrongLength { expected: usize, actual: usize },
    PropertyMismatch,
    HistoryMismatch,
    IndicesMismatch,
}

// Read the original JSON token so neither a fraction nor an oversized integer
// can be rounded through a floating-point conversion.
fn index(which: Index, token: Option<&RawValue>) -> Result<usize, Error> {
    let text = token.ok_or(Error::Missing(which))?.get();
    if text.starts_with('-') {
        return Err(Error::Negative(which));
    }
    text.parse::<usize>().map_err(|e| match e.kind() {
        std::num::IntErrorKind::PosOverflow => Error::Overflow(which),
        _ => Error::NonInteger(which),
    })
}

impl TryFrom<Wire<usize>> for Binding {
    type Error = Error;

    fn try_from(wire: Wire<usize>) -> Result<Self, Error> {
        if wire.ending != Ending::Prefix {
            return Err(Error::NotPrefix);
        }
        if wire.back_to.is_some() {
            return Err(Error::BackEdge);
        }
        let first = wire.history.first().ok_or(Error::EmptyHistory)?;
        if first.action.is_some() || !first.args.is_empty() {
            return Err(Error::NotInitial);
        }
        let end = wire.t.checked_add(wire.far).ok_or(Error::LengthOverflow)?;
        let expected = end.checked_add(1).ok_or(Error::LengthOverflow)?;
        let actual = wire.history.len();
        if expected != actual {
            return Err(Error::WrongLength { expected, actual });
        }
        Ok(Self(wire))
    }
}

impl From<serde_json::Error> for Error {
    fn from(error: serde_json::Error) -> Self {
        Self::Malformed(error.to_string())
    }
}

// The domain serializers name every struct field, even State.action when null.
// Check both key sets at every object and descend through all ordered containers,
// including tuple payloads and both sides of map entries.
fn check_wire(input: &Json, encoded: &Json) -> Result<(), Error> {
    match (input, encoded) {
        (Json::Object(actual), Json::Object(expected)) => {
            if let Some(key) = actual.keys().find(|key| !expected.contains_key(*key)) {
                return Err(Error::UnexpectedField(key.clone()));
            }
            for (key, value) in expected {
                let field = actual.get(key).ok_or_else(|| Error::MissingField(key.clone()))?;
                check_wire(field, value)?;
            }
        }
        (_, Json::Object(_)) => return Err(Error::ExpectedObject),
        (Json::Array(actual), Json::Array(expected)) if actual.len() == expected.len() => {
            for (item, value) in actual.iter().zip(expected) {
                check_wire(item, value)?;
            }
        }
        _ if input == encoded => {}
        _ => return Err(Error::WireMismatch),
    }
    Ok(())
}

impl Binding {
    fn decode(text: &str) -> Result<Self, Error> {
        // Serde also accepts positional arrays for structs. Require named fields.
        if !text.trim_start().starts_with('{') {
            return Err(Error::ExpectedObject);
        }
        spock_types::check_no_duplicate_json_keys(text).map_err(Error::InvalidKeys)?;
        // Decode typed integers and raw index tokens before constructing a JSON
        // tree. Every accepted numeric leaf fits i64 or u64, including Float bits.
        let wire: Wire<Option<&RawValue>> = serde_json::from_str(text)?;
        let binding = Self::try_from(Wire {
            property: wire.property,
            history: wire.history,
            ending: wire.ending,
            back_to: wire.back_to,
            t: index(Index::T, wire.t)?,
            far: index(Index::Far, wire.far)?,
        })?;
        let mut input: Json = serde_json::from_str(text)?;
        let fields = input.as_object_mut().ok_or(Error::ExpectedObject)?;
        fields.entry("back_to").or_insert(Json::Null);
        check_wire(&input, &serde_json::to_value(&binding)?)?;
        Ok(binding)
    }

    fn compare(&self, other: &Self) -> Result<(), Error> {
        if self.0.property != other.0.property {
            return Err(Error::PropertyMismatch);
        }
        if self.0.history != other.0.history {
            return Err(Error::HistoryMismatch);
        }
        // Both bindings are prefixes without a back edge. Even at the same
        // endpoint, two triggers on either side of a stutter are distinct.
        if (self.0.t, self.0.far) != (other.0.t, other.0.far) {
            return Err(Error::IndicesMismatch);
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "fair_deadline_tests.rs"]
mod tests;
