//! The ordinary fair-deadline witness. Binding checks the shape of the prefix.
//! Whether it starts legally and proves a miss needs the model and a joint continuation.

use serde::{Deserialize, Serialize};
use serde_json::{Value as Json, value::RawValue};
use spock_engine::{Ending, State};

/// Position of the effective properties setting and entry within that setting.
/// This occurrence only has meaning relative to a bound request and its source graph.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct PropertyOccurrence {
    pub(crate) position: usize,
    pub(crate) index: usize,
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

#[path = "fair_deadline_origin.rs"]
mod origin;

use spock_engine::{ErrorKind, Outcome, fair_deadline::Decision};
use std::process::ExitCode;

#[derive(Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum ResultKind {
    Ok,
    Property { name: String, witness: Binding },
    Unsupported { message: String },
    Invalid { message: String },
    Fault { message: String },
    Resource { message: String },
    Unverified,
}

#[derive(Serialize)]
struct Output<'a> {
    file: Option<&'a str>,
    model: Option<&'a str>,
    outcome: ResultKind,
}

fn violation(
    name: String,
    property: PropertyOccurrence,
    history: Vec<State>,
    t: usize,
    far: usize,
) -> Result<ResultKind, Error> {
    let witness = Binding::try_from(Wire {
        property,
        history,
        ending: Ending::Prefix,
        back_to: None,
        t,
        far,
    })?;
    let encoded = serde_json::to_string(&witness)?;
    witness.compare(&Binding::decode(&encoded)?)?;
    Ok(ResultKind::Property { name, witness })
}

pub(crate) fn load(
    source: &str,
    file: &str,
    model: &str,
) -> Result<(spock_ir::Program, PropertyOccurrence), String> {
    origin::load(source, file, model)
}

fn evaluate(spec: &str, selected: &str, options: &spock_engine::Options) -> ResultKind {
    let source = match std::fs::read_to_string(spec) {
        Ok(text) => text,
        Err(e) => return ResultKind::Invalid { message: e.to_string() },
    };
    let (program, property) = match load(&source, spec, selected) {
        Ok(pair) => pair,
        Err(message) => return ResultKind::Unsupported { message },
    };
    search(&program, property, options)
}

fn search(
    program: &spock_ir::Program,
    property: PropertyOccurrence,
    options: &spock_engine::Options,
) -> ResultKind {
    let Some(query) = program.model.properties.first() else {
        return ResultKind::Invalid { message: "missing deadline property".into() };
    };
    match spock_engine::fair_deadline::check(program, options) {
        Decision::Holds => ResultKind::Ok,
        Decision::Miss { history, t, far } => {
            match violation(query.name.clone(), property, history, t, far) {
                Ok(result) => result,
                Err(e) => {
                    ResultKind::Invalid { message: format!("invalid deadline witness {e:?}") }
                }
            }
        }
        Decision::Unverified => ResultKind::Unverified,
        Decision::Stopped(Outcome::Error { kind, message, .. }) => match kind {
            ErrorKind::Limit | ErrorKind::Budget => ResultKind::Resource { message },
            ErrorKind::Undefined => ResultKind::Fault { message },
            ErrorKind::EmptyInit => ResultKind::Invalid { message },
            ErrorKind::Fairness | ErrorKind::Internal => ResultKind::Unsupported { message },
        },
        Decision::Stopped(other) => ResultKind::Fault {
            message: format!("whole-graph prerequisite failed (exit {})", other.exit_code()),
        },
    }
}

fn compatible(args: &crate::CheckArgs) -> bool {
    #[cfg(feature = "experimental-source-certificate")]
    if args.experimental_source_certificate {
        return false;
    }
    #[cfg(feature = "experimental-certified-run")]
    if args.experimental_certified_run {
        return false;
    }
    #[cfg(feature = "experimental-diagnostics")]
    if args.suite.diagnostics || args.suite.diagnostics_json.is_some() {
        return false;
    }
    !(args.cloud.cloud
        || args.symbolic
        || args.gpu
        || !args.cover.is_empty()
        || args.arms
        || args.ir
        || args.ir_json.is_some()
        || args.certificate.is_some()
        || args.contract_feasibility
        || args.suite.filter.is_some()
        || args.suite.root.is_some()
        || args.coi
        || args.por
        || args.reduce
        || args.suite.cache_dir.is_some()
        || args.suite.quiet
        || args.experimental_fair_past)
}

pub(crate) fn run(args: &crate::CheckArgs) -> ExitCode {
    let suite = &args.suite;
    let file = match suite.paths.as_slice() {
        [file] => file.to_str(),
        _ => None,
    };
    let model = suite.model.as_deref();
    let outcome = match (file, model) {
        (Some(path), Some(selected)) if compatible(args) => {
            let defaults = match crate::config::load(&args.config) {
                Ok(settings) => settings,
                Err(e) => {
                    eprintln!("{e}");
                    return ExitCode::from(crate::SPEC_ERROR);
                }
            };
            let memory = match crate::check_memory_limit(args.max_memory.as_deref(), suite.json) {
                Ok(limit) => limit,
                Err(exit) => return exit,
            };
            let options =
                args.whole_model_options(args.max_distinct.or(defaults.max_distinct), memory);
            evaluate(path, selected, &options)
        }
        _ => ResultKind::Unsupported {
            message: "experimental fair deadline requires one local file, --model and exact search"
                .into(),
        },
    };
    match render(file, model, outcome, suite.json) {
        Ok((code, line)) => {
            println!("{line}");
            ExitCode::from(code)
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(crate::SPEC_ERROR)
        }
    }
}

#[cfg(feature = "experimental-source-certificate")]
pub(crate) fn observe(
    file: &str,
    model: &str,
    program: &spock_ir::Program,
    property: PropertyOccurrence,
    options: &spock_engine::Options,
) -> serde_json::Result<(u8, String)> {
    render(Some(file), Some(model), search(program, property, options), true)
}

fn render(
    file: Option<&str>,
    model: Option<&str>,
    outcome: ResultKind,
    compact: bool,
) -> serde_json::Result<(u8, String)> {
    let code = match outcome {
        ResultKind::Ok => 0,
        ResultKind::Property { .. } => 1,
        ResultKind::Resource { .. } => spock_engine::report::BUDGET_STOP as u8,
        _ => crate::SPEC_ERROR,
    };
    // A private record keeps indices in the same object as the bound history.
    // Even plain output includes the complete witness on a violation.
    let output = Output { file, model, outcome };
    let encoded = if compact {
        serde_json::to_string(&output)
    } else {
        serde_json::to_string_pretty(&output)
    };
    Ok((code, encoded?))
}

#[cfg(test)]
#[path = "fair_deadline_tests.rs"]
mod tests;
