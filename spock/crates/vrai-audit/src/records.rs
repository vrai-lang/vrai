//! The newline-delimited wire format of formal/SpecFreeze.lean.
//! Theorem records contain only the type and a marker. No proof can be
//! recovered from a record, even if the extractor also wrote an audit file.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::de::{Error, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::value::RawValue;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Component {
    Text(String),
    Number(u64),
}

pub type Name = Vec<Component>;

// Lean writes nullary constructors as strings and all others as positional
// arrays. Dispatch once on the tag, retaining the JSON reader's nesting limit
// for recursive levels and rejecting both short and overlong rows.
macro_rules! wire_enum {
    ($name:ident {
        $( $unit:ident = $label:literal ),* ;
        $($case:ident($($arg:ident: $ty:ty),+) = $tag:literal,)*
    }) => {
        #[derive(Debug, PartialEq, Eq)]
        pub enum $name {
            $($unit,)*
            $($case($($ty),+),)*
        }

        impl Serialize for $name {
            fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
                match self {
                    $(Self::$unit => s.serialize_str($label),)*
                    $(Self::$case($($arg),+) => ($tag, $($arg),+).serialize(s),)*
                }
            }
        }

        impl<'de> Deserialize<'de> for $name {
            fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
                struct Row;
                impl<'de> Visitor<'de> for Row {
                    type Value = $name;

                    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                        f.write_str(stringify!($name))
                    }

                    fn visit_str<E: Error>(self, tag: &str) -> Result<Self::Value, E> {
                        $(if tag == $label { return Ok($name::$unit); })*
                        Err(E::custom(format!("invalid {} marker {tag:?}", stringify!($name))))
                    }

                    fn visit_seq<A: SeqAccess<'de>>(self, mut row: A) -> Result<Self::Value, A::Error> {
                        let tag: String = row.next_element()?
                            .ok_or_else(|| A::Error::custom("missing tag"))?;
                        $(if tag == $tag {
                            return Ok($name::$case($(
                                row.next_element::<$ty>()?.ok_or_else(|| A::Error::custom(
                                    concat!($tag, " missing ", stringify!($arg))
                                ))?
                            ),+));
                        })*
                        Err(A::Error::custom(format!("invalid {} tag {tag:?}", stringify!($name))))
                    }
                }
                d.deserialize_any(Row)
            }
        }
    };
}

wire_enum!(Level {
    Zero = "zero";
    Succ(level: Box<Level>) = "succ",
    Max(left: Box<Level>, right: Box<Level>) = "max",
    IMax(left: Box<Level>, right: Box<Level>) = "imax",
    Param(name: Name) = "param",
    MVar(name: Name) = "mvar",
});

wire_enum!(Binder {
    Default = "Lean.BinderInfo.default",
    Implicit = "Lean.BinderInfo.implicit",
    StrictImplicit = "Lean.BinderInfo.strictImplicit",
    InstImplicit = "Lean.BinderInfo.instImplicit";
});

// A Lean Nat literal can exceed u64. Never round it through a JSON float.
#[derive(Debug, Serialize)]
pub struct Literal(Box<RawValue>);

impl<'de> Deserialize<'de> for Literal {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let raw = Box::<RawValue>::deserialize(d)?;
        if !raw.get().bytes().all(|b| b.is_ascii_digit()) {
            return Err(D::Error::custom("expected a natural literal"));
        }
        Ok(Self(raw))
    }
}

impl PartialEq for Literal {
    fn eq(&self, other: &Self) -> bool {
        self.0.get() == other.0.get()
    }
}

impl Eq for Literal {}

wire_enum!(Node { ;
    Bound(index: usize) = "bound",
    Free(name: Name) = "free",
    Meta(name: Name) = "meta",
    Sort(level: Level) = "sort",
    Const(name: Name, levels: Vec<Level>) = "const",
    App(function: usize, argument: usize) = "app",
    Lam(name: Name, binder: Binder, domain: usize, body: usize) = "lam",
    Forall(name: Name, binder: Binder, domain: usize, body: usize) = "forall",
    Let(name: Name, non_dep: bool, ty: usize, value: usize, body: usize) = "let",
    Nat(value: Literal) = "nat",
    Str(value: String) = "str",
    Proj(name: Name, index: usize, body: usize) = "proj",
});

pub type Term = Vec<Node>;

wire_enum!(Safety {
    Safe = "Lean.DefinitionSafety.safe",
    Unsafe = "Lean.DefinitionSafety.unsafe",
    Partial = "Lean.DefinitionSafety.partial";
});

wire_enum!(Quot {
    Type = "type", Ctor = "ctor", Lift = "lift", Ind = "ind";
});

pub type Rule = (Name, usize, Term);

wire_enum!(Payload {
    Theorem = "theorem",
    Axiom = "axiom";
    Definition(safety: Safety, value: Term) = "definition",
    Opaque(value: Term) = "opaque",
    Quot(kind: Quot) = "quot",
    Inductive(all: Vec<Name>, ctors: Vec<Name>, params: usize, indices: usize,
              nested: usize, recursive: bool, reflexive: bool) = "inductive",
    Constructor(induct: Name, index: usize, params: usize, fields: usize) = "constructor",
    Recursor(all: Vec<Name>, params: usize, indices: usize, motives: usize,
             minors: usize, k: bool, rules: Vec<Rule>) = "recursor",
});

pub type Import = (Name, bool, bool, bool);
pub type ModuleRow = (Name, bool, Vec<Import>, Vec<Name>);
pub type DeclarationRow = (Name, Name, Vec<Name>, bool, Term, Payload);

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Declaration {
    pub module: Name,
    pub levels: Vec<Name>,
    pub is_unsafe: bool,
    pub ty: Term,
    pub payload: Payload,
    pub dependencies: BTreeSet<Name>,
}

fn add_term<'a>(term: &'a Term, deps: &mut BTreeSet<&'a Name>) -> Result<(), String> {
    let mut used = vec![false; term.len()];
    for (i, node) in term.iter().enumerate() {
        let mut child = |index: usize| -> Result<(), String> {
            let Some(slot) = used.get_mut(index).filter(|_| index < i) else {
                return Err(format!("invalid child {index} at node {i}"));
            };
            *slot = true;
            Ok(())
        };
        match node {
            Node::App(a, b) | Node::Lam(_, _, a, b) | Node::Forall(_, _, a, b) => {
                child(*a)?;
                child(*b)?;
            }
            Node::Let(_, _, a, b, c) => {
                child(*a)?;
                child(*b)?;
                child(*c)?;
            }
            Node::Proj(name, _, body) => {
                child(*body)?;
                deps.insert(name);
            }
            Node::Const(name, _) => {
                deps.insert(name);
            }
            _ => {}
        }
    }
    if used.pop().is_none() || used.contains(&false) {
        return Err("empty or disconnected term".into());
    }
    Ok(())
}

fn dependencies(ty: &Term, payload: &Payload) -> Result<BTreeSet<Name>, String> {
    let mut deps = BTreeSet::new();
    add_term(ty, &mut deps)?;
    match payload {
        Payload::Definition(_, body) | Payload::Opaque(body) => add_term(body, &mut deps)?,
        Payload::Inductive(all, ctors, ..) => deps.extend(all.iter().chain(ctors)),
        Payload::Constructor(induct, ..) => {
            deps.insert(induct);
        }
        Payload::Recursor(all, _, _, _, _, _, rules) => {
            deps.extend(all.iter());
            for (ctor, _, rhs) in rules {
                deps.insert(ctor);
                add_term(rhs, &mut deps)?;
            }
        }
        _ => {}
    }
    Ok(deps.into_iter().cloned().collect())
}

#[derive(Debug)]
pub struct Records {
    pub(crate) version: [u32; 3],
    pub(crate) modules: BTreeMap<Name, ModuleRow>,
    pub(crate) declarations: BTreeMap<Name, Declaration>,
}

impl Records {
    pub fn module_count(&self) -> usize {
        self.modules.len()
    }

    pub fn declaration_count(&self) -> usize {
        self.declarations.len()
    }

    pub fn parse(input: &str) -> Result<Self, String> {
        if !input.ends_with('\n') {
            return Err("truncated records".into());
        }
        if input.contains('\r') {
            return Err("expected LF record separators".into());
        }
        let mut lines = input.lines();
        let header = lines.next().ok_or("missing Lean version")?;
        let mut parts = header.split('.');
        let mut version = [0; 3];
        for part in &mut version {
            *part = parts.next().and_then(|s| s.parse().ok()).ok_or("invalid Lean version")?;
        }
        let [major, minor, patch] = version;
        if header != format!("{major}.{minor}.{patch}") {
            return Err("invalid Lean release version".into());
        }
        let mut records = Self { version, modules: BTreeMap::new(), declarations: BTreeMap::new() };
        for (i, line) in lines.enumerate() {
            records.insert(line).map_err(|e| format!("line {}: {e}", i + 2))?;
        }
        if records.modules.is_empty() {
            return Err("missing module records".into());
        }
        Ok(records)
    }

    fn insert(&mut self, line: &str) -> Result<(), String> {
        // After the first declaration only six-field rows are legal.
        // Decode those directly, avoiding a second scan of large term DAGs.
        if self.declarations.is_empty() {
            let fields: Vec<&RawValue> = serde_json::from_str(line).map_err(|e| e.to_string())?;
            if fields.len() == 4 {
                let row: ModuleRow = serde_json::from_str(line).map_err(|e| e.to_string())?;
                let name = row.0.clone();
                if name.is_empty() || self.modules.insert(name.clone(), row).is_some() {
                    return Err(format!("empty or duplicate module {name:?}"));
                }
                return Ok(());
            }
        }
        let (module, name, levels, is_unsafe, ty, payload): DeclarationRow =
            serde_json::from_str(line).map_err(|e| e.to_string())?;
        if !self.modules.contains_key(&module) {
            return Err(format!("unknown module {module:?}"));
        }
        if name.is_empty() || self.declarations.contains_key(&name) {
            return Err(format!("empty or duplicate declaration {name:?}"));
        }
        let dependencies = dependencies(&ty, &payload)?;
        self.declarations
            .insert(name, Declaration { module, levels, is_unsafe, ty, payload, dependencies });
        Ok(())
    }
}
