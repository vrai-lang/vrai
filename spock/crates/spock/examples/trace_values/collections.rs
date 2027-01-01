//! Type-directed inverse of NativeMain.stateJson (NativeMain.lean:157-161).
//! Collection order is checked on the wire, before any engine normalization.
use std::cmp::Ordering;

use serde::Deserialize;
use serde_json::value::RawValue;
use spock_ir::{Program, Ty, Type, TypeDefKind, Value, bitvec::BitVec};

#[derive(Clone, Copy)]
pub struct Limits {
    /// Count V nodes along a path, including map pair constructors.
    pub depth: usize,
    /// Bound this input including whitespace. The caller also bounds the reply.
    pub bytes: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    TooLarge,
    TooDeep,
    InvalidJson,
    ExtraData,
    ElementType,
    UnsupportedType,
    MachineInteger,
    MachineIntegerRange,
    UnicodeScalar,
    FloatKey,
    WrongTag,
    MissingArgument,
    UnknownAtom,
    InvalidRational,
    DuplicateElement,
    SetOrder,
    DuplicateKey,
    ConflictingKey,
    MapOrder,
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MachineInteger => f.write_str("invalid trace value (machine integer)"),
            Self::MachineIntegerRange => f.write_str("invalid trace value (machine integer range)"),
            _ => write!(f, "invalid trace value ({self:?})"),
        }
    }
}

impl std::error::Error for Refusal {}

// V11Value.lean:43-59. Variant order is significant. Constructor arguments
// use cmpAll (lexicographic); lists compare length BEFORE their contents.
// k is canonical unsigned decimal, so (digits, text) is exact even for
// V11Core.ratTag, which need not fit into a machine integer.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Wire<'a> {
    Bool(bool),
    Int(i128),
    Con((usize, &'a str), Vec<Self>),
    List(usize, Vec<Self>),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Constructor<'a> {
    #[serde(borrow)]
    k: &'a RawValue,
    #[serde(borrow)]
    a: Vec<&'a RawValue>,
}

impl<'a> Constructor<'a> {
    fn read(raw: &'a RawValue) -> Result<Self, Refusal> {
        // serde can also deserialize a struct from a positional array.
        if !raw.get().starts_with('{') {
            return Err(Refusal::ElementType);
        }
        let c: Self = serde_json::from_str(raw.get()).map_err(|_| Refusal::ElementType)?;
        if !c.k.get().bytes().all(|b| b.is_ascii_digit()) {
            return Err(Refusal::WrongTag);
        }
        Ok(c)
    }

    fn zero(&self) -> Result<(), Refusal> {
        if self.k.get() != "0" {
            return Err(Refusal::WrongTag);
        }
        Ok(())
    }

    fn arity(&self, n: usize) -> Result<(), Refusal> {
        match self.a.len().cmp(&n) {
            Ordering::Equal => Ok(()),
            Ordering::Less => Err(Refusal::MissingArgument),
            Ordering::Greater => Err(Refusal::ExtraData),
        }
    }

    fn wire(&self, args: Vec<Wire<'a>>) -> Wire<'a> {
        let k = self.k.get();
        Wire::Con((k.len(), k), args)
    }
}

type Decoded<'a> = Result<(Value, Wire<'a>), Refusal>;
type RationalLeaf<'f> = dyn Fn(&RawValue) -> anyhow::Result<Value> + 'f;

// V11Core.ratTag = 2^189 + floor(n * 2^126 / d). Start with the
// Euclidean integer part, then shift in 126 fractional bits. Two
// base-10^30 limbs suffice for the entire nonnegative 190-bit tag.
fn rational_tag(r: spock_ir::Rational) -> String {
    const BASE: i128 = 10i128.pow(30);
    let (n, d) = (i128::from(r.num()), i128::from(r.den()));
    let mut rem = n.rem_euclid(d);
    let (mut high, mut low) = (0i128, (1i128 << 63) + n.div_euclid(d));
    for _ in 0..126 {
        rem *= 2;
        low = low * 2 + rem / d;
        rem %= d;
        high = high * 2 + low / BASE;
        low %= BASE;
    }
    if high == 0 { low.to_string() } else { format!("{high}{low:030}") }
}

/// Validate the exact decimal constructor token, even when wider than u64.
pub fn rational(raw: &RawValue) -> anyhow::Result<Value> {
    let c = Constructor::read(raw)?;
    let [a, b] = c.a.as_slice() else { anyhow::bail!("rational arity") };
    let (n, d) = (integer(a)?, integer(b)?);
    let r = spock_ir::Rational::new(n.into(), d.into())
        .ok_or_else(|| anyhow::anyhow!("invalid rational"))?;
    anyhow::ensure!((r.num(), r.den()) == (n, d), "noncanonical rational");
    anyhow::ensure!(c.k.get() == rational_tag(r), "wrong rational tag");
    Ok(Value::Rational(r))
}

/// V11FloatCodec.ofKey inverts the signed total-order key. Never pass
/// through host floating point, mask excess bits or normalize a forged NaN.
fn float(ty: spock_ir::float::FloatType, raw: &RawValue) -> Decoded<'static> {
    let key = integer(raw)?;
    let sign = 1u64 << (ty.bits() - 1);
    let magnitude = if key < 0 { key.unsigned_abs() - 1 } else { key.unsigned_abs() };
    if magnitude >= sign {
        return Err(Refusal::FloatKey);
    }
    let bits = if key < 0 { sign | magnitude } else { magnitude };
    let value = spock_ir::float::FloatVal::from_bits(ty, bits);
    if value.bits != bits {
        return Err(Refusal::FloatKey);
    }
    Ok((Value::Float(value), Wire::Int(key.into())))
}

fn scalar(raw: &RawValue) -> Result<char, Refusal> {
    let code = u32::try_from(integer(raw)?).map_err(|_| Refusal::UnicodeScalar)?;
    char::from_u32(code).ok_or(Refusal::UnicodeScalar)
}

// V11Core.V.ofString constructs tag zero with one integer per scalar.
// In particular strings sort lexicographically, not by list length.
fn text(raw: &RawValue, child: usize) -> Decoded<'_> {
    let c = Constructor::read(raw)?;
    c.zero()?;
    let mut s = String::new();
    let mut keys = Vec::new();
    for a in &c.a {
        descend(child)?;
        let ch = scalar(a)?;
        s.push(ch);
        keys.push(Wire::Int(u32::from(ch).into()));
    }
    Ok((Value::String(s), c.wire(keys)))
}

/// No type inference, sorting, truncation or recovery from a rejected leaf.
pub fn decode(
    p: &Program,
    ty: Ty,
    raw: &str,
    limits: Limits,
    rational: &RationalLeaf<'_>,
) -> Result<Value, Refusal> {
    // compiled_source.rs REPLY and CheckBytes.lean Wire.maxDepth are hard
    // ceilings even if an untrusted request specifies larger budgets.
    if raw.len() > limits.bytes.min(16 << 20) {
        return Err(Refusal::TooLarge);
    }
    let mut json = serde_json::Deserializer::from_str(raw);
    let root = <&RawValue>::deserialize(&mut json).map_err(|_| Refusal::InvalidJson)?;
    json.end().map_err(|_| Refusal::ExtraData)?;
    let reader = Reader { p, rational };
    reader.value(ty, root, limits.depth.min(128)).map(|(v, _)| v)
}

struct Reader<'p> {
    p: &'p Program,
    rational: &'p RationalLeaf<'p>,
}

fn descend(depth: usize) -> Result<usize, Refusal> {
    depth.checked_sub(1).ok_or(Refusal::TooDeep)
}

fn integer(raw: &RawValue) -> Result<i64, Refusal> {
    serde_json::from_str(raw.get()).map_err(|_| Refusal::ElementType)
}

fn list(raw: &RawValue) -> Result<Vec<&RawValue>, Refusal> {
    serde_json::from_str(raw.get()).map_err(|_| Refusal::ElementType)
}

impl Reader<'_> {
    fn value<'a>(&self, ty: Ty, raw: &'a RawValue, depth: usize) -> Decoded<'a> {
        let child = descend(depth)?;
        let kind = self.p.tys.get(ty.index()).ok_or(Refusal::UnsupportedType)?;
        match kind {
            Type::Bool => {
                let b = serde_json::from_str(raw.get()).map_err(|_| Refusal::ElementType)?;
                Ok((Value::Bool(b), Wire::Bool(b)))
            }
            Type::Int | Type::Nat | Type::Range { .. } => {
                // Range bounds are checked on reached states, including violations.
                let i = integer(raw)?;
                if i < 0 && matches!(kind, Type::Nat) {
                    return Err(Refusal::ElementType);
                }
                Ok((Value::Int(i), Wire::Int(i.into())))
            }
            Type::BitVec(ty) => {
                // V11 writes the mathematical integer. Keep the exact token
                // through u64::MAX and compare signed keys by value, not bits.
                let token = raw.get();
                if token.len() > 20 || token == "-0" {
                    return Err(Refusal::MachineInteger);
                }
                let n = token.parse::<i128>().map_err(|_| Refusal::MachineInteger)?;
                let v = BitVec::from_int(*ty, n).map_err(|_| Refusal::MachineIntegerRange)?;
                Ok((Value::BitVec(v), Wire::Int(n)))
            }
            Type::Rational => {
                let c = Constructor::read(raw)?;
                c.arity(2)?;
                descend(child)?;
                let args =
                    c.a.iter()
                        .map(|a| integer(a).map(i128::from).map(Wire::Int))
                        .collect::<Result<_, _>>()?;
                let v = (self.rational)(raw).map_err(|_| Refusal::InvalidRational)?;
                if !matches!(v, Value::Rational(_)) {
                    return Err(Refusal::InvalidRational);
                }
                Ok((v, c.wire(args)))
            }
            Type::Set(t) | Type::Seq(t) => {
                let set = matches!(kind, Type::Set(_));
                let mut values = Vec::new();
                let mut keys = Vec::new();
                for x in list(raw)? {
                    let (v, w) = self.value(*t, x, child)?;
                    if set && let Some(prev) = keys.last() {
                        match w.cmp(prev) {
                            Ordering::Equal => return Err(Refusal::DuplicateElement),
                            Ordering::Less => return Err(Refusal::SetOrder),
                            Ordering::Greater => {}
                        }
                    }
                    keys.push(w);
                    values.push(v);
                }
                let v = if set { Value::Set(values) } else { Value::Seq(values) };
                Ok((v, Wire::List(keys.len(), keys)))
            }
            Type::Map(k, v) => self.map(*k, *v, raw, child),
            Type::Tuple(ts) => {
                let c = Constructor::read(raw)?;
                c.zero()?;
                let (vs, ws) = self.args(&c, ts.iter().copied(), child)?;
                Ok((Value::Tuple(vs), c.wire(ws)))
            }
            Type::Def(id) => {
                let def = self.p.types.get(id.index()).ok_or(Refusal::UnsupportedType)?;
                let c = Constructor::read(raw)?;
                match &def.kind {
                    TypeDefKind::Atoms(names) => {
                        c.arity(0)?;
                        let i: u32 = c.k.get().parse().map_err(|_| Refusal::UnknownAtom)?;
                        names.get(i as usize).ok_or(Refusal::UnknownAtom)?;
                        Ok((Value::Atom(*id, i), c.wire(vec![])))
                    }
                    TypeDefKind::Struct(fs) => {
                        c.zero()?;
                        let (vs, ws) = self.args(&c, fs.iter().map(|f| f.ty), child)?;
                        Ok((Value::Struct(*id, vs), c.wire(ws)))
                    }
                    // lower.rs:2307-2354 gives None/Some and Ok/Err their
                    // actual indices and payload types, including nullary None.
                    TypeDefKind::Variant(ctors) => {
                        let i: u32 = c.k.get().parse().map_err(|_| Refusal::WrongTag)?;
                        let ctor = ctors.get(i as usize).ok_or(Refusal::WrongTag)?;
                        let (vs, ws) = self.args(&c, ctor.fields.iter().map(|f| f.ty), child)?;
                        Ok((Value::Ctor(*id, i, vs), c.wire(ws)))
                    }
                    TypeDefKind::Abstract => Err(Refusal::UnsupportedType),
                }
            }
            Type::Float(ty) => float(*ty, raw),
            Type::Char => {
                let ch = scalar(raw)?;
                Ok((Value::Char(ch), Wire::Int(u32::from(ch).into())))
            }
            Type::String => text(raw, child),
        }
    }

    fn args<'a>(
        &self,
        c: &Constructor<'a>,
        ts: impl ExactSizeIterator<Item = Ty>,
        depth: usize,
    ) -> Result<(Vec<Value>, Vec<Wire<'a>>), Refusal> {
        c.arity(ts.len())?;
        // Keep the recursive call out of iterator adapter frames at depth 128.
        let mut values = Vec::with_capacity(ts.len());
        let mut keys = Vec::with_capacity(ts.len());
        for (a, t) in c.a.iter().zip(ts) {
            let (v, w) = self.value(t, a, depth)?;
            values.push(v);
            keys.push(w);
        }
        Ok((values, keys))
    }

    fn map<'a>(&self, k: Ty, v: Ty, raw: &'a RawValue, depth: usize) -> Decoded<'a> {
        let mut entries = Vec::new();
        let mut pairs = Vec::new();
        for pair in list(raw)? {
            let child = descend(depth)?;
            let c = Constructor::read(pair)?;
            c.zero()?;
            let [key, value] = c.a.as_slice() else {
                return Err(if c.a.len() < 2 {
                    Refusal::MissingArgument
                } else {
                    Refusal::ExtraData
                });
            };
            let (key, kw) = self.value(k, key, child)?;
            let (value, vw) = self.value(v, value, child)?;
            // Check just the key here. For comparison of whole maps in
            // outer collections, retain both fields of every V11 pair.
            if let Some(Wire::Con(_, args)) = pairs.last()
                && let [prev, old] = args.as_slice()
            {
                match kw.cmp(prev) {
                    Ordering::Less => return Err(Refusal::MapOrder),
                    Ordering::Equal if *old == vw => return Err(Refusal::DuplicateKey),
                    Ordering::Equal => return Err(Refusal::ConflictingKey),
                    Ordering::Greater => {}
                }
            }
            entries.push((key, value));
            pairs.push(c.wire(vec![kw, vw]));
        }
        Ok((Value::Map(entries), Wire::List(pairs.len(), pairs)))
    }
}
