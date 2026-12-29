/// A model's IEEE-754 float, as the trace writes one: a JSON number when finite, or
/// `"NaN"`, `"Infinity"`, `"-Infinity"`. Ordered by IEEE total order (with all NaNs equal)
/// so generated structs, sets, and maps implement `Eq`, `Ord`, and `Hash`.
#[derive(Clone, Copy, Debug, Default)]
pub struct SpockFloat(pub f64);

impl SpockFloat {
    fn canonical_bits(self) -> u64 {
        if self.0.is_nan() { f64::NAN.to_bits() } else { self.0.to_bits() }
    }
}

impl PartialEq for SpockFloat {
    fn eq(&self, other: &Self) -> bool {
        self.canonical_bits() == other.canonical_bits()
    }
}

impl Eq for SpockFloat {}

impl PartialOrd for SpockFloat {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SpockFloat {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        f64::from_bits(self.canonical_bits()).total_cmp(&f64::from_bits(other.canonical_bits()))
    }
}

impl std::hash::Hash for SpockFloat {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.canonical_bits().hash(state);
    }
}

impl From<f64> for SpockFloat {
    fn from(v: f64) -> Self {
        Self(v)
    }
}

impl From<SpockFloat> for f64 {
    fn from(v: SpockFloat) -> Self {
        v.0
    }
}

impl Serialize for SpockFloat {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        if self.0.is_nan() {
            s.serialize_str("NaN")
        } else if self.0.is_infinite() {
            s.serialize_str(if self.0.is_sign_negative() { "-Infinity" } else { "Infinity" })
        } else {
            s.serialize_f64(self.0)
        }
    }
}

impl<'de> Deserialize<'de> for SpockFloat {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct Visitor;
        impl<'de> serde::de::Visitor<'de> for Visitor {
            type Value = SpockFloat;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a float or \"NaN\", \"Infinity\", \"-Infinity\"")
            }
            fn visit_f64<E>(self, v: f64) -> Result<SpockFloat, E> {
                Ok(SpockFloat(v))
            }
            fn visit_i64<E>(self, v: i64) -> Result<SpockFloat, E> {
                Ok(SpockFloat(v as f64))
            }
            fn visit_u64<E>(self, v: u64) -> Result<SpockFloat, E> {
                Ok(SpockFloat(v as f64))
            }
            fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<SpockFloat, E> {
                match v {
                    "NaN" => Ok(SpockFloat(f64::NAN)),
                    "Infinity" => Ok(SpockFloat(f64::INFINITY)),
                    "-Infinity" => Ok(SpockFloat(f64::NEG_INFINITY)),
                    other => Err(E::custom(format!("unexpected float string {other:?}"))),
                }
            }
        }
        d.deserialize_any(Visitor)
    }
}
