//! A float in a text format: a number when it is finite, else `"NaN"`,
//! `"inf"` or `"-inf"`, which JSON has no number for. A binary format
//! keeps the float as it is.

use std::fmt;

use serde::de::{self, Visitor};
use serde::{Deserializer, Serializer};

#[allow(clippy::trivially_copy_pass_by_ref)]
pub fn serialize<S: Serializer>(x: &f64, s: S) -> Result<S::Ok, S::Error> {
    match *x {
        x if x.is_finite() || !s.is_human_readable() => s.serialize_f64(x),
        x if x.is_nan() => s.serialize_str("NaN"),
        x if x > 0.0 => s.serialize_str("inf"),
        _ => s.serialize_str("-inf"),
    }
}

pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<f64, D::Error> {
    // as `serialize` wrote it: a string only in a text format
    let text = d.is_human_readable();
    // CBOR permits any IEEE width for a Float, including the f16/f32 forms
    // our writer chooses when they represent the value exactly.
    d.deserialize_any(Float { text })
}

struct Float {
    text: bool,
}

impl<'de> Visitor<'de> for Float {
    type Value = f64;

    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("a number, \"NaN\", \"inf\" or \"-inf\"")
    }

    fn visit_f64<E: de::Error>(self, x: f64) -> Result<f64, E> {
        Ok(x)
    }

    #[allow(clippy::cast_precision_loss)]
    fn visit_i64<E: de::Error>(self, x: i64) -> Result<f64, E> {
        if !self.text {
            return Err(E::invalid_type(de::Unexpected::Signed(x), &self));
        }
        Ok(x as f64)
    }

    #[allow(clippy::cast_precision_loss)]
    fn visit_u64<E: de::Error>(self, x: u64) -> Result<f64, E> {
        if !self.text {
            return Err(E::invalid_type(de::Unexpected::Unsigned(x), &self));
        }
        Ok(x as f64)
    }

    fn visit_enum<A: de::EnumAccess<'de>>(self, data: A) -> Result<f64, A::Error> {
        #[cfg(feature = "cbor")]
        {
            use ciborium::tag::Captured;
            use serde::Deserialize;
            use serde::de::value::EnumAccessDeserializer;
            #[derive(Deserialize)]
            struct Number(#[serde(with = "crate::float")] f64);
            let Captured(_, Number(value)) =
                Captured::deserialize(EnumAccessDeserializer::new(data))?;
            Ok(value)
        }
        #[cfg(not(feature = "cbor"))]
        {
            let _ = data;
            Err(de::Error::invalid_type(de::Unexpected::Enum, &self))
        }
    }

    fn visit_str<E: de::Error>(self, x: &str) -> Result<f64, E> {
        if !self.text {
            return Err(E::invalid_type(de::Unexpected::Str(x), &self));
        }
        match x {
            "NaN" => Ok(f64::NAN),
            "inf" => Ok(f64::INFINITY),
            "-inf" => Ok(f64::NEG_INFINITY),
            _ => Err(E::invalid_value(de::Unexpected::Str(x), &self)),
        }
    }
}

/// Binary32 (`f32`) serialization matching [`crate::float`]: finite numbers
/// or binary CBOR keep IEEE 754 `f32`, while non-finite JSON values encode as
/// `"NaN"`, `"inf"` or `"-inf"`.
pub mod f32 {
    use std::fmt;
    use std::primitive::f32 as PrimF32;

    use serde::de::{self, Visitor};
    use serde::{Deserializer, Serializer};

    #[allow(clippy::trivially_copy_pass_by_ref)]
    pub fn serialize<S: Serializer>(x: &PrimF32, s: S) -> Result<S::Ok, S::Error> {
        match *x {
            x if x.is_finite() || !s.is_human_readable() => s.serialize_f32(x),
            x if x.is_nan() => s.serialize_str("NaN"),
            x if x > 0.0 => s.serialize_str("inf"),
            _ => s.serialize_str("-inf"),
        }
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<PrimF32, D::Error> {
        let text = d.is_human_readable();
        d.deserialize_any(Float32 { text })
    }

    struct Float32 {
        text: bool,
    }

    impl<'de> Visitor<'de> for Float32 {
        type Value = PrimF32;

        fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
            f.write_str("a 32-bit float, \"NaN\", \"inf\" or \"-inf\"")
        }

        fn visit_f32<E: de::Error>(self, x: PrimF32) -> Result<Self::Value, E> {
            Ok(x)
        }

        #[allow(
            clippy::cast_possible_truncation,
            reason = "f32 wire values round-trip exactly through JSON f64 and CBOR floats"
        )]
        fn visit_f64<E: de::Error>(self, x: f64) -> Result<Self::Value, E> {
            Ok(x as PrimF32)
        }

        #[allow(clippy::cast_precision_loss)]
        fn visit_i64<E: de::Error>(self, x: i64) -> Result<Self::Value, E> {
            if !self.text {
                return Err(E::invalid_type(de::Unexpected::Signed(x), &self));
            }
            Ok(x as PrimF32)
        }

        #[allow(clippy::cast_precision_loss)]
        fn visit_u64<E: de::Error>(self, x: u64) -> Result<Self::Value, E> {
            if !self.text {
                return Err(E::invalid_type(de::Unexpected::Unsigned(x), &self));
            }
            Ok(x as PrimF32)
        }

        fn visit_enum<A: de::EnumAccess<'de>>(self, data: A) -> Result<Self::Value, A::Error> {
            #[cfg(feature = "cbor")]
            {
                use ciborium::tag::Captured;
                use serde::Deserialize;
                use serde::de::value::EnumAccessDeserializer;
                #[derive(Deserialize)]
                struct Number(#[serde(with = "crate::float::f32")] PrimF32);
                let Captured(_, Number(value)) =
                    Captured::deserialize(EnumAccessDeserializer::new(data))?;
                Ok(value)
            }
            #[cfg(not(feature = "cbor"))]
            {
                let _ = data;
                Err(de::Error::invalid_type(de::Unexpected::Enum, &self))
            }
        }

        fn visit_str<E: de::Error>(self, x: &str) -> Result<Self::Value, E> {
            if !self.text {
                return Err(E::invalid_type(de::Unexpected::Str(x), &self));
            }
            match x {
                "NaN" => Ok(PrimF32::NAN),
                "inf" => Ok(PrimF32::INFINITY),
                "-inf" => Ok(PrimF32::NEG_INFINITY),
                _ => Err(E::invalid_value(de::Unexpected::Str(x), &self)),
            }
        }
    }
}

#[cfg(all(test, feature = "cbor"))]
mod tests {
    use cbor4ii::serde::from_slice;
    use serde::{Deserialize, Serialize};

    #[derive(Debug, Serialize, Deserialize)]
    struct Number(#[serde(with = "crate::float")] f64);

    #[test]
    fn binary_float_widths_and_tags_keep_their_existing_meaning() {
        for bytes in [
            vec![0xf9, 0x3e, 0x00],
            vec![0xfa, 0x3f, 0xc0, 0x00, 0x00],
            vec![0xfb, 0x3f, 0xf8, 0, 0, 0, 0, 0, 0],
            vec![0xd8, 42, 0xf9, 0x3e, 0x00],
        ] {
            let Number(value) = ciborium::from_reader(&bytes[..]).expect("CBOR Float");
            assert_eq!(value.to_bits(), 1.5f64.to_bits());
        }
        for bytes in [vec![1], vec![0x63, b'i', b'n', b'f']] {
            assert!(ciborium::from_reader::<Number, _>(&bytes[..]).is_err());
            assert!(from_slice::<Number>(&bytes).is_err());
        }
    }

    #[test]
    fn a_float_is_read_as_it_was_written() {
        for value in [
            0.0,
            -0.0,
            0.1,
            1e300,
            5e-324,
            f64::INFINITY,
            f64::NEG_INFINITY,
        ] {
            let bytes = crate::to_cbor(&Number(value));
            let Number(read) = crate::from_cbor_slice(&bytes).expect("a float");
            assert_eq!(read.to_bits(), value.to_bits(), "{value}");
        }
        let bytes = crate::to_cbor(&Number(f64::NAN));
        let Number(read) = crate::from_cbor_slice(&bytes).expect("a float");
        assert!(read.is_nan());
    }
}
