//! Compact zero-free binary encoding for internal `flick-plugin-sql` state and
//! published table schemas (`collect` → `publish` / `expand` / `check` / IDE).
//!
//! Uses COBS framing so the encoded bytes never contain `0x00` — required by
//! `flick_core::plugin::first_party::split`, which delimits first-party plugin
//! states on `0x00` — while avoiding pulling `serde_json` into the browser
//! compiler WASM.

use flick_plugin::Span;

#[derive(Default)]
pub struct Writer {
    buf: Vec<u8>,
}

impl Writer {
    pub fn into_bytes(self) -> Vec<u8> {
        cobs_encode(&self.buf)
    }

    pub fn bool(&mut self, v: bool) {
        self.buf.push(u8::from(v));
    }

    pub fn u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub fn i32(&mut self, v: i32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub fn span(&mut self, s: Span) {
        self.u32(s.start);
        self.u32(s.end);
    }

    pub fn str(&mut self, s: &str) {
        let len = u32::try_from(s.len()).expect("string shorter than 4 GiB");
        self.u32(len);
        self.buf.extend_from_slice(s.as_bytes());
    }

    pub fn slice<T>(&mut self, items: &[T], mut f: impl FnMut(&mut Self, &T)) {
        let len = u32::try_from(items.len()).expect("slice shorter than 4 GiB");
        self.u32(len);
        for item in items {
            f(self, item);
        }
    }
}

pub struct Reader<'a> {
    rest: &'a [u8],
}

impl Reader<'_> {
    pub fn decode<T>(bytes: &[u8], f: impl FnOnce(&mut Reader<'_>) -> Option<T>) -> Option<T> {
        let raw = cobs_decode(bytes)?;
        let mut r = Reader { rest: &raw };
        let value = f(&mut r)?;
        r.rest.is_empty().then_some(value)
    }

    pub fn bool(&mut self) -> Option<bool> {
        let (&b, tail) = self.rest.split_first()?;
        self.rest = tail;
        match b {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    pub fn u32(&mut self) -> Option<u32> {
        let (head, tail) = self.rest.split_at_checked(4)?;
        self.rest = tail;
        Some(u32::from_le_bytes([head[0], head[1], head[2], head[3]]))
    }

    pub fn i32(&mut self) -> Option<i32> {
        let (head, tail) = self.rest.split_at_checked(4)?;
        self.rest = tail;
        Some(i32::from_le_bytes([head[0], head[1], head[2], head[3]]))
    }

    pub fn span(&mut self) -> Option<Span> {
        Some(Span {
            start: self.u32()?,
            end: self.u32()?,
        })
    }

    pub fn string(&mut self) -> Option<String> {
        let len = usize::try_from(self.u32()?).ok()?;
        let (head, tail) = self.rest.split_at_checked(len)?;
        self.rest = tail;
        String::from_utf8(head.to_vec()).ok()
    }

    pub fn vec<T>(&mut self, mut f: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let len = usize::try_from(self.u32()?).ok()?;
        let mut out = Vec::with_capacity(len.min(64));
        for _ in 0..len {
            out.push(f(self)?);
        }
        Some(out)
    }
}

fn cobs_encode(src: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(src.len() + src.len() / 254 + 2);
    let mut code_idx = 0;
    out.push(0);
    let mut code = 1u8;
    for &b in src {
        if b == 0 {
            out[code_idx] = code;
            code_idx = out.len();
            out.push(0);
            code = 1;
        } else {
            out.push(b);
            code += 1;
            if code == 0xFF {
                out[code_idx] = code;
                code_idx = out.len();
                out.push(0);
                code = 1;
            }
        }
    }
    out[code_idx] = code;
    out
}

fn cobs_decode(src: &[u8]) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(src.len());
    let mut i = 0;
    while i < src.len() {
        let code = *src.get(i)?;
        if code == 0 {
            return None;
        }
        i += 1;
        let count = usize::from(code - 1);
        let chunk = src.get(i..i + count)?;
        if chunk.contains(&0) {
            return None;
        }
        out.extend_from_slice(chunk);
        i += count;
        if code < 0xFF && i < src.len() {
            out.push(0);
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cobs_round_trips_and_never_emits_zero_bytes() {
        let long_nonzero = vec![0x42u8; 254];
        let long_nonzero_zero = [vec![0x42u8; 254], vec![0]].concat();
        let long_512: Vec<u8> = (0..=u8::MAX).chain(0..=u8::MAX).collect();
        for case in [
            &[][..],
            &[0],
            &[0, 0, 0],
            &[1, 2, 0, 3],
            &[0, 1, 2, 0],
            &long_nonzero,
            &long_nonzero_zero,
            &long_512,
        ] {
            let encoded = cobs_encode(case);
            assert!(
                !encoded.contains(&0),
                "encoded contained zero byte for len {}",
                case.len()
            );
            assert_eq!(cobs_decode(&encoded).as_deref(), Some(case));
        }
    }
}
