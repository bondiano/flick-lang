//! Compact binary encoding for internal `flick-plugin-sql` state and
//! published table schemas (`collect` → `publish` / `expand` / `check` / IDE).
//! Avoids pulling `serde_json` visitors into the browser compiler WASM.

use flick_plugin::Span;

#[derive(Default)]
pub struct Writer {
    buf: Vec<u8>,
}

impl Writer {
    pub fn into_bytes(self) -> Vec<u8> {
        self.buf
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

impl<'a> Reader<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self { rest: bytes }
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
