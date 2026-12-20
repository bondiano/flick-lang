// Solving an `Errors e` projection against the error type it meets.

impl Checker<'_> {
    /// `Errors e` against a single error type or `Never`, with `e` unknown:
    /// `e` becomes the singleton row of that error, or the empty row.
    fn unify_errors(&mut self, projection: &Type, other: &Type) -> Option<Unified> {
        let (head, args) = projection.spine();
        let [row] = args[..] else { return None };
        if !head.is_lang(Lang::Errors) {
            return None;
        }
        let norm = self.store.normalize(row);
        let [tail] = &norm.tails[..] else {
            return None;
        };
        tail.inference_meta_root()?;
        if matches!(other, Type::Meta(_) | Type::Error) {
            return None;
        }
        if let [(label, entry)] = &norm.entries[..] {
            if self.error_label(other).as_ref() == Some(label) {
                return Some(
                    self.bind_inference(tail, &Type::empty_row())
                        .and_then(|()| self.unify(entry, other)),
                );
            }
            return None;
        }
        if !norm.entries.is_empty() {
            return None;
        }
        if other.is_lang(Lang::Never) {
            return Some(self.bind_inference(tail, &Type::empty_row()));
        }
        Some(match self.error_label(other) {
            Some(label) => {
                self.bind_inference(tail, &Type::Row(Row::closed(vec![(label, other.clone())])))
            }
            None => Err(Mismatch::Types(projection.clone(), other.clone())),
        })
    }
}
