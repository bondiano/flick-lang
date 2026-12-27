use super::HeapWords;

fn numbered(len: usize) -> HeapWords {
    HeapWords::from_vec((0..len as u64).collect())
}

/// Resizing grows with `value`, shrinks by dropping the tail, and a later grow
/// fills with the new value rather than what the dropped words held.
fn behaves_like_a_vec(words: &mut HeapWords) {
    let start = words.len();
    words.resize(start + 3, 7);
    assert_eq!(words[start..], [7, 7, 7]);
    words[start + 1] = 9;
    words.resize(start + 1, 0);
    assert_eq!(words.len(), start + 1);
    words.resize(start + 3, 0);
    assert_eq!(words[start..], [7, 0, 0]);
}

#[test]
fn a_moving_buffer_resizes_like_a_vec() {
    let mut words = numbered(5);
    assert!(!words.is_pinned());
    assert_eq!(words.base_address(), None);
    behaves_like_a_vec(&mut words);
    assert_eq!(words[..5], [0, 1, 2, 3, 4]);
}

#[test]
fn an_empty_buffer_is_empty() {
    let words = HeapWords::new();
    assert!(words.is_empty());
    assert_eq!(&*words, &[] as &[u64]);
}

#[cfg(not(all(feature = "pinned", target_pointer_width = "64", any(unix, windows))))]
#[test]
fn pinning_without_reservation_keeps_moving_words() {
    let mut words = numbered(5);
    assert!(!words.pin());
    assert!(!words.is_pinned());
    assert_eq!(words.base_address(), None);
    assert_eq!(*words, [0, 1, 2, 3, 4]);
}

#[cfg(all(feature = "pinned", target_pointer_width = "64", any(unix, windows)))]
mod pinned {
    use std::thread;

    use super::super::WORD;
    use super::super::reserve::PAGE;
    use super::*;

    const PAGE_WORDS: usize = PAGE / WORD;

    #[test]
    fn pinning_keeps_every_word_and_growth_keeps_the_address() {
        let mut words = numbered(PAGE_WORDS + 3);
        assert!(words.pin());
        assert!(words.pin(), "pinning twice is a no-op");
        let base = words.base_address().expect("pinned");
        assert!(words.iter().copied().eq(0..(PAGE_WORDS + 3) as u64));
        // across several pages
        words.resize(5 * PAGE_WORDS + 1, 11);
        assert_eq!(words.base_address(), Some(base));
        assert_eq!(words[PAGE_WORDS + 2], (PAGE_WORDS + 2) as u64);
        assert!(words[PAGE_WORDS + 3..].iter().all(|w| *w == 11));
        assert_eq!(words.capacity(), super::super::PIN_RESERVATION_BYTES / WORD);
    }

    #[test]
    fn a_pinned_buffer_resizes_like_a_vec() {
        let mut words = numbered(5);
        assert!(words.pin());
        behaves_like_a_vec(&mut words);
        assert_eq!(words[..5], [0, 1, 2, 3, 4]);
        assert!(words.is_pinned());
    }

    #[test]
    fn outgrowing_the_reservation_moves_the_words_back_into_a_vec() {
        let mut words = numbered(10);
        assert!(words.pin_within(PAGE));
        words.resize(PAGE_WORDS, 3);
        assert!(words.is_pinned(), "a full page still fits");
        words.resize(PAGE_WORDS + 1, 4);
        assert!(!words.is_pinned());
        assert_eq!(words.base_address(), None);
        assert_eq!(words[..10], *(0..10).collect::<Vec<u64>>());
        assert_eq!(words[PAGE_WORDS - 1..], [3, 4]);
    }

    #[test]
    fn committed_words_join_the_buffer_as_they_are() {
        let mut words = numbered(3);
        assert_eq!(words.commit(3), None, "not pinned");
        assert!(words.pin_within(2 * PAGE));
        let ready = words.commit(PAGE_WORDS + 1).expect("it fits");
        assert!(ready > PAGE_WORDS);
        assert_eq!(words.len(), 3);
        words.extend_committed(PAGE_WORDS + 1);
        assert_eq!(words[..4], [0, 1, 2, 0]);
        assert_eq!(words.len(), PAGE_WORDS + 1);
        assert_eq!(words.commit(2 * PAGE_WORDS + 1), None, "no such words");
    }

    #[test]
    #[should_panic(expected = "assertion failed")]
    fn words_that_are_not_committed_do_not_join() {
        let mut words = numbered(3);
        assert!(words.pin_within(4 * PAGE));
        words.extend_committed(4 * PAGE_WORDS + 1);
    }

    #[test]
    fn memory_is_ready_before_a_buffer_grows() {
        for pages in [0, 1, 4] {
            let mut words = numbered(3);
            assert_eq!(pages > 0, pages > 0 && words.pin_within(pages * PAGE));
            assert!(!words.try_reserve(usize::MAX / WORD - 3));
            assert!(words.try_reserve(PAGE_WORDS));
            assert_eq!(words.is_pinned(), pages == 4, "{pages} pages");
            assert_eq!(words[..], [0, 1, 2]);
            assert!(words.capacity() >= PAGE_WORDS + 3);
        }
    }

    #[test]
    fn words_that_do_not_fit_are_not_pinned() {
        let mut words = numbered(PAGE_WORDS + 1);
        assert!(!words.pin_within(PAGE));
        assert!(!words.is_pinned());
        assert!(words.iter().copied().eq(0..(PAGE_WORDS + 1) as u64));
    }

    #[test]
    fn a_pinned_buffer_moves_between_threads() {
        let mut words = numbered(3);
        assert!(words.pin());
        let words = thread::spawn(move || {
            words.resize(4, 5);
            words
        })
        .join()
        .expect("thread");
        assert_eq!(*words, [0, 1, 2, 5]);
    }
}
