//! `BTreeMap<K, usize>`-indexed dense slot storage for heterogeneous cold maps.
//!
//! Storing heavy cold values in `Vec<Option<V>>` while indexing keys in
//! `BTreeMap<K, usize>` collapses monomorphized `BTreeMap<K, V>` code size
//! across many value types `V` down to a single `BTreeMap<K, usize>` instantiation.

use std::borrow::Borrow;
use std::collections::BTreeMap;
use std::collections::btree_map::{IntoIter as BTreeIntoIter, Iter as BTreeIter};
use std::ops::{Index, IndexMut};

/// Ordered map backed by `BTreeMap<K, usize>` indices into a reusable `Vec<Option<V>>` slab.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeyedSlab<K, V> {
    map: BTreeMap<K, usize>,
    slots: Vec<Option<V>>,
    free: Vec<usize>,
}

/// Dense-slab map keyed by `usize`.
pub type IdMap<V> = KeyedSlab<usize, V>;

/// Dense-slab map keyed by `String`.
pub type StringMap<V> = KeyedSlab<String, V>;

impl<K, V> Default for KeyedSlab<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> KeyedSlab<K, V> {
    /// Create an empty slab map without allocating.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            map: BTreeMap::new(),
            slots: Vec::new(),
            free: Vec::new(),
        }
    }

    /// Return true when no entries are stored.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }

    /// Return the number of active entries.
    #[must_use]
    pub fn len(&self) -> usize {
        self.map.len()
    }

    /// Remove all entries while retaining backing capacity.
    pub fn clear(&mut self) {
        self.map.clear();
        self.slots.clear();
        self.free.clear();
    }

    /// Return whether `key` is present.
    pub fn contains_key<Q>(&self, key: &Q) -> bool
    where
        K: Ord + Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.map.contains_key(key)
    }

    /// Borrow the value for `key`, if present.
    pub fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Ord + Borrow<Q>,
        Q: Ord + ?Sized,
    {
        let &idx = self.map.get(key)?;
        self.slots[idx].as_ref()
    }

    /// Mutably borrow the value for `key`, if present.
    pub fn get_mut<Q>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Ord + Borrow<Q>,
        Q: Ord + ?Sized,
    {
        let &idx = self.map.get(key)?;
        self.slots[idx].as_mut()
    }

    /// Insert `key -> value`, returning any displaced previous value.
    pub fn insert(&mut self, key: K, value: V) -> Option<V>
    where
        K: Ord,
    {
        if let Some(&idx) = self.map.get(&key) {
            return self.slots[idx].replace(value);
        }
        let idx = self.alloc_slot(value);
        self.map.insert(key, idx);
        None
    }

    /// Remove `key` and return its stored value, if present.
    pub fn remove<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: Ord + Borrow<Q>,
        Q: Ord + ?Sized,
    {
        let idx = self.map.remove(key)?;
        self.free_slot(idx)
    }

    /// Return the smallest key and its value, if non-empty.
    #[must_use]
    pub fn first_key_value(&self) -> Option<(&K, &V)>
    where
        K: Ord,
    {
        let (k, &idx) = self.map.first_key_value()?;
        Some((k, self.slots[idx].as_ref()?))
    }

    /// Remove and return the smallest key and its value, if non-empty.
    pub fn pop_first(&mut self) -> Option<(K, V)>
    where
        K: Ord,
    {
        let (k, idx) = self.map.pop_first()?;
        let val = self.free_slot(idx)?;
        Some((k, val))
    }

    /// Return a mutable reference to `key`'s value, inserting `V::default()` if absent.
    pub fn get_or_insert_default(&mut self, key: K) -> &mut V
    where
        K: Ord,
        V: Default,
    {
        let idx = if let Some(&idx) = self.map.get(&key) {
            idx
        } else {
            let idx = self.alloc_slot(V::default());
            self.map.insert(key, idx);
            idx
        };
        self.slots[idx].as_mut().expect("occupied slab slot")
    }

    /// Iterate over keys in ascending `Ord` order.
    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.map.keys()
    }

    /// Iterate over values in ascending key order.
    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.map
            .values()
            .filter_map(|&idx| self.slots[idx].as_ref())
    }

    /// Mutably iterate over stored values (order is slab order, not key order).
    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.slots.iter_mut().filter_map(Option::as_mut)
    }

    /// Iterate over `(&K, &V)` pairs in ascending key order.
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.map
            .iter()
            .filter_map(|(k, &idx)| self.slots[idx].as_ref().map(|v| (k, v)))
    }

    /// Retain only entries satisfying `pred`.
    pub fn retain<F>(&mut self, mut pred: F)
    where
        K: Ord,
        F: FnMut(&K, &mut V) -> bool,
    {
        let slots = &mut self.slots;
        let free = &mut self.free;
        self.map.retain(|k, &mut idx| {
            let keep = slots[idx].as_mut().is_some_and(|v| pred(k, v));
            if !keep {
                slots[idx] = None;
                free.push(idx);
            }
            keep
        });
    }

    /// Consume the map and iterate over owned values (order is slab order).
    pub fn into_values(self) -> impl Iterator<Item = V> {
        self.slots.into_iter().flatten()
    }

    fn alloc_slot(&mut self, value: V) -> usize {
        if let Some(idx) = self.free.pop() {
            self.slots[idx] = Some(value);
            idx
        } else {
            let idx = self.slots.len();
            self.slots.push(Some(value));
            idx
        }
    }

    fn free_slot(&mut self, idx: usize) -> Option<V> {
        let val = self.slots[idx].take();
        if val.is_some() {
            self.free.push(idx);
        }
        val
    }
}

impl<K, Q, V> Index<&Q> for KeyedSlab<K, V>
where
    K: Ord + Borrow<Q>,
    Q: Ord + ?Sized,
{
    type Output = V;

    fn index(&self, key: &Q) -> &Self::Output {
        self.get(key).expect("no entry found for key")
    }
}

impl<K, Q, V> IndexMut<&Q> for KeyedSlab<K, V>
where
    K: Ord + Borrow<Q>,
    Q: Ord + ?Sized,
{
    fn index_mut(&mut self, key: &Q) -> &mut Self::Output {
        self.get_mut(key).expect("no entry found for key")
    }
}

impl<K, V> IntoIterator for KeyedSlab<K, V> {
    type Item = (K, V);
    type IntoIter = KeyedSlabIntoIter<K, V>;

    fn into_iter(self) -> Self::IntoIter {
        KeyedSlabIntoIter {
            map: self.map.into_iter(),
            slots: self.slots,
        }
    }
}

/// Owning iterator over `(K, V)` pairs in ascending key order.
pub struct KeyedSlabIntoIter<K, V> {
    map: BTreeIntoIter<K, usize>,
    slots: Vec<Option<V>>,
}

impl<K, V> Iterator for KeyedSlabIntoIter<K, V> {
    type Item = (K, V);

    fn next(&mut self) -> Option<Self::Item> {
        for (k, idx) in self.map.by_ref() {
            if let Some(v) = self.slots[idx].take() {
                return Some((k, v));
            }
        }
        None
    }
}

impl<'a, K, V> IntoIterator for &'a KeyedSlab<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = KeyedSlabIter<'a, K, V>;

    fn into_iter(self) -> Self::IntoIter {
        KeyedSlabIter {
            iter: self.map.iter(),
            slots: &self.slots,
        }
    }
}

/// Borrowing iterator over `(&K, &V)` pairs in ascending key order.
pub struct KeyedSlabIter<'a, K, V> {
    iter: BTreeIter<'a, K, usize>,
    slots: &'a [Option<V>],
}

impl<'a, K, V> Iterator for KeyedSlabIter<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        for (k, &idx) in self.iter.by_ref() {
            if let Some(v) = self.slots[idx].as_ref() {
                return Some((k, v));
            }
        }
        None
    }
}

impl<K: Ord, V> FromIterator<(K, V)> for KeyedSlab<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
        let mut out = Self::new();
        for (k, v) in iter {
            out.insert(k, v);
        }
        out
    }
}

impl<K: Ord, V> Extend<(K, V)> for KeyedSlab<K, V> {
    fn extend<T: IntoIterator<Item = (K, V)>>(&mut self, iter: T) {
        for (k, v) in iter {
            self.insert(k, v);
        }
    }
}
