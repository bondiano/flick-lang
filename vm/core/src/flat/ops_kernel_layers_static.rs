//! Static layer-to-context evaluation on [`super::FlatHeap`].

use std::collections::BTreeMap;

use super::cold::{ColdObject, FlatLayerData};
use super::heap::FlatHeap;
use super::layout::{OBJ_LAYER, word0_kind, word1_aux_id};
use super::ops_kernel_layers::HOST_CTX_KEY;
use super::val::FlatVal;
use crate::heap::Error;

impl FlatHeap {
    pub fn eval_static_layer_to_context(
        &mut self,
        layer: FlatVal,
        fuel: &mut u64,
    ) -> Result<FlatVal, Error> {
        let mut map: BTreeMap<String, FlatVal> = BTreeMap::new();
        let mut stack = vec![layer];
        while let Some(v) = stack.pop() {
            if *fuel == 0 {
                self.drop_val(v)?;
                self.drop_values(stack)?;
                self.drop_values(map.into_values().collect())?;
                return Err(Error::OutOfFuel);
            }
            *fuel -= 1;
            let Ok(ptr) = self.check_ptr(v) else {
                self.drop_val(v)?;
                self.drop_values(stack)?;
                self.drop_values(map.into_values().collect())?;
                return Err(Error::ExpectedLayer);
            };
            if word0_kind(self.word0(ptr)) != OBJ_LAYER {
                self.drop_val(v)?;
                self.drop_values(stack)?;
                self.drop_values(map.into_values().collect())?;
                return Err(Error::ExpectedLayer);
            }
            let node =
                if let Some(ColdObject::Layer(l)) = self.cold_get(word1_aux_id(self.word1(ptr))) {
                    l.clone()
                } else {
                    self.drop_val(v)?;
                    self.drop_values(stack)?;
                    self.drop_values(map.into_values().collect())?;
                    return Err(Error::ExpectedLayer);
                };
            match node {
                FlatLayerData::Empty => self.drop_val(v)?,
                FlatLayerData::Succeed {
                    tag,
                    implementation,
                } => {
                    let key = self.service_tag_key(tag)?;
                    let imp = self.dup(implementation)?;
                    self.drop_val(v)?;
                    if let Some(old) = map.insert(key, imp) {
                        self.drop_val(old)?;
                    }
                }
                FlatLayerData::Context(c) => {
                    let ctx_map = self.clone_context_map(c)?;
                    self.drop_val(v)?;
                    for (k, imp) in ctx_map {
                        if k == HOST_CTX_KEY
                            && let Some(prev) = map.remove(HOST_CTX_KEY)
                        {
                            let combined = self.concat_host_context_lists(prev, imp)?;
                            map.insert(k, combined);
                        } else if let Some(old) = map.insert(k, imp) {
                            self.drop_val(old)?;
                        }
                    }
                }
                FlatLayerData::Merge { left, right } => {
                    let r = self.dup(right)?;
                    let l = self.dup(left)?;
                    self.drop_val(v)?;
                    stack.push(r);
                    stack.push(l);
                }
                _ => {
                    self.drop_val(v)?;
                    self.drop_values(stack)?;
                    self.drop_values(map.into_values().collect())?;
                    return Err(Error::ExpectedLayer);
                }
            }
        }
        Ok(self.alloc_context(map))
    }
}
