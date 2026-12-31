//! The bodies of functions that stay in the file of their image.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use flick_vm_engine::functions::{Body, Shelf, returned_values};
use sha2::{Digest as _, Sha256};

use super::layout::{FunctionPlace, Section, Sections};
use super::source::ImageSource;
use super::{MAX_VALUES, corrupt, read_body};
use crate::engine::opcode::Instr;
use crate::image::{ImageError, ImageHash};

/// The code of a verified file, with what its bytes were then. The file is not
/// ours, so its bytes may change: what a run reads later has to be the same.
#[derive(Debug)]
pub(super) struct FileShelf {
    sections: Sections<Arc<dyn ImageSource>>,
    places: Vec<FunctionPlace>,
    digests: Vec<ImageHash>,
    is_lost: AtomicBool,
}

type Sources = Sections<Arc<dyn ImageSource>>;

/// The body at `place`, when its digest passes `is_right`.
fn read_at(
    sections: &Sources,
    place: &FunctionPlace,
    budget: &mut usize,
    is_right: impl FnOnce(ImageHash) -> bool,
) -> Result<Body, ImageError> {
    let code = sections.part(Section::Code, &place.code)?;
    let positions = sections.part(Section::Positions, &place.positions)?;
    let digest = Sha256::new().chain_update(&code).chain_update(&positions);
    if !is_right(digest.finalize().into()) {
        return corrupt("the bytes of a function changed");
    }
    read_body(&code, &positions, place.instructions, budget)
}

impl FileShelf {
    /// Reads each function of the file once, and says how many values it returns.
    /// Its code still has to be verified.
    pub(super) fn new(
        sections: Sources,
        places: Vec<FunctionPlace>,
        mut budget: usize,
    ) -> Result<(Self, Vec<usize>), ImageError> {
        let mut digests = Vec::with_capacity(places.len());
        let mut returns = Vec::with_capacity(places.len());
        for place in &places {
            let (instructions, _) = read_at(&sections, place, &mut budget, |digest| {
                digests.push(digest);
                true
            })?;
            returns.push(returned_values(&instructions));
        }
        let shelf = Self {
            sections,
            places,
            digests,
            is_lost: AtomicBool::new(false),
        };
        Ok((shelf, returns))
    }
}

impl Shelf for FileShelf {
    fn read(&self, code: usize) -> Body {
        let place = &self.places[code];
        let is_right = |digest| digest == self.digests[code];
        read_at(&self.sections, place, &mut { MAX_VALUES }, is_right).unwrap_or_else(|_| {
            self.is_lost.store(true, Ordering::Relaxed);
            // the engine asks for `lost` at each such instruction
            let count = place.instructions;
            (vec![Instr::MatchFail; count], vec![None; count])
        })
    }

    fn lost(&self) -> Option<&'static str> {
        (self.is_lost.load(Ordering::Relaxed))
            .then_some("the file of the program changed while the program was in use")
    }
}
