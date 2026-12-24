impl Machine<'_, '_> {
    fn scoped_intrinsic(&mut self, kind: Intrinsic, binding: Local) -> Result<(), Error> {
        match kind {
            Intrinsic::ScopeRun => {
                let previous = self.current_owner;
                let owner = self.owners.len();
                self.owners.push(OwnerState::default());
                self.current_owner = owner;
                self.current_evidence = Some(OwnerEvidence::from_owner(&self.owner_handle(owner)));
                self.scratch.push(Value::Owner(self.owner_handle(owner)));
                self.apply(Destination::CloseScope {
                    owner,
                    previous,
                    binding: Some(binding),
                })?;
            }
            Intrinsic::ScopeCurrent => {
                let value = Value::Owner(self.owner_handle(self.current_owner));
                self.primitive_result(binding, value)?;
            }
            Intrinsic::ArenaMake => {
                let value = match arenas::arena_make(
                    self.heap,
                    self.execution,
                    &mut self.owners,
                    self.current_owner,
                ) {
                    Ok(v) => v,
                    Err(defect) => return self.raise_defect(defect),
                };
                self.primitive_result(binding, value)?;
            }
            Intrinsic::ArenaAlloc => {
                let contents_val = self.scratch.pop().expect("arena slot contents");
                let value = match arenas::arena_alloc(
                    self.heap,
                    self.execution,
                    &self.scratch[0],
                    contents_val,
                ) {
                    Ok(v) => v,
                    Err(Ok(defect)) => return self.raise_defect(defect),
                    Err(Err(error)) => return Err(error),
                };
                self.primitive_result(binding, value)?;
            }
            Intrinsic::ArenaGet => {
                let value = match arenas::arena_get(self.heap, self.execution, &self.scratch[0]) {
                    Ok(v) => v,
                    Err(Ok(defect)) => return self.raise_defect(defect),
                    Err(Err(error)) => return Err(error),
                };
                self.primitive_result(binding, value)?;
            }
            _ => unreachable!("scoped intrinsic dispatch"),
        }
        Ok(())
    }

    fn arena_block_intrinsic(&mut self, op: ArenaIntrinsic, binding: Local) -> Result<(), Error> {
        let value = match arena_blocks::arena_op(
            self.heap,
            self.execution,
            &mut self.owners,
            self.current_owner,
            &mut self.cells,
            op,
            &mut self.scratch,
        ) {
            Ok(v) => v,
            Err(Ok(defect)) => return self.raise_defect(defect),
            Err(Err(error)) => return Err(error),
        };
        self.primitive_result(binding, value)
    }

    fn modify(&mut self, binding: Local) -> Result<(), Error> {
        let Value::Cell(cell) = &self.scratch[0] else {
            return Err(Error::ExpectedCell);
        };
        let current = self
            .heap
            .cell_contents(self.execution, cell)?
            .representation();
        let old = self.heap.dup(&current)?;
        let mut operands = mem::take(&mut self.scratch).into_iter();
        let Value::Cell(cell) = operands.next().expect("validated cell") else {
            unreachable!("cell kind checked")
        };
        self.scratch.push(operands.next().expect("modify callback"));
        self.scratch.push(old);
        self.apply(Destination::Modify { cell, binding })
    }

    fn complete_modify(&mut self, cell: &CellHandle, binding: Local) -> Result<(), Error> {
        let returned = self.pending.take().expect("callback outcome");
        let result = arenas::apply_modify_pair(self.heap, self.execution, cell.id(), returned)?;
        self.pending = Some(result);
        self.release_operands()?;
        let result = self.pending.take().expect("modify result");
        self.store(binding, result)?;
        Ok(())
    }
}
