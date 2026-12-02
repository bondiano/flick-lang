impl Machine<'_, '_> {
    fn owner_handle(&self, index: usize) -> OwnerHandle {
        OwnerHandle {
            heap: self.heap.identity,
            execution: self.execution,
            index,
        }
    }

    fn owner_index(&self, value: &Value) -> Result<usize, Error> {
        let Value::Owner(owner) = value else {
            return Err(Error::ExpectedOwner);
        };
        if owner.heap != self.heap.identity || owner.execution != self.execution {
            return Err(Error::ForeignOwner);
        }
        // Selection carries identity; resource admission checks retirement.
        self.owners.get(owner.index).ok_or(Error::ForeignOwner)?;
        Ok(owner.index)
    }

    /// Detach every arena slot and unrun finalizer before dropping owners.
    fn close_owner(&mut self, owner: usize) -> Result<(), Error> {
        let state = &mut self.owners[owner];
        if state.is_closed() {
            return Ok(());
        }
        state.phase = OwnerPhase::Closed;
        state.hooks.clear();
        state.children.clear();
        state.close_waiter = None;
        let mut roots = mem::take(&mut state.arenas);
        let exit_cause = state.exit_cause.take();
        let finalizers = mem::take(&mut state.finalizers);
        let mut detached = Vec::new();
        let mut failure = None;
        for root in &roots {
            let Value::Object(token) = root else {
                failure.get_or_insert(Error::ExpectedArena);
                continue;
            };
            match self
                .heap
                .object_mut(token.id)
                .map(|object| &mut object.data)
            {
                Ok(Data::Arena { contents, .. }) => detached.append(contents),
                Ok(_) => {
                    failure.get_or_insert(Error::ExpectedArena);
                }
                Err(error) => {
                    failure.get_or_insert(error);
                }
            }
        }
        if let Some(c) = exit_cause {
            roots.push(c.into_value());
        }
        for fin in finalizers {
            Self::finalizer_roots(fin, &mut roots);
        }
        roots.extend(detached);
        let released = self.heap.drop_values(roots);
        failure.map_or(released, Err)
    }

    /// Only owned runtime roots are drained. The heap's occupied slots are
    /// never scanned to choose objects for disposal.
    fn cleanup(&mut self) -> Result<(), Error> {
        let mut roots = mem::take(&mut self.scratch);
        roots.extend(self.pending.take());
        if let Some(cause) = self.failure.take() {
            roots.push(cause.into_value());
        }
        roots.extend(self.pending_handler.take());
        roots.extend(self.top.take());
        roots.extend(self.arguments.drain(..));
        let active_frames = mem::take(&mut self.frames);
        for frame in active_frames {
            self.drain_frame_roots(frame, &mut roots);
        }
        self.cleanup_handlers(&mut roots);
        for slot in mem::take(&mut self.generators).into_values() {
            match slot.run {
                GeneratorRun::Fresh { seq, .. } => roots.push(seq),
                GeneratorRun::Suspended { frames, .. } => {
                    for frame in frames {
                        self.drain_frame_roots(frame, &mut roots);
                    }
                }
                GeneratorRun::Running | GeneratorRun::Done => {}
            }
        }
        self.cleanup_recoveries(&mut roots);
        self.cleanup_async_roots(&mut roots);
        self.cleanup_foreign_roots(&mut roots);
        for provider in mem::take(&mut self.providers).into_values() {
            roots.push(provider.layer);
            if let MemoRestore::Restore(Some(prev_memo)) = provider.restore_memo {
                roots.push(prev_memo);
            }
        }
        roots.extend(mem::take(&mut self.globals).into_values().flatten());
        // Scope arenas and any unrun finalizers close even on fuel exhaustion.
        let mut failure = None;
        for owner in (0..self.owners.len()).rev() {
            if let Err(error) = self.close_owner(owner) {
                failure.get_or_insert(error);
            }
        }
        let mut detached = Vec::new();
        self.detach_root_cells_and_lazies(&mut detached, &mut failure);
        roots.extend(mem::take(&mut self.cells));
        roots.extend(mem::take(&mut self.lazies));
        roots.extend(detached);
        self.host_services.take_http_handlers(&mut roots);
        let released = self.heap.drop_values(roots);
        let _ = self.heap.take_dropped_continuations(self.execution);
        let bridge_res = self.finish_foreign_bridge();
        failure.map_or(released.and(bridge_res), Err)
    }

    /// Detach ALL cell and lazy slots before releasing any of their values.
    /// This walks only our explicit roots, never heap reachability.
    fn detach_root_cells_and_lazies(
        &mut self,
        detached: &mut Vec<Value>,
        failure: &mut Option<Error>,
    ) {
        for root in &self.cells {
            let Value::Object(token) = root else {
                failure.get_or_insert(Error::ExpectedCell);
                continue;
            };
            match self
                .heap
                .object_mut(token.id)
                .map(|object| &mut object.data)
            {
                Ok(Data::Cell { contents, .. }) => {
                    if let Some(value) = contents.take() {
                        if matches!(value, Value::Object(_)) {
                            self.heap.stats.cells_detached_on_teardown += 1;
                        }
                        detached.push(value);
                    }
                }
                Ok(_) => {
                    failure.get_or_insert(Error::ExpectedCell);
                }
                Err(error) => {
                    failure.get_or_insert(error);
                }
            }
        }
        for root in &self.lazies {
            let Value::Object(token) = root else {
                failure.get_or_insert(Error::ExpectedLazy);
                continue;
            };
            match self
                .heap
                .object_mut(token.id)
                .map(|object| &mut object.data)
            {
                Ok(Data::Lazy { state, .. }) => {
                    if let Some(prev) = state.take() {
                        match prev {
                            LazyState::Pending(v)
                            | LazyState::Running { task: v, .. }
                            | LazyState::RunningLocal { task: Some(v) }
                            | LazyState::DoneOk(v) => detached.push(v),
                            LazyState::DoneCause(c) => detached.push(c.into_value()),
                            LazyState::RunningLocal { task: None } => {}
                        }
                    }
                }
                Ok(_) => {
                    failure.get_or_insert(Error::ExpectedLazy);
                }
                Err(error) => {
                    failure.get_or_insert(error);
                }
            }
        }
    }
}
