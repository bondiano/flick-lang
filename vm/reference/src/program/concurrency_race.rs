// Helper decoders for concurrency primitives (race/timeout shared in flick_vm_kernel::race).

impl Machine<'_, '_> {
    fn decode_opt_fiber_id(&self, val: &Value) -> Result<Option<u64>, Error> {
        std_coop::decode_opt_fiber_id(self.heap, val)
    }

    fn decode_fiber_float(val: &Value) -> Result<u64, Error> {
        std_coop::decode_fiber_float(val)
    }
}
