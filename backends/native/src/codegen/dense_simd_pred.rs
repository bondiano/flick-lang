//! SIMD `<16 x i8>` and scalar predicate emission helpers for [`super::dense_simd_scan`].

use flick_backend_support::specialize::dense_loop::BytePred;

use super::expr::FnLower;

pub(super) enum PreparedSimdPred {
    EqSplat { in_range: String, splat: String },
    Const(BytePred),
}

impl FnLower<'_> {
    pub(super) fn prepare_simd_predicates(&mut self, preds: &[BytePred]) -> Vec<PreparedSimdPred> {
        preds
            .iter()
            .map(|p| match p {
                BytePred::EqLocal(name) => {
                    let needle = self.locals[name].repr.clone();
                    let in_range = self.fw.fresh_reg("bs.inb");
                    let n8 = self.fw.fresh_reg("bs.n8");
                    let ins = self.fw.fresh_reg("bs.ins");
                    let splat = self.fw.fresh_reg("bs.splat");
                    self.fw
                        .emit(&format!("{in_range} = icmp ult i32 {needle}, 256"));
                    self.fw.emit(&format!("{n8} = trunc i32 {needle} to i8"));
                    self.fw.emit(&format!(
                        "{ins} = insertelement <16 x i8> poison, i8 {n8}, i32 0"
                    ));
                    self.fw.emit(&format!(
                        "{splat} = shufflevector <16 x i8> {ins}, <16 x i8> poison, <16 x i32> zeroinitializer"
                    ));
                    PreparedSimdPred::EqSplat { in_range, splat }
                }
                other => PreparedSimdPred::Const(other.clone()),
            })
            .collect()
    }

    pub(super) fn emit_simd_predicate_mask(
        &mut self,
        vec_reg: &str,
        preds: &[PreparedSimdPred],
    ) -> String {
        let mut acc: Option<String> = None;
        for pred in preds {
            let cur = match pred {
                PreparedSimdPred::EqSplat { in_range, splat } => {
                    let eq = self.fw.fresh_reg("bs.veq");
                    let guarded = self.fw.fresh_reg("bs.vg");
                    self.fw
                        .emit(&format!("{eq} = icmp eq <16 x i8> {vec_reg}, {splat}"));
                    self.fw.emit(&format!(
                        "{guarded} = select i1 {in_range}, <16 x i1> {eq}, <16 x i1> zeroinitializer"
                    ));
                    guarded
                }
                PreparedSimdPred::Const(BytePred::GeConst(128) | BytePred::GtConst(127)) => {
                    let r = self.fw.fresh_reg("bs.vhi");
                    self.fw.emit(&format!(
                        "{r} = icmp slt <16 x i8> {vec_reg}, zeroinitializer"
                    ));
                    r
                }
                PreparedSimdPred::Const(BytePred::EqConst(c)) => {
                    let splat = splat_const_i8(*c);
                    let r = self.fw.fresh_reg("bs.vcmp");
                    self.fw
                        .emit(&format!("{r} = icmp eq <16 x i8> {vec_reg}, {splat}"));
                    r
                }
                PreparedSimdPred::Const(BytePred::LtConst(c)) => {
                    let splat = splat_const_i8(*c);
                    let r = self.fw.fresh_reg("bs.vcmp");
                    self.fw
                        .emit(&format!("{r} = icmp ult <16 x i8> {vec_reg}, {splat}"));
                    r
                }
                PreparedSimdPred::Const(BytePred::LeConst(c)) => {
                    let splat = splat_const_i8(*c);
                    let r = self.fw.fresh_reg("bs.vcmp");
                    self.fw
                        .emit(&format!("{r} = icmp ule <16 x i8> {vec_reg}, {splat}"));
                    r
                }
                PreparedSimdPred::Const(BytePred::GtConst(c)) => {
                    let splat = splat_const_i8(*c);
                    let r = self.fw.fresh_reg("bs.vcmp");
                    self.fw
                        .emit(&format!("{r} = icmp ugt <16 x i8> {vec_reg}, {splat}"));
                    r
                }
                PreparedSimdPred::Const(BytePred::GeConst(c)) => {
                    let splat = splat_const_i8(*c);
                    let r = self.fw.fresh_reg("bs.vcmp");
                    self.fw
                        .emit(&format!("{r} = icmp uge <16 x i8> {vec_reg}, {splat}"));
                    r
                }
                PreparedSimdPred::Const(BytePred::BitAndNonZero(m)) => {
                    let splat = splat_const_i8(*m);
                    let masked = self.fw.fresh_reg("bs.vand");
                    let r = self.fw.fresh_reg("bs.vcmp");
                    self.fw
                        .emit(&format!("{masked} = and <16 x i8> {vec_reg}, {splat}"));
                    self.fw.emit(&format!(
                        "{r} = icmp ne <16 x i8> {masked}, zeroinitializer"
                    ));
                    r
                }
                PreparedSimdPred::Const(BytePred::EqLocal(_)) => unreachable!(),
            };
            acc = Some(match acc {
                None => cur,
                Some(prev) => {
                    let or_r = self.fw.fresh_reg("bs.vor");
                    self.fw
                        .emit(&format!("{or_r} = or <16 x i1> {prev}, {cur}"));
                    or_r
                }
            });
        }
        acc.expect("byte scan has at least one predicate")
    }

    pub(super) fn emit_scalar_byte_pred(&mut self, b32: &str, preds: &[BytePred]) -> String {
        let mut acc: Option<String> = None;
        for pred in preds {
            let cur = match pred {
                BytePred::EqConst(c) => {
                    let r = self.fw.fresh_reg("bs.scmp");
                    self.fw.emit(&format!("{r} = icmp eq i32 {b32}, {c}"));
                    r
                }
                BytePred::EqLocal(name) => {
                    let needle = &self.locals[name].repr;
                    let r = self.fw.fresh_reg("bs.scmp");
                    self.fw.emit(&format!("{r} = icmp eq i32 {b32}, {needle}"));
                    r
                }
                BytePred::LtConst(c) => {
                    let r = self.fw.fresh_reg("bs.scmp");
                    self.fw.emit(&format!("{r} = icmp slt i32 {b32}, {c}"));
                    r
                }
                BytePred::LeConst(c) => {
                    let r = self.fw.fresh_reg("bs.scmp");
                    self.fw.emit(&format!("{r} = icmp sle i32 {b32}, {c}"));
                    r
                }
                BytePred::GtConst(c) => {
                    let r = self.fw.fresh_reg("bs.scmp");
                    self.fw.emit(&format!("{r} = icmp sgt i32 {b32}, {c}"));
                    r
                }
                BytePred::GeConst(c) => {
                    let r = self.fw.fresh_reg("bs.scmp");
                    self.fw.emit(&format!("{r} = icmp sge i32 {b32}, {c}"));
                    r
                }
                BytePred::BitAndNonZero(m) => {
                    let a = self.fw.fresh_reg("bs.sand");
                    let r = self.fw.fresh_reg("bs.scmp");
                    self.fw.emit(&format!("{a} = and i32 {b32}, {m}"));
                    self.fw.emit(&format!("{r} = icmp ne i32 {a}, 0"));
                    r
                }
            };
            acc = Some(match acc {
                None => cur,
                Some(prev) => {
                    let or_r = self.fw.fresh_reg("bs.sor");
                    self.fw.emit(&format!("{or_r} = or i1 {prev}, {cur}"));
                    or_r
                }
            });
        }
        acc.expect("byte scan has at least one predicate")
    }
}

fn splat_const_i8(c: u8) -> String {
    let s = c.cast_signed();
    format!(
        "<i8 {s}, i8 {s}, i8 {s}, i8 {s}, i8 {s}, i8 {s}, i8 {s}, i8 {s}, i8 {s}, i8 {s}, i8 {s}, i8 {s}, i8 {s}, i8 {s}, i8 {s}, i8 {s}>"
    )
}
