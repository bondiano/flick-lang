//! Release-mode `--runtime rt` fast paths for `Codec`, `Json`, `Schema`,
//! `String`, `Int`/`Float` formatting, and `Option.with_default`.

use flick_pretty::docvec;

use super::doc::{After, Before, Head, Js, call};
use super::list_get_match::{Indexed, direct_get_call};
use super::{Gen, names};
use crate::ir::{Expr, ExprKind, Lit};

impl<'d> Gen<'_, 'd> {
    pub(super) fn codec_json_call(
        &mut self,
        module: &str,
        name: &str,
        args: &[&Expr],
        piped: bool,
    ) -> Option<Js<'d>> {
        if !self.kernel {
            return None;
        }
        match (module, name, args) {
            // `Codec.decode_fln_value schema val`: `val` is a statically-typed pure `Fln.Value`
            ("Codec", "decode_fln_value", [schema, val]) => {
                let (s_js, v_js) = if piped {
                    let v = self.ordered_spilled(&[val, schema]);
                    (v[1], v[0])
                } else {
                    let v = self.ordered(&[schema, val]);
                    (v[0], v[1])
                };
                let fln_codec = self.rt_only("schemaFlnCodec");
                let codec_js = call(self.a, fln_codec, &[s_js]);
                let decode_fn = self.field(codec_js, "decode");
                Some(call(self.a, decode_fn, &[v_js]))
            }
            ("Codec", "json", [s]) if !self.options.typescript() => Some(self.expr(s)),
            ("Json", "stringify", [x]) if !self.options.typescript() => {
                let x = self.expr(x);
                let json = self.js_global("JSON");
                Some(call(self.a, self.leaf(&format!("{json}.stringify")), &[x]))
            }
            ("Json", "parse", [s]) if !self.options.typescript() => {
                let s = self.expr(s);
                let parse = self.rt_only("jsonParse");
                Some(call(self.a, parse, &[s]))
            }
            ("Schema", "unsafe_record", [fields]) => self.emit_static_schema_record(fields),
            ("Int" | "BigInt", "to_string", [x]) => {
                let x = self.expr(x);
                let string_fn = self.js_global("String");
                Some(call(self.a, self.leaf(&string_fn), &[x]))
            }
            ("Int", "truncate", [x]) => {
                let x = self.expr(x);
                let a = self.a;
                let doc = docvec![a, "(", x.at(a, Before::Other, After::Other), " | 0)"];
                Some(Js::code(doc, Head::Paren, &[x]))
            }
            ("Float", "to_string", [x]) => {
                let x = self.expr(x);
                let helper = self.rt("stringFromNumber");
                Some(call(self.a, helper, &[x]))
            }
            ("Float", "is_finite", [x]) => {
                let x = self.expr(x);
                let num = self.js_global("Number");
                Some(call(self.a, self.leaf(&format!("{num}.isFinite")), &[x]))
            }
            ("String", _, _) => self.string_rt_call(name, args, piped),
            _ => None,
        }
    }

    fn string_rt_call(&mut self, name: &str, args: &[&Expr], piped: bool) -> Option<Js<'d>> {
        match (name, args) {
            ("slice", [start, end, s]) => {
                let (start_js, end_js, str_js) = if piped {
                    let v = self.ordered(&[s, start, end]);
                    (v[1], v[2], v[0])
                } else {
                    let v = self.ordered_spilled(&[start, end, s]);
                    (v[0], v[1], v[2])
                };
                let method = self.field(str_js, "slice");
                Some(call(self.a, method, &[start_js, end_js]))
            }
            ("join", [sep, xs]) => {
                let (sep_js, xs_js) = self.method_operands(sep, xs, piped);
                let method = self.field(xs_js, "join");
                Some(call(self.a, method, &[sep_js]))
            }
            ("contains" | "starts_with" | "ends_with", [needle, s]) => {
                let (needle_js, s_js) = self.method_operands(needle, s, piped);
                let js_method = match name {
                    "contains" => "includes",
                    "starts_with" => "startsWith",
                    _ => "endsWith",
                };
                let method = self.field(s_js, js_method);
                Some(call(self.a, method, &[needle_js]))
            }
            ("trim" | "trim_start" | "trim_end" | "to_upper" | "to_lower", [s]) => {
                let s_js = self.expr(s);
                let js_method = match name {
                    "trim" => "trim",
                    "trim_start" => "trimStart",
                    "trim_end" => "trimEnd",
                    "to_upper" => "toUpperCase",
                    _ => "toLowerCase",
                };
                let method = self.field(s_js, js_method);
                Some(call(self.a, method, &[]))
            }
            ("split", [sep, s]) if matches!(&sep.kind, ExprKind::Lit(Lit::String(lit)) if !lit.is_empty()) =>
            {
                let (sep_js, s_js) = self.method_operands(sep, s, piped);
                let method = self.field(s_js, "split");
                Some(call(self.a, method, &[sep_js]))
            }
            ("replace_all", [pat, rep, s]) if matches!(&rep.kind, ExprKind::Lit(Lit::String(lit)) if !lit.contains('$')) =>
            {
                let (pat_js, rep_js, str_js) = if piped {
                    let v = self.ordered(&[s, pat, rep]);
                    (v[1], v[2], v[0])
                } else {
                    let v = self.ordered_spilled(&[pat, rep, s]);
                    (v[0], v[1], v[2])
                };
                let method = self.field(str_js, "replaceAll");
                Some(call(self.a, method, &[pat_js, rep_js]))
            }
            _ => None,
        }
    }

    pub(super) fn emit_with_default(&mut self, fb: &Expr, val: &Expr, outer_piped: bool) -> Js<'d> {
        let a = self.a;
        // a default after the read could write the element
        if let Some(get) = direct_get_call(val, self.options.lang)
            && !(outer_piped && get.of == Indexed::Array)
        {
            let (idx_e, src_e, get_piped) = (get.idx, get.src, get.src_first);
            let (fb_js, idx_js, src_js) = match (outer_piped, get_piped) {
                (false, false) => {
                    let v = self.ordered(&[fb, idx_e, src_e]);
                    (v[0], v[1], v[2])
                }
                (false, true) => {
                    let v = self.ordered_spilled(&[fb, src_e, idx_e]);
                    (v[0], v[2], v[1])
                }
                (true, false) => {
                    let v = self.ordered_spilled(&[idx_e, src_e, fb]);
                    (v[2], v[0], v[1])
                }
                (true, true) => {
                    let v = self.ordered_spilled(&[src_e, idx_e, fb]);
                    (v[2], v[1], v[0])
                }
            };
            // Preserve strict evaluation of `fb` even when the index is in bounds.
            let fb_js = self.spill(fb_js);
            let i = self.spill(idx_js);
            let s = self.spill(src_js);
            let read = if get.of == Indexed::StringCode {
                docvec![
                    a,
                    s.at(a, Before::Other, After::Other),
                    ".charCodeAt(",
                    i.at(a, Before::Delimiter, After::Delimiter),
                    ")"
                ]
            } else {
                docvec![
                    a,
                    s.at(a, Before::Other, After::Other),
                    "[",
                    i.at(a, Before::Delimiter, After::Delimiter),
                    "]"
                ]
            };
            let doc = docvec![
                a,
                "(",
                i.at(a, Before::Other, After::Other),
                " >= 0 && ",
                i.at(a, Before::Other, After::Other),
                " < ",
                s.at(a, Before::Other, After::Other),
                ".length ? ",
                read,
                " : ",
                fb_js.at(a, Before::Delimiter, After::Delimiter),
                ")"
            ];
            let value = Js::code(doc, Head::Paren, &[i, s, fb_js]);
            return if get.of == Indexed::Array {
                self.fresh(value)
            } else {
                value
            };
        }
        let unboxed = matches!(&val.kind, ExprKind::Local(l) if self.unboxed_options.contains(&names::ident(l)));
        let (fb_js, val_js) = if outer_piped {
            let v = self.ordered_spilled(&[val, fb]);
            (v[1], v[0])
        } else {
            let v = self.ordered(&[fb, val]);
            (v[0], v[1])
        };
        let fb_js = self.spill(fb_js);
        let o = self.spill(val_js);
        let doc = if unboxed {
            docvec![
                a,
                "(",
                o.at(a, Before::Other, After::Other),
                " !== null ? ",
                o.at(a, Before::Other, After::Other),
                " : ",
                fb_js.at(a, Before::Delimiter, After::Delimiter),
                ")"
            ]
        } else {
            docvec![
                a,
                "(",
                o.at(a, Before::Other, After::Other),
                "._tag === \"Some\" ? ",
                o.at(a, Before::Other, After::Other),
                ".value : ",
                fb_js.at(a, Before::Delimiter, After::Delimiter),
                ")"
            ]
        };
        Js::code(doc, Head::Paren, &[o, fb_js])
    }

    /// `arg` and `receiver` of a method that reads its receiver first,
    /// written `f arg receiver`, or `receiver |> f arg` when `piped`.
    fn method_operands(&mut self, arg: &Expr, receiver: &Expr, piped: bool) -> (Js<'d>, Js<'d>) {
        if piped {
            self.ordered_pair(arg, receiver, true)
        } else {
            let v = self.ordered_spilled(&[arg, receiver]);
            (v[0], v[1])
        }
    }
}
