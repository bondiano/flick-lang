//! Type-class instance and derived-instance dictionary emission.

use flick_ir::{Constructor, Dict, InstanceInfo, Rep, default_method};
use flick_pretty::docvec;

use super::doc::{After, Before, Head, Js, MULTILINE, Stmt, array, block, call};
use super::{Gen, names};
use crate::ir::Expr;

impl<'d> Gen<'_, 'd> {
    /// `{` the entries, each followed by a comma, one per line `}`.
    fn entries(&self, entries: &[Stmt<'d>]) -> Js<'d> {
        let a = self.a;
        let entries: Vec<Stmt<'d>> = entries
            .iter()
            .map(|e| Stmt::new(docvec![a, e.doc, ","], e.flags))
            .collect();
        let flags = entries.iter().fold(MULTILINE, |all, e| all | e.flags);
        Js::code(block(a, &entries), Head::Brace, &[]).with(flags)
    }

    /// `get name() { return value; }`.
    fn getter(&self, name: &str, value: Js<'d>) -> Stmt<'d> {
        let a = self.a;
        let body = block(a, &[Stmt::ret(a, None, value)]);
        Stmt::new(
            docvec![a, "get ", a.alloc_str(name), "() ", body],
            value.flags | MULTILINE,
        )
    }

    pub(super) fn instance(
        &mut self,
        info: &InstanceInfo,
        methods: &[(String, Expr)],
    ) -> Vec<Stmt<'d>> {
        let a = self.a;
        let mark = self.givens.len();
        // release: the methods a canonical use calls directly, before the dictionary
        let mut methods_first = Vec::new();
        let params = self.bind_givens(&info.context);
        if !info.context.is_empty() {
            self.fn_depth += 1;
        }
        let mut entries = Vec::new();
        for (class, dict) in &info.supers {
            let d = self.dict(dict);
            entries.push(self.getter(&format!("${class}"), d));
        }
        // a derived instance without methods written out is the runtime's to derive
        let body = if methods.is_empty()
            && let Some((fields, constructors)) = &info.derived
        {
            self.derived(info, fields, constructors.as_deref(), &entries)
        } else {
            for (name, value) in methods {
                let (stmts, v) = self.block(|g| g.function(&[], value, None));
                let v = self.scoped(&stmts, v);
                let entry = |v: Js<'d>| {
                    let doc = docvec![
                        a,
                        a.alloc_str(name),
                        ": ",
                        v.at(a, Before::Delimiter, After::Delimiter)
                    ];
                    Stmt::new(doc, v.flags)
                };
                #[cfg(feature = "release-opt")]
                match self.direct.get(&(info.name.clone(), name.clone())).cloned() {
                    Some(direct) if info.context.is_empty() => {
                        methods_first.push(self.export(&direct, v));
                        entries.push(entry(self.leaf(&direct)));
                    }
                    // a function of the context's dictionaries, applied to them here
                    Some(direct) => {
                        methods_first.push(self.export(&direct, self.lambda_of(&params, v)));
                        let givens: Vec<Js<'d>> = (info.context.iter())
                            .map(|c| self.dict(&Dict::Given(c.clone())))
                            .collect();
                        entries.push(entry(call(a, self.leaf(&direct), &givens)));
                    }
                    None => entries.push(entry(v)),
                }
                #[cfg(not(feature = "release-opt"))]
                entries.push(entry(v));
            }
            for (name, own, extra) in &info.defaults {
                let (module, class) = &info.class;
                let value = self.global(module, &default_method(class, name));
                let own: Vec<String> = (0..*own).map(|i| format!("$o{i}")).collect();
                let dicts: Vec<Js<'d>> = [self.leaf("this")]
                    .into_iter()
                    .chain(extra.iter().map(|d| self.dict(d)))
                    .collect();
                let applied = if own.is_empty() {
                    call(a, value, &dicts)
                } else {
                    let args: Vec<Js<'d>> = dicts
                        .into_iter()
                        .chain(own.iter().map(|o| self.leaf(o)))
                        .collect();
                    self.lambda_of(&own.join(", "), call(a, value, &args))
                };
                entries.push(self.getter(name, applied));
            }
            self.entries(&entries).in_parens()
        };
        if !info.context.is_empty() {
            self.fn_depth -= 1;
        }
        self.givens.truncate(mark);
        let id = names::instance(&info.name);
        let value = if info.context.is_empty() {
            self.pure(body)
        } else {
            self.lambda_of(&params, body)
        };
        methods_first.push(self.export_stmt(&id, self.constant(&id, value)));
        methods_first
    }

    /// A derived instance; `supers` are the getters of its superclasses.
    fn derived(
        &mut self,
        info: &InstanceInfo,
        fields: &[Dict],
        constructors: Option<&[Constructor]>,
        supers: &[Stmt<'d>],
    ) -> Js<'d> {
        let a = self.a;
        let fields: Vec<Js<'d>> = fields.iter().map(|d| self.dict(d)).collect();
        let constructors = constructors.map(|cs| {
            let cs: Vec<Js<'d>> = cs
                .iter()
                .map(|c| {
                    let tag = self.tag_of(c);
                    let mut shape = vec![
                        self.string(&tag),
                        self.string(&c.name),
                        self.leaf(&c.arity.to_string()),
                    ];
                    match &c.rep {
                        Rep::Tagged => {}
                        Rep::Unboxed => shape.push(self.string("unboxed")),
                        Rep::Typeof(class) => shape.push(self.string(class.name())),
                        Rep::Literal(l) => {
                            shape.push(self.string("literal"));
                            shape.push(self.leaf(&names::enum_literal(l)));
                        }
                    }
                    array(a, &shape)
                })
                .collect();
            array(a, &cs)
        });
        let class = &info.class.1;
        let derive = self.rt("derive");
        let supers = if supers.is_empty() {
            Js::code(a.text("{}"), Head::Brace, &[])
        } else {
            self.entries(supers)
        };
        let args = vec![
            self.string(class),
            self.thunk(array(a, &fields)),
            constructors.unwrap_or_else(|| self.leaf("null")),
            supers,
        ];
        call(a, derive, &args)
    }

    fn tag_of(&self, c: &Constructor) -> String {
        let package = self.options.package(&c.module);
        names::tag(c, package)
    }
}
