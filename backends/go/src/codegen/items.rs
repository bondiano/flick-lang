//! Top-level definitions: declarations, and the statements of the module's
//! init function that assign its values.

use std::iter;
use std::mem;

use flick_ir::{Binding, Constructor, Dict, InstanceInfo, Rep, STRUCTURAL, default_method};
use flick_pretty::{Document, docvec};

use super::layout::{
    Code, block, call, closure, list, named_again, print, signature, statement, typed_signature,
};
use super::shape::Types;
use super::{Gen, RUNTIME_PACKAGE, Shape, loops, names};
use flick_backend_support::names as js_names;
use flick_backend_support::tail::{Callee, Target};
use flick_ir::Span;
use flick_ir::{Expr, ExprKind, Item, ItemKind, Module};

/// The declarations of a module, each with whether it holds a `//line`
/// directive; the statements of its init function.
pub(super) type Decls<'a> = Vec<(Document<'a>, bool)>;

impl<'a> Gen<'a> {
    /// The Go file of `module` with the items at `order`.
    pub(super) fn module(&mut self, module: &Module, order: &[usize]) -> String {
        let a = self.a;
        let has_inline = order.iter().any(|&i| {
            matches!(
                module.items[i].kind,
                ItemKind::Foreign(ref f) if matches!(f.binding, Binding::Inline(_))
            )
        });
        let (mut extra_imports, mut decls) = if has_inline {
            self.preambles(&module.preambles)
        } else {
            (Vec::new(), Vec::new())
        };
        let mut init = Vec::new();
        (self.groups, self.grouped) = loops::groups(self.module, &module.items);
        // every member of a group reaches the others: all are reached or none
        for g in 0..self.groups.len() {
            if order.contains(&self.groups[g].first()) {
                let lines = self.lines;
                let decl = self.group(g, &module.items);
                decls.push((decl, self.lines > lines));
            }
        }
        for &i in order {
            if self.item_initializers {
                let mut statements = Vec::new();
                self.item(&module.items[i], &mut decls, &mut statements);
                if !statements.is_empty() {
                    let initializer = docvec![
                        a,
                        "func ",
                        names::item_init(self.module, i),
                        "() ",
                        block(a, statements)
                    ];
                    decls.push((initializer, false));
                }
            } else {
                self.item(&module.items[i], &mut decls, &mut init);
            }
        }
        decls.extend(self.once_decls().into_iter().map(|decl| (decl, false)));
        let decls = decls.into_iter().map(|(decl, located)| {
            // the lines after a `//line` count from it: name the Go file again
            let again = if located {
                named_again(a, names::file(self.module))
            } else {
                a.empty()
            };
            docvec![a, decl, again, a.lines(2)]
        });
        let init = if self.item_initializers {
            a.empty()
        } else {
            docvec![a, "func ", names::init(self.module), "() ", block(a, init)]
        };
        for (alias, path) in mem::take(&mut self.go_extra_imports) {
            let path_lit = names::string(&path);
            let doc = match alias {
                Some(alias) => docvec![
                    a,
                    "import ",
                    a.alloc_str(&alias),
                    " ",
                    a.alloc_str(&path_lit)
                ],
                None => docvec![a, "import ", a.alloc_str(&path_lit)],
            };
            extra_imports.push(doc);
        }
        let extra_imports = a.concat(
            extra_imports
                .into_iter()
                .map(|imp| docvec![a, imp, a.lines(2)]),
        );
        print(docvec![
            a,
            "package main",
            a.lines(2),
            "import \"",
            RUNTIME_PACKAGE,
            "\"",
            a.lines(2),
            extra_imports,
            "var _ = flickrt.Unit",
            a.lines(2),
            a.concat(decls),
            init,
            a.line()
        ])
    }

    pub(super) fn item(
        &mut self,
        item: &Item,
        decls: &mut Decls<'a>,
        init: &mut Vec<Document<'a>>,
    ) {
        let a = self.a;
        // local names are unique only within a definition
        self.go_types.clear();
        // whether the declaration made now holds a `//line` directive
        let lines = self.lines;
        match &item.kind {
            ItemKind::Value {
                name, dicts, body, ..
            } => {
                let empty = super::go_type::TypeDecls::new();
                let type_decls = self.decls.unwrap_or(&empty);
                match super::shape(self.input, type_decls, self.module, &item.kind) {
                    Shape::Var => {
                        let var = a.alloc_str(&names::var(self.module, name));
                        decls.push((docvec![a, "var ", var, " flickrt.Value"], false));
                        let (mut stmts, v) = self.block(|g| g.expr(body));
                        stmts.push(statement(a, docvec![a, var, " = ", v]));
                        init.push(statement(a, block(a, stmts)));
                    }
                    Shape::Func { .. } => {
                        let decl = self.function(name, dicts, body);
                        decls.push((decl, self.lines > lines));
                    }
                }
            }
            ItemKind::Destructure { pattern, body, .. } => {
                let mut binders = Vec::new();
                pattern.binders(&mut binders);
                let (mut stmts, ()) = self.block(|g| {
                    let v = g.expr_typed(body);
                    let v = g.spill_typed(v);
                    g.destructure(pattern, v.code.doc, v.ty);
                });
                for b in binders {
                    let var = a.alloc_str(&names::var(self.module, b));
                    decls.push((docvec![a, "var ", var, " flickrt.Value"], false));
                    let local = a.text(a.alloc_str(&names::local(b)));
                    let val = match self.go_types.get(b) {
                        Some(gt) => gt.box_if_needed(a, local),
                        None => local,
                    };
                    stmts.push(statement(a, docvec![a, var, " = ", val]));
                }
                init.push(statement(a, block(a, stmts)));
            }
            ItemKind::Foreign(f) => {
                if let Some(decl) = self.foreign(f, item.span) {
                    decls.push((decl, self.lines > lines));
                }
            }
            ItemKind::Instance { info, methods } => {
                decls.extend(self.method_functions(&item.kind));
                let id = a.alloc_str(&names::instance(self.module, &info.name));
                let dicts = self.bind_givens(&info.context);
                let context = self.context.replace("fb");
                let (mut stmts, ()) = self.block(|g| g.instance(info, methods, item.span));
                self.context = context;
                self.givens.clear();
                stmts.push(statement(a, "return d"));
                let body = block(a, stmts);
                if dicts.is_empty() {
                    decls.push((docvec![a, "var ", id, " flickrt.Value"], false));
                    let make = docvec![
                        a,
                        id,
                        " = func(fb *flickrt.Fiber) flickrt.Value ",
                        body,
                        "(nil)"
                    ];
                    init.push(statement(a, make));
                } else {
                    let params = signature(&dicts);
                    let decl = docvec![a, "func ", id, "(", params, ") flickrt.Value ", body];
                    decls.push((decl, self.lines > lines));
                }
            }
            // a service is its key, written where it is used
            ItemKind::Constructor(_) | ItemKind::Service { .. } => {}
        }
    }

    /// The Go function of a top-level function: its dictionaries, then its
    /// parameters, all at once.
    pub(super) fn function(&mut self, name: &str, dicts: &[String], body: &Expr) -> Document<'a> {
        let a = self.a;
        let id = names::func(self.module, name);
        let shape = self.shape_of(self.module, name);
        let effectful = shape.effectful();
        let types = match shape {
            Shape::Func { types, .. } => types,
            Shape::Var => Types::default(),
        };
        self.register_types(&types);
        self.fiber = effectful.then_some("fb");
        self.context = Some("fb");
        let mut heads = self.bind_givens(dicts);
        let stmts = match &body.kind {
            ExprKind::Lambda { params, body } => {
                if let Some((bound, go)) = self.group_call(name, params, &types) {
                    heads.extend(bound);
                    vec![go]
                } else {
                    let target = Target {
                        callee: Callee::Global(format!("{}.{name}", self.module)),
                        dicts: dicts.to_vec(),
                    };
                    let (bound, stmts) = self.function_body(params, body, Some(target), &types);
                    heads.extend(bound);
                    stmts
                }
            }
            _ => self.block(|g| g.tail_expr(body)).0,
        };
        self.givens.clear();
        self.fiber = None;
        self.context = None;
        let params = typed_signature(&heads, dicts.len(), &types);
        let result = self.go_type_name(types.result());
        docvec![
            a,
            "func ",
            id,
            "(",
            params,
            ") ",
            result,
            " ",
            block(a, stmts)
        ]
    }

    /// The statements that build the dictionary `d` of an instance.
    fn instance(&mut self, info: &InstanceInfo, methods: &[(String, Expr)], span: Span) {
        let a = self.a;
        let supers: Vec<(String, Code<'a>)> = info
            .supers
            .iter()
            .map(|(class, dict)| (class.clone(), self.dict(dict)))
            .collect();
        // a derived instance without methods written out is the runtime's to derive
        if methods.is_empty()
            && let Some((fields, constructors)) = &info.derived
        {
            let (module, class) = &info.class;
            if !STRUCTURAL
                .iter()
                .any(|&l| self.input.lang.is(l, module, class))
            {
                self.unsupported(span, &format!("`deriving {class}`"));
                self.emit("d := flickrt.NewDict()");
                return;
            }
            let fields: Vec<Code<'a>> = fields.iter().map(|d| self.dict(d)).collect();
            let fields = list(a, "[]flickrt.Value{", fields.iter().map(|f| f.doc), "}");
            let fields = closure(
                a,
                "func(fb *flickrt.Fiber) []flickrt.Value",
                [docvec![a, "return ", fields]],
            );
            let constructors = match constructors {
                None => a.text("nil"),
                Some(cs) => {
                    let cs: Vec<Document<'a>> =
                        cs.iter().map(|c| self.constructor_info(c)).collect();
                    list(a, "[]flickrt.Constructor{", cs, "}")
                }
            };
            let supers = supers.iter().map(|(class, d)| {
                let get = closure(
                    a,
                    "func(fb *flickrt.Fiber) flickrt.Value",
                    [docvec![a, "return ", *d]],
                );
                docvec![a, self.string(class), ": ", get]
            });
            let supers = list(
                a,
                "map[string]func(*flickrt.Fiber) flickrt.Value{",
                supers,
                "}",
            );
            let derive = call(
                a,
                "flickrt.Derive",
                [self.string(class), fields, constructors, supers],
            );
            self.emit(docvec![a, "d := ", derive]);
            return;
        }
        self.emit("d := flickrt.NewDict()");
        for (class, d) in supers {
            let get = closure(
                a,
                "func(fb *flickrt.Fiber) flickrt.Value",
                [docvec![a, "return ", d]],
            );
            let key = self.string(&format!("${class}"));
            self.emit(call(a, "d.Lazy", [key, get]));
        }
        let this = Dict::Instance {
            module: self.module.to_owned(),
            name: info.name.clone(),
            args: info.context.iter().cloned().map(Dict::Given).collect(),
        };
        for (name, value) in methods {
            self.go_types.clear();
            let v = self.method_entry(&this, name, value);
            self.emit(call(a, "d.Set", [self.string(name), v]));
        }
        self.defaults(info);
    }

    /// The methods `info` takes from its class's defaults, each a lazy entry
    /// of the dictionary `d`.
    fn defaults(&mut self, info: &InstanceInfo) {
        let a = self.a;
        let (module, class) = &info.class;
        for (name, own, extra) in &info.defaults {
            let default = default_method(class, name);
            self.reads(module);
            let mut dicts = vec![self.code("d")];
            dicts.extend(extra.iter().map(|d| self.dict(d)));
            let value = if *own == 0 {
                self.global_value(module, &default, dicts)
            } else {
                dicts.extend((0..*own).map(|i| self.code(&format!("o[{i}]"))));
                let inner = self.global_value(module, &default, dicts);
                let head = "func(fb *flickrt.Fiber, o ...flickrt.Value) flickrt.Value";
                let f = closure(a, head, [docvec![a, "return ", inner]]);
                call(a, "flickrt.Poly", [f]).into()
            };
            let get = closure(
                a,
                "func(fb *flickrt.Fiber) flickrt.Value",
                [docvec![a, "return ", value]],
            );
            self.emit(call(a, "d.Lazy", [self.string(name), get]));
        }
    }

    fn constructor_info(&mut self, c: &Constructor) -> Document<'a> {
        let a = self.a;
        let class = match &c.rep {
            Rep::Typeof(class) => class.name(),
            _ => "",
        };
        let literal = match &c.rep {
            Rep::Literal(l) => a.text(a.alloc_str(&super::expr::enum_literal(l))),
            _ => a.text("nil"),
        };
        let unboxed = if c.rep == Rep::Unboxed {
            "true"
        } else {
            "false"
        };
        let fields = [
            docvec![a, "Tag: ", self.string(&self.tag(c))],
            docvec![a, "Name: ", self.string(&c.name)],
            docvec![a, "Arity: ", c.arity],
            docvec![a, "Unboxed: ", unboxed],
            docvec![a, "Class: ", self.string(class)],
            docvec![a, "Literal: ", literal],
        ];
        list(a, "{", fields, "}")
    }

    /// The tag of a tagged constructor, as the JS target writes it.
    pub(super) fn tag(&self, c: &Constructor) -> String {
        match js_names::native(self.input.lang, c) {
            Some(js_names::Native::Some) => "Some".to_owned(),
            Some(js_names::Native::None) => "None".to_owned(),
            Some(js_names::Native::Ok) => "Success".to_owned(),
            Some(js_names::Native::Err) => "Failure".to_owned(),
            None => {
                let own = self.input.own_module(&c.module);
                js_names::tag(c, own.and_then(|m| m.package.as_deref()))
            }
        }
    }

    pub(super) fn dict(&mut self, dict: &Dict) -> Code<'a> {
        match self.dict_once(dict) {
            Some(once) => once,
            None => self.dict_made(dict),
        }
    }

    /// The dictionary `dict`, made where the code is.
    pub(super) fn dict_made(&mut self, dict: &Dict) -> Code<'a> {
        let a = self.a;
        match dict {
            Dict::Instance { module, name, args } => {
                self.reads(module);
                let id = names::instance(module, name);
                if args.is_empty() {
                    self.code(&id)
                } else {
                    let args: Vec<Document<'a>> = args.iter().map(|d| self.dict(d).doc).collect();
                    call(a, id, iter::once(self.context()).chain(args)).into()
                }
            }
            Dict::Given(shown) => {
                let given = self
                    .givens
                    .iter()
                    .rev()
                    .find(|(g, _)| g == shown)
                    .map_or_else(|| panic!("dictionary `{shown}` is in scope"), |&(_, p)| p);
                self.code(given)
            }
            Dict::Value { module, name } => {
                self.reads(module);
                self.global_value(module, name, Vec::new())
            }
            Dict::Opened { binder, field } => call(
                a,
                "flickrt.Field",
                [self.code(&names::local(binder)).doc, self.string(field)],
            )
            .into(),
            // bound by the pattern of the constructor whose value holds it
            Dict::Field(local) => self.code(&names::local(local)),
            Dict::Super { dict, class } => {
                let d = self.dict(dict);
                call(
                    a,
                    "flickrt.Super",
                    [self.context(), d.doc, self.string(class)],
                )
                .into()
            }
            Dict::Structural { class, fields } => {
                let fields: Vec<Document<'a>> = fields.iter().map(|f| self.dict(f).doc).collect();
                let fields = list(a, "[]flickrt.Value{", fields, "}");
                call(a, "flickrt.Structural", [self.string(class), fields]).into()
            }
            Dict::Primitive { labels, .. } => {
                let labels = labels.iter().map(|l| self.string(l));
                list(a, "[]flickrt.Value{", labels, "}").into()
            }
            Dict::Site { place, definition } => call(
                a,
                "flickrt.Site",
                [self.string(place), self.string(definition)],
            )
            .into(),
            Dict::Error => self.unit(),
        }
    }
}
