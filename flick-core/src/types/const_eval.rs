//! Typed compile-time evaluation for conditions and call preconditions.
//!
//! Uses the checker's settled `Typing` records so `Int` truncating division,
//! wrapping arithmetic, fixed-width integers, `BigInt`, and `Float` each follow
//! Flick's runtime semantics. Returns `None` whenever semantics depend on
//! polymorphism, implicit conversions, or non-constant expressions.

use super::Checker;
use super::typing::Range;
use crate::consteval::{self, Const};
use crate::numeric::{self, Arith, Num};
use crate::syntax::cst::{Element, Node, Token};
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::literal;

#[derive(Debug, Clone, PartialEq)]
pub(super) enum Value {
    Int(i32),
    Const(Const),
}

impl Value {
    const fn num(&self) -> Option<Num> {
        Some(match self {
            Self::Int(_) => Num::Int,
            Self::Const(Const::Number(_)) => Num::Float,
            Self::Const(Const::Float32(_)) => Num::Float32,
            Self::Const(Const::Int8(_)) => Num::Int8,
            Self::Const(Const::Int16(_)) => Num::Int16,
            Self::Const(Const::Int64(_)) => Num::Int64,
            Self::Const(Const::UInt8(_)) => Num::UInt8,
            Self::Const(Const::UInt16(_)) => Num::UInt16,
            Self::Const(Const::UInt32(_)) => Num::UInt32,
            Self::Const(Const::UInt64(_)) => Num::UInt64,
            Self::Const(Const::BigInt(_)) => Num::BigInt,
            Self::Const(Const::String(_) | Const::Bool(_)) => return None,
        })
    }
}

impl Checker<'_> {
    /// The value of a condition known before the program runs, using the
    /// checker's solved numeric types.
    pub(super) fn known_bool(&self, node: &Node) -> Option<bool> {
        match self.eval_typed(node, &|_| None)? {
            Value::Const(Const::Bool(b)) => Some(b),
            _ => None,
        }
    }

    fn has_eval_overlay(&self, range: Range) -> bool {
        self.typing.coercions.contains_key(&range)
            || self.typing.lifts.contains_key(&range)
            || self.typing.data_lifts.contains_key(&range)
            || self.typing.givens.contains_key(&range)
            || self.typing.siblings.contains_key(&range)
            || self.typing.through.contains_key(&range)
            || self.typing.generic_numeric.contains(&range)
            || self.typing.generic_ordered.contains(&range)
            || self.typing.generic_eq.contains(&range)
            || self.typing.list_concat.contains(&range)
    }

    /// The caller can supply bindings for parameters and evaluate simple
    /// predicate calls. No other names or functions are evaluated.
    pub(super) fn eval_typed(
        &self,
        node: &Node,
        resolve: &dyn Fn(&Node) -> Option<Value>,
    ) -> Option<Value> {
        self.eval_at_depth(node, resolve, 0)
    }

    fn eval_at_depth(
        &self,
        node: &Node,
        resolve: &dyn Fn(&Node) -> Option<Value>,
        depth: u8,
    ) -> Option<Value> {
        // Long, left-associated operator chains need not fit the compiler stack.
        if depth >= 128 {
            return None;
        }
        let eval = |child: &Node| self.eval_at_depth(child, resolve, depth + 1);
        let range = node.range();
        if self.has_eval_overlay(range) {
            return None;
        }
        let mut nodes = node.nodes();
        match node.kind {
            K::Literal => self.eval_literal(node, range),
            K::NameExpr | K::AppExpr => resolve(node),
            K::ParenExpr => eval(nodes.next()?),
            K::Block => {
                let only = nodes.next()?;
                (nodes.next().is_none() && !matches!(only.kind, K::LetDecl | K::Signature))
                    .then(|| eval(only))?
            }
            K::PrefixExpr => self.eval_prefix(node, range, nodes.next()?, &eval),
            K::BinExpr => self.eval_binary(node, range, eval(nodes.next()?)?, eval(nodes.next()?)?),
            K::IfExpr => {
                let Value::Const(Const::Bool(condition)) = eval(nodes.next()?)? else {
                    return None;
                };
                let (then, otherwise) = (nodes.next()?, nodes.next()?);
                eval(if condition { then } else { otherwise })
            }
            _ => None,
        }
    }

    fn eval_literal(&self, node: &Node, range: Range) -> Option<Value> {
        let tok = first_token(node)?;
        match tok.kind {
            K::Number => {
                let num = *self.typing.numeric.get(&range)?;
                typed_number(num, tok.text(self.text), false)
            }
            K::BigInt => Some(Value::Const(Const::BigInt(literal::bigint_value(
                tok.text(self.text),
            )?))),
            K::String => Some(Value::Const(Const::String(literal::string_value(
                tok.text(self.text),
            )))),
            K::TrueKw => Some(Value::Const(Const::Bool(true))),
            K::FalseKw => Some(Value::Const(Const::Bool(false))),
            _ => None,
        }
    }

    fn eval_prefix(
        &self,
        node: &Node,
        range: Range,
        operand: &Node,
        eval: &dyn Fn(&Node) -> Option<Value>,
    ) -> Option<Value> {
        match first_token(node)?.kind {
            K::NotKw => match eval(operand)? {
                Value::Const(Const::Bool(b)) => Some(Value::Const(Const::Bool(!b))),
                _ => None,
            },
            K::Minus => {
                let num = *self.typing.numeric.get(&range)?;
                if operand.kind == K::Literal
                    && let Some(tok) = first_token(operand)
                    && tok.kind == K::Number
                    && matches!(
                        num,
                        Num::Int
                            | Num::Int8
                            | Num::Int16
                            | Num::Int64
                            | Num::UInt8
                            | Num::UInt16
                            | Num::UInt32
                            | Num::UInt64
                    )
                {
                    let op_range = operand.range();
                    if self.has_eval_overlay(op_range)
                        || self.typing.numeric.get(&op_range) != Some(&num)
                    {
                        return None;
                    }
                    return typed_number(num, tok.text(self.text), true);
                }
                let value = eval(operand)?;
                if value.num() != Some(num) {
                    return None;
                }
                match value {
                    Value::Int(x) => Some(Value::Int(x.wrapping_neg())),
                    Value::Const(c) => consteval::prefix(K::Minus, c).map(Value::Const),
                }
            }
            _ => None,
        }
    }

    fn eval_binary(&self, node: &Node, range: Range, lhs: Value, rhs: Value) -> Option<Value> {
        let op = operator(node)?;
        if let Some(arith) = arith_of(op) {
            let num = *self.typing.numeric.get(&range)?;
            if lhs.num() != Some(num) || rhs.num() != Some(num) {
                return None;
            }
            return match (lhs, rhs) {
                (Value::Int(a), Value::Int(b)) => Some(Value::Int(numeric::int_arith(arith, a, b))),
                (Value::Const(a), Value::Const(b)) => consteval::binary(op, a, b).map(Value::Const),
                _ => None,
            };
        }
        match (lhs, rhs) {
            (Value::Int(a), Value::Int(b)) => {
                let result = match op {
                    K::EqEq => a == b,
                    K::NotEq => a != b,
                    K::Lt => a < b,
                    K::Le => a <= b,
                    K::Gt => a > b,
                    K::Ge => a >= b,
                    _ => return None,
                };
                Some(Value::Const(Const::Bool(result)))
            }
            (Value::Const(a), Value::Const(b)) => consteval::binary(op, a, b).map(Value::Const),
            _ => None,
        }
    }
}

fn first_token(node: &Node) -> Option<Token> {
    node.children.iter().find_map(|c| match c {
        Element::Token(t) if !t.kind.is_trivia() => Some(*t),
        _ => None,
    })
}

fn operator(node: &Node) -> Option<K> {
    node.children.iter().find_map(|c| match c {
        Element::Token(t) if t.kind.is_binary_op() => Some(t.kind),
        _ => None,
    })
}

fn arith_of(op: K) -> Option<Arith> {
    Some(match op {
        K::Plus => Arith::Add,
        K::Minus => Arith::Sub,
        K::Star => Arith::Mul,
        K::Slash => Arith::Div,
        K::Percent => Arith::Rem,
        K::StarStar => Arith::Pow,
        _ => return None,
    })
}

fn typed_number(num: Num, text: &str, negative: bool) -> Option<Value> {
    let signed = || {
        let v = literal::integer_value(text)?;
        if negative { v.checked_neg() } else { Some(v) }
    };
    Some(match num {
        Num::Int => Value::Int(i32::try_from(signed()?).ok()?),
        Num::Int8 => Value::Const(Const::Int8(i8::try_from(signed()?).ok()?)),
        Num::Int16 => Value::Const(Const::Int16(i16::try_from(signed()?).ok()?)),
        Num::Int64 => Value::Const(Const::Int64(i64::try_from(signed()?).ok()?)),
        Num::UInt8 => Value::Const(Const::UInt8(u8::try_from(signed()?).ok()?)),
        Num::UInt16 => Value::Const(Const::UInt16(u16::try_from(signed()?).ok()?)),
        Num::UInt32 => Value::Const(Const::UInt32(u32::try_from(signed()?).ok()?)),
        Num::UInt64 => Value::Const(Const::UInt64(u64::try_from(signed()?).ok()?)),
        Num::BigInt => Value::Const(Const::BigInt(signed()?)),
        Num::Float32 => {
            let x = literal::float32_value(text)?;
            Value::Const(Const::Float32(if negative { -x } else { x }))
        }
        Num::Float => {
            let x = literal::number_value(text)?;
            Value::Const(Const::Number(if negative { -x } else { x }))
        }
    })
}
