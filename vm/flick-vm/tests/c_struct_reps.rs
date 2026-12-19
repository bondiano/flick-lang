//! Plain-data `@c "struct"` values lower with `ValueRep::CStruct` and a C
//! layout table (#2178); structs with counted fields stay ordinary cells.
#![cfg(all(feature = "ffi", not(target_arch = "wasm32")))]

mod c_ffi_support;

use c_ffi_support::{assert_int_on_all_tiers, compile_sample_source};
use flick_core::ir::memory::{
    Block, CField, CStructField, CStructForm, CStructLayout, Exit, Instruction, Operation, Program,
    ValueRep,
};

const SOURCE: &str = r#"module App.Main exposing (main)

@c "struct"
type Vec2 = Vec2 Float Float

@c "struct"
type Rect = Rect Vec2 Vec2 Int8

@c "struct"
type NonAlpha = NonAlpha { z_first : Int; a_second : Float; m_third : Int8 }

@c "struct"
unboxed type Flat = Flat { z_first : Int; a_second : Float }

@c "struct"
type Named = Named String Int

area : Rect -> Float
let area = fun
  | Rect (Vec2 x0 y0) (Vec2 x1 y1) _ -> (x1 - x0) * (y1 - y0)

score : NonAlpha -> Float
let score = fun
  | NonAlpha r -> r.a_second * 10.0

bump : Flat -> Flat
let bump = fun
  | Flat r -> Flat { z_first = r.z_first + 4; a_second = r.a_second }

flat_sum : Flat -> Int
let flat_sum = fun
  | Flat r -> r.z_first

count : Named -> Int
let count = fun
  | Named _ n -> n

main : Unit -> Int
let main () =
  let r = Rect (Vec2 0.0 0.0) (Vec2 2.0 3.0) 1i8
  let n = NonAlpha { z_first = 4; a_second = 0.5; m_third = 3i8 }
  let f = bump (Flat { z_first = 1; a_second = 2.0 })
  if area r == 6.0 && score n == 5.0 && flat_sum f == 5 && count (Named "x" 2) == 2 then 42 else 0
"#;

fn ops<'a>(block: &'a Block, out: &mut Vec<&'a Operation>) {
    for instruction in &block.instructions {
        if let Instruction::Let { value, .. } = instruction {
            out.push(value);
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        ops(then_, out);
        ops(else_, out);
    }
}

fn all_ops(program: &Program) -> Vec<&Operation> {
    let mut out = Vec::new();
    for function in program.functions.values() {
        ops(&function.body, &mut out);
    }
    out
}

fn layout_of<'a>(program: &'a Program, form: &CStructForm) -> (u32, &'a CStructLayout) {
    let index = program
        .c_structs
        .iter()
        .position(|layout| &layout.form == form)
        .unwrap_or_else(|| panic!("no layout {form:?} in {:#?}", program.c_structs));
    (
        u32::try_from(index).expect("index"),
        &program.c_structs[index],
    )
}

fn field(offset: u32, ty: CField) -> CStructField {
    CStructField { offset, ty }
}

fn construct_reps<'a>(program: &'a Program, tag: &str) -> Vec<&'a ValueRep> {
    all_ops(program)
        .into_iter()
        .filter_map(|op| match op {
            Operation::Construct { tag: own, rep, .. } if own == tag => Some(rep),
            _ => None,
        })
        .collect()
}

#[test]
fn plain_data_structs_get_c_layouts_and_counted_ones_stay_cells() {
    let lowered = compile_sample_source(SOURCE);
    let program = &lowered.program;
    let tagged = |tag: &str| CStructForm::Tagged {
        tag: format!("App.Main.{tag}"),
    };
    let (vec2, vec2_layout) = layout_of(program, &tagged("Vec2.Vec2"));
    assert_eq!(
        (vec2_layout.size, vec2_layout.align, &vec2_layout.fields),
        (
            16,
            8,
            &vec![field(0, CField::Float64), field(8, CField::Float64)]
        )
    );
    let (rect, rect_layout) = layout_of(program, &tagged("Rect.Rect"));
    assert_eq!(
        (rect_layout.size, rect_layout.align, &rect_layout.fields),
        (
            40,
            8,
            &vec![
                field(0, CField::Struct(vec2)),
                field(16, CField::Struct(vec2)),
                field(32, CField::Int8),
            ]
        )
    );
    // record fields in canonical label order, at offsets in written order
    let labels = ["a_second", "m_third", "z_first"]
        .map(String::from)
        .to_vec();
    let (non_alpha, non_alpha_layout) = layout_of(
        program,
        &CStructForm::TaggedRecord {
            tag: "App.Main.NonAlpha.NonAlpha".into(),
            labels,
        },
    );
    assert_eq!(
        (non_alpha_layout.size, &non_alpha_layout.fields),
        (
            24,
            &vec![
                field(8, CField::Float64),
                field(16, CField::Int8),
                field(0, CField::Int32),
            ]
        )
    );
    let (flat, _) = layout_of(
        program,
        &CStructForm::Record {
            name: "App.Main.Flat".into(),
            labels: ["a_second", "z_first"].map(String::from).to_vec(),
        },
    );
    assert!(
        !program
            .c_structs
            .iter()
            .any(|layout| layout.form == tagged("Named.Named")),
        "a struct with a String field keeps the cell"
    );

    assert_eq!(
        construct_reps(program, "App.Main.Vec2.Vec2"),
        vec![&ValueRep::CStruct(vec2); 2]
    );
    assert_eq!(
        construct_reps(program, "App.Main.Rect.Rect"),
        vec![&ValueRep::CStruct(rect)]
    );
    // a tagged record's constructor is a cell around the C record
    assert_eq!(
        construct_reps(program, "App.Main.NonAlpha.NonAlpha"),
        vec![&ValueRep::Cell]
    );
    assert_eq!(
        construct_reps(program, "App.Main.Named.Named"),
        vec![&ValueRep::Cell]
    );
    let ops = all_ops(program);
    let record_reps: Vec<_> = ops
        .iter()
        .filter_map(|op| match op {
            Operation::Record { rep, .. } => Some(*rep),
            _ => None,
        })
        .collect();
    for rep in [ValueRep::CStruct(non_alpha), ValueRep::CStruct(flat)] {
        assert!(record_reps.contains(&rep), "{rep:?} in {record_reps:?}");
    }
    let match_reps: Vec<_> = ops
        .iter()
        .filter_map(|op| match op {
            Operation::Match { rep, .. } => Some(*rep),
            _ => None,
        })
        .collect();
    for rep in [ValueRep::CStruct(rect), ValueRep::CStruct(flat)] {
        assert!(match_reps.contains(&rep), "{rep:?} in {match_reps:?}");
    }

    assert_int_on_all_tiers(&lowered, 42);
}
