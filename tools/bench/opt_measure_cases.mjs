// Self-contained Flick workloads for the #809 / #869 measurement protocol:
// #815 Formula three modes + #869 four-case inlining/specialization matrix.
// Each case exports `run_batch : Int -> Int -> Int` so steady-state inputs are
// supplied strictly after compilation.

export const CASES = [
  {
    name: "formula_closed",
    iters: 4000,
    goFn: "F_Main__run_batch",
    source: `module Main exposing (main, run_batch, price)
import Host
import Int
import List
import Option
import Platform

type Formula = Input | Number Int | Add Formula Formula | Times Formula Formula

eval : Formula -> Int -> Int
let rec eval formula x =
  match formula with
  | Input -> x
  | Number n -> n
  | Add a b -> eval a x + eval b x
  | Times a b -> eval a x * eval b x

price : Int -> Int
let price x = eval (Add (Times Input (Number 3)) (Add (Number 2) (Number 5))) x

run_batch : Int -> Int -> Int
let run_batch _seed iters =
  let mut i = 0
  let mut acc = 0
  while i < iters do
    acc = acc + price 10
    i = i + 1
  acc

main : Unit ->{Host.Console, Host.Arguments; AppError} Unit
let main () =
  let args = Platform.args ()
  let seed = match List.get 0 args with
    | Some s -> Option.with_default 7 (Int.parse s)
    | None -> 7
  let iters = match List.get 1 args with
    | Some s -> Option.with_default 4000 (Int.parse s)
    | None -> 4000
  Platform.stdout_line (show (run_batch seed iters))
`,
  },
  {
    name: "formula_known_dynamic",
    iters: 4000,
    goFn: "F_Main__run_batch",
    source: `module Main exposing (main, run_batch, price)
import Host
import Int
import List
import Option
import Platform

type Formula = Input | Number Int | Add Formula Formula | Times Formula Formula

eval : Formula -> Int -> Int
let rec eval formula x =
  match formula with
  | Input -> x
  | Number n -> n
  | Add a b -> eval a x + eval b x
  | Times a b -> eval a x * eval b x

price : Int -> Int
let price x = eval (Add (Times Input (Number 3)) (Add (Number 2) (Number 5))) x

run_batch : Int -> Int -> Int
let run_batch seed iters =
  let mut i = 0
  let mut acc = 0
  while i < iters do
    acc = acc + price ((seed + i) % 97)
    i = i + 1
  acc

main : Unit ->{Host.Console, Host.Arguments; AppError} Unit
let main () =
  let args = Platform.args ()
  let seed = match List.get 0 args with
    | Some s -> Option.with_default 7 (Int.parse s)
    | None -> 7
  let iters = match List.get 1 args with
    | Some s -> Option.with_default 4000 (Int.parse s)
    | None -> 4000
  Platform.stdout_line (show (run_batch seed iters))
`,
  },
  {
    name: "formula_runtime",
    iters: 4000,
    goFn: "F_Main__run_batch",
    source: `module Main exposing (main, run_batch)
import Host
import Int
import List
import Option
import Platform

type Formula = Input | Number Int | Add Formula Formula | Times Formula Formula

eval : Formula -> Int -> Int
let rec eval formula x =
  match formula with
  | Input -> x
  | Number n -> n
  | Add a b -> eval a x + eval b x
  | Times a b -> eval a x * eval b x

build_formula : Int -> Formula
let build_formula tag =
  if tag == 0 then
    Add (Times Input (Number 3)) (Add (Number 2) (Number 5))
  else
    Times (Add Input (Number 2)) (Number 4)

run_batch : Int -> Int -> Int
let run_batch seed iters =
  let mut i = 0
  let mut acc = 0
  while i < iters do
    let x = (seed + i) % 97
    let tag = (seed + i) % 2
    acc = acc + eval (build_formula tag) x
    i = i + 1
  acc

main : Unit ->{Host.Console, Host.Arguments; AppError} Unit
let main () =
  let args = Platform.args ()
  let seed = match List.get 0 args with
    | Some s -> Option.with_default 7 (Int.parse s)
    | None -> 7
  let iters = match List.get 1 args with
    | Some s -> Option.with_default 4000 (Int.parse s)
    | None -> 4000
  Platform.stdout_line (show (run_batch seed iters))
`,
  },
  {
    name: "matrix_closed",
    iters: 4000,
    goFn: "F_Main__run_batch",
    source: `module Main exposing (main, run_batch, closed_val)
import Host
import Int
import List
import Option
import Platform

closed_val : Int
let closed_val =
  [1, 2, 3, 4, 5]
  |> List.map (_ * 3 + 1)
  |> List.filter (> 5)
  |> List.fold_left (+) 0

run_batch : Int -> Int -> Int
let run_batch _seed iters =
  let mut i = 0
  let mut acc = 0
  while i < iters do
    acc = acc + closed_val
    i = i + 1
  acc

main : Unit ->{Host.Console, Host.Arguments; AppError} Unit
let main () =
  let args = Platform.args ()
  let seed = match List.get 0 args with
    | Some s -> Option.with_default 7 (Int.parse s)
    | None -> 7
  let iters = match List.get 1 args with
    | Some s -> Option.with_default 4000 (Int.parse s)
    | None -> 4000
  Platform.stdout_line (show (run_batch seed iters))
`,
  },
  {
    name: "matrix_known_cb",
    iters: 4000,
    goFn: "F_Main__run_batch",
    source: `module Main exposing (main, run_batch)
import Host
import Int
import List
import Option
import Platform

apply_transform : (Int -> Int) -> Int -> Int
let apply_transform f x = f (x + 5) * 2 + 1

run_batch : Int -> Int -> Int
let run_batch seed iters =
  let mut i = 0
  let mut acc = 0
  while i < iters do
    let x = (seed + i) % 97
    acc = acc + apply_transform (_ * 2 + 1) x
    i = i + 1
  acc

main : Unit ->{Host.Console, Host.Arguments; AppError} Unit
let main () =
  let args = Platform.args ()
  let seed = match List.get 0 args with
    | Some s -> Option.with_default 7 (Int.parse s)
    | None -> 7
  let iters = match List.get 1 args with
    | Some s -> Option.with_default 4000 (Int.parse s)
    | None -> 4000
  Platform.stdout_line (show (run_batch seed iters))
`,
  },
  {
    name: "matrix_opaque_cb",
    iters: 4000,
    goFn: "F_Main__run_batch",
    source: `module Main exposing (main, run_batch)
import Host
import Int
import List
import Option
import Platform

apply_pair : (Int -> Int) -> Int -> Int -> Int
let apply_pair f a b = f a + f b

pick_cb : Int -> Int -> Int
let pick_cb tag = if tag == 0 then (_ * 3 + 1) else (_ * 5 - 2)

run_batch : Int -> Int -> Int
let run_batch seed iters =
  let mut i = 0
  let mut acc = 0
  while i < iters do
    let x = (seed + i) % 97
    let f = pick_cb ((seed + i) % 2)
    acc = acc + apply_pair f x (x + 4)
    i = i + 1
  acc

main : Unit ->{Host.Console, Host.Arguments; AppError} Unit
let main () =
  let args = Platform.args ()
  let seed = match List.get 0 args with
    | Some s -> Option.with_default 7 (Int.parse s)
    | None -> 7
  let iters = match List.get 1 args with
    | Some s -> Option.with_default 4000 (Int.parse s)
    | None -> 4000
  Platform.stdout_line (show (run_batch seed iters))
`,
  },
  {
    name: "matrix_declined",
    iters: 300,
    goFn: "F_Main__run_batch",
    source: `module Main exposing (main, run_batch)
import Host
import Int
import List
import Option
import Platform

sum_with : (Int -> Int) -> Int -> Int -> Int
let rec sum_with f n acc =
  if n <= 0 then acc else sum_with f (n - 1) (acc + f n)

run_batch : Int -> Int -> Int
let run_batch _seed iters =
  let mut i = 0
  let mut acc = 0
  while i < iters do
    acc = acc + sum_with (+ 1) 120 0
    i = i + 1
  acc

main : Unit ->{Host.Console, Host.Arguments; AppError} Unit
let main () =
  let args = Platform.args ()
  let seed = match List.get 0 args with
    | Some s -> Option.with_default 7 (Int.parse s)
    | None -> 7
  let iters = match List.get 1 args with
    | Some s -> Option.with_default 300 (Int.parse s)
    | None -> 300
  Platform.stdout_line (show (run_batch seed iters))
`,
  },
];
