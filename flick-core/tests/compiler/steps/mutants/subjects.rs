//! The functions whose bodies are changed: of a state, of a finite type and of
//! numbers, and a program that prints what they give.

pub const SUBJECTS: &str = r#"
type Light = Red | Green | Blue
  deriving Show

type Box = Box Int Light | Empty
  deriving Show

shown : State -> String
let shown state = match observe state with
  | { phase = Writing; bytes } -> if bytes > 2 then "much" ++ "!" else "few"
  | { phase = Sealed; bytes = 1 } -> "one"
  | { phase = Sealed; bytes = _ } -> "sealed" ++ "?"
  | _ -> ""

sized : State -> (Int, Float)
let sized state =
  let { phase; bytes } = observe state
  let more = bytes * 3 - 7
  (more / 2 + more % 2, if phase == Writing then 3.5 else 7.0 / 2.0 - 0.5)

listed : State -> List Int
let listed state =
  let all = match (observe state).bytes with
    | 0 -> []
    | 1 -> [4]
    | n -> [n, n + 1, 7]
  match all with
  | [] -> [0]
  | [one] -> [one, one]
  | [first, ...rest] -> [first + 10] ++ rest

wide : State -> (BigInt, Int64)
let wide state =
  let bytes = (observe state).bytes
  (if bytes < 2 then 10n * 3n else 1n - 20n, if bytes == 3 then 5i64 + 6i64 else 9i64)

held : State -> { kept : Int; open : Bool }
let held state =
  let base = { kept = (observe state).bytes; open = true }
  if base.kept > 1 then { ...base; open = false } else { ...base; kept = base.kept + 5 }

boxed : State -> Box
let boxed state = match step state Seal with
  | Machine.Accepted _ [] -> Box (observe state).bytes Green
  | Machine.Accepted _ _ -> Empty
  | Machine.Rejected Machine.GuardFailed -> Box 1 Red
  | Machine.Rejected _ -> Box 2 Blue

turned : Light -> Bool -> Light
let turned light on = match (light, on) with
  | (Red, true) -> Green
  | (Green, _) -> if not on then Blue else Red
  | (Blue, false) -> Red
  | (other, _) -> other

agreed : Light -> Bool -> Bool
let agreed light on =
  let same = match light with
    | Red | Blue -> on
    | Green -> not on
  same && (on || light == Red) || light == Blue && not on

between : Int -> Int -> Bool
let between low high = low + 1 <= high && not (high - low > 5) || low == high

nearer : Int -> Int -> Int
let nearer low high = if low * 2 < high + 3 then low - high else high + 1
"#;

pub const MAIN: &str = r"module App.Main exposing (main)

import App.Upload exposing (..)
import Host
import Machine
import Platform

next : State -> Event -> State
let next state event = match step state event with
  | Machine.Accepted after _ -> after
  | Machine.Rejected _ -> state

states : List State
let states =
  let bytes = [[], [One], [Two], [One, Two], [Two, Two]]
  let ends = [[], [Seal], [Seal, Publish], [Seal, Cancel], [Cancel]]
  bytes |> List.flat_map (fun sizes ->
    let filled = sizes |> List.map (Append { size = _ }) |> List.fold_left next initial
    ends |> List.map (List.fold_left next filled))

ints : List Int
let ints = [-2147483648, -7, -1, 0, 1, 2, 3, 5, 6, 2147483646, 2147483647]

pairs : List a -> List b -> List (a, b)
let pairs some others = some |> List.flat_map (fun one -> others |> List.map (one, _))

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let lights = pairs [Red, Green, Blue] [false, true]
  let numbers = pairs ints ints
  Platform.stdout_line (show (List.map shown states))
  Platform.stdout_line (show (List.map sized states))
  Platform.stdout_line (show (List.map listed states))
  Platform.stdout_line (show (List.map wide states))
  Platform.stdout_line (show (List.map held states))
  Platform.stdout_line (show (List.map boxed states))
  Platform.stdout_line (show (lights |> List.map (fun (light, on) -> turned light on)))
  Platform.stdout_line (show (lights |> List.map (fun (light, on) -> agreed light on)))
  Platform.stdout_line (show (numbers |> List.map (fun (low, high) -> between low high)))
  Platform.stdout_line (show (numbers |> List.map (fun (low, high) -> nearer low high)))
";
