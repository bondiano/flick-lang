---
title: "Идиомы, которые взрывают мозг"
description: "Короткие выразительные идиомы Flick для списков, ленивых последовательностей, коиндуктивных потоков, монадического поиска, табличных неподвижных точек и плотных многочленов."
source_hash: "121d04d14102fce0"
---

Эта подборка переносит во Flick классическую страницу HaskellWiki
[Blow your mind](https://wiki.haskell.org/Blow_your_mind). Каждый пример
короткий, самодостаточный и часто показывает несколько способов решить одну
задачу, чтобы стали видны связи между свёртками, развёртками, ленивыми
последовательностями, монадами и классами типов.

Главное отличие проходит через всю страницу: в Haskell списки ленивы по
умолчанию, а во Flick `List` представляет собой строгий плотный массив, тогда
как для ленивых перезапускаемых последовательностей есть встроенный тип `Seq`.
Там, где однострочник на Haskell опирается на неявную ленивость рекурсивного
списка, Flick либо использует `Seq` напрямую, либо делает ленивость явной через
небольшой тип потока `Stream` с отложенным хвостом.

## Операции со списками и строками

### Разбиение по пробелам

Прямой способ использует `String.split` и отбрасывает пустые фрагменты. Тот же
результат можно собрать через `List.unfold` по списку символов или через явный
комбинатор неподвижной точки `fix`:

```flick
words_direct : String -> List String
let words_direct text =
  text
  |> String.split " "
  |> List.filter String.is_non_empty

words_unfold : List String -> List (List String)
let words_unfold chars =
  List.unfold chars (fun remaining ->
    let trimmed = List.drop_while (== " ") remaining
    match trimmed with
    | [] -> None
    | _ ->
      let (word, rest) = List.split_where (== " ") trimmed
      Some (word, List.drop 1 rest)
  )

// Explicit fixed-point combinator for strict functions
fix : ((a -> b) -> a -> b) -> a -> b
let rec fix f x = f (fix f) x

words_fix : List String -> List (List String)
let words_fix =
  fix (fun recurse chars ->
    let trimmed = List.drop_while (== " ") chars
    match trimmed with
    | [] -> []
    | _ ->
      let (word, rest) = List.split_where (== " ") trimmed
      [word] ++ recurse (List.drop 1 rest)
  )
```

Обратите внимание на `fix` в строгом языке: `fix f` принимает аргумент `x` явно
(`let rec fix f x = f (fix f) x`), чтобы рекурсивный вызов ждал аргумента, а не
зацикливался сразу при вычислении.

### Разделение на две чередующиеся подпоследовательности

Из `[1, 2, 3, 4, 5, 6, 7]` нужно получить `([1, 3, 5, 7], [2, 4, 6])`. Правая
свёртка на каждом шаге меняет два аккумулятора местами; другие варианты:
пронумеровать элементы и разделить по чётности индекса, либо нарезать на пары и
транспонировать:

```flick
split_alt_fold : List a -> (List a, List a)
let split_alt_fold = List.fold_right (fun x (left, right) -> ([x] ++ right, left)) ([], []) _

split_alt_indexed : List a -> (List a, List a)
let split_alt_indexed xs =
  let indexed = List.map_indexed (fun i x -> (i, x)) xs
  let (evens, odds) = List.partition (fun (i, _) -> i % 2 == 0) indexed
  (List.map (fun (_, x) -> x) evens, List.map (fun (_, x) -> x) odds)

split_alt_chunks : List a -> (List a, List a)
let split_alt_chunks xs =
  let pairs =
    List.unfold xs (fun rest ->
      if List.is_empty rest then None else Some (List.split_at 2 rest)
    )
  List.fold_right
    (fun chunk (evens, odds) ->
      match chunk with
      | [a, b] -> ([a] ++ evens, [b] ++ odds)
      | [a] -> ([a] ++ evens, odds)
      | _ -> (evens, odds)
    )
    ([], [])
    pairs
```

### Разбиение на блоки длины N

Во Flick функции `List.chunks_of` и `Seq.chunks` уже встроены, а связка
`List.unfold` с `List.split_at` выражает тот же приём вручную. Небольшой
помощник `ensure` обобщает проверку условия на любую монаду с `Alternative`:

```flick
ensure : (Monad m, Alternative m) => (a -> Bool) -> a -> m a
let ensure ok value = do {
  if ok value
  pure value
}

chunks_unfold : Int -> List a -> List (List a)
let chunks_unfold size xs =
  List.unfold xs (fun rest ->
    let (chunk, more) = List.split_at size rest
    ensure (fun (c, _) -> not (List.is_empty c)) (chunk, more)
  )

chunks_seq : Int -> List a -> List (List a)
let chunks_seq size xs =
  xs
  |> Seq.of_list
  |> Seq.chunks size
  |> Seq.to_list
```

### Сортировка по ключу и преобразование Шварца

`List.sort_with` сортирует по проекции напрямую. Если вычисление ключа дорогое,
вычислите ключ для каждого элемента один раз, отсортируйте пары и затем
отбросьте ключи: это классическое преобразование Шварца.

```flick
by_length : List String -> List String
let by_length = List.sort_with String.length

schwartzian : Ord k => (a -> k) -> List a -> List a
let schwartzian key xs =
  xs
  |> List.map (fun x -> (key x, x))
  |> List.sort_with (fun (k, _) -> k)
  |> List.map (fun (_, x) -> x)
```

### Соседние элементы, поиск подсписка и разбиение по длинам

Соседей удобно сравнивать, соединяя список с его хвостом или проходя скользящим
окном ширины 2. Поиск подсписка опирается на `List.extend`, который применяет
функцию ко всем непустым суффиксам списка. Разбиение на несколько кусков по
списку длин укладывается в один `List.map_accum`:

```flick
// Comparing adjacent elements: [1, 3, 2, 5] -> [true, false, true]
rises : Ord a => List a -> List Bool
let rises xs =
  match List.tail xs with
  | None -> []
  | Some rest -> List.zip_with rest (<) xs

rises_window : Ord a => List a -> List Bool
let rises_window xs =
  xs
  |> List.window 2
  |> List.filter_map (fun pair ->
    match pair with
    | [a, b] -> Some (a < b)
    | _ -> None
  )

// Suffix-based sublist search using List.extend
starts_with_list : Eq a => List a -> List a -> Bool
let starts_with_list prefix xs =
  List.length prefix <= List.length xs
    && List.all identity (List.zip_with xs (==) prefix)

is_sublist : Eq a => List a -> List a -> Bool
let is_sublist needle haystack =
  if List.is_empty needle then
    true
  else
    List.any identity (List.extend (starts_with_list needle) haystack)

// Multiple split_ats: split_ats [2, 5, 0, 3] [1..15]
split_ats : List Int -> List a -> List (List a)
let split_ats sizes xs =
  let (tail, parts) =
    List.map_accum
      xs
      (fun remaining n ->
        let (front, back) = List.split_at n remaining
        (back, front)
      )
      sizes
  parts ++ [tail]
```

### Частотное распределение (гистограмма)

Посчитать вхождения можно свёрткой в `OrderedMap` или через сортировку,
группировку подряд идущих равных элементов и длину каждой группы:

```flick
import NonEmpty
import OrderedMap

histogram_map : Ord a => List a -> List (a, Int)
let histogram_map xs =
  let counts =
    List.fold_left
      (fun acc x ->
        let next =
          match OrderedMap.get x acc with
          | Some n -> n + 1
          | None -> 1
        OrderedMap.insert x next acc
      )
      OrderedMap.empty
      xs
  Seq.to_list (OrderedMap.to_seq counts)

histogram_group : Ord a => List a -> List (a, Int)
let histogram_group xs =
  xs
  |> List.sort
  |> List.group
  |> List.map (fun run -> (NonEmpty.head run, NonEmpty.length run))
```

### Многомерный `zip_with`

Поскольку `List.zip_with` принимает второй список и функцию объединения до
первого списка, подъём на двумерные и трёхмерные матрицы требует лишь одного
дополнительного уровня вложенности на каждую размерность:

```flick
zip_2d_with : (a -> b -> c) -> List (List a) -> List (List b) -> List (List c)
let zip_2d_with f rows_a rows_b =
  List.zip_with rows_b (fun a b -> List.zip_with b f a) rows_a

zip_3d_with :
  (a -> b -> c) ->
  List (List (List a)) ->
  List (List (List b)) ->
  List (List (List c))
let zip_3d_with f cube_a cube_b =
  List.zip_with cube_b (zip_2d_with f) cube_a
```

## Математические последовательности и ленивые потоки

Модуль `Seq` поддерживает бесконечные последовательности напрямую (`Seq.from`,
`Seq.iterate`, `Seq.unfold`, `Seq.scan`), а потребляются они по требованию
функциями `Seq.take`, `Seq.take_while`, `Seq.first` или `Seq.find`.

### Факториал, степени двойки, числа Фибоначчи и треугольник Паскаля

```flick
// Factorial 6 = 720
fac_product : Int -> Int
let fac_product n = List.product (List.range 1 (n + 1))

fac_fold : Int -> Int
let fac_fold n = List.fold_left (*) 1 (List.range 1 (n + 1))

fac_scan : Int -> Option Int
let fac_scan n =
  Seq.from 1
  |> Seq.scan (*) 1
  |> Seq.drop n
  |> Seq.first

// Powers of two: 1, 2, 4, 8, 16, ...
powers_of_two : Seq Int
let powers_of_two = Seq.iterate (* 2) 1

powers_of_two_unfold : Seq Int
let powers_of_two_unfold = Seq.unfold (fun z -> Some (z, 2 * z)) 1

// Fibonacci: 0, 1, 1, 2, 3, 5, 8, 13, ...
fibs_seq : Seq Int
let fibs_seq = Seq.unfold (fun (a, b) -> Some (a, (b, a + b))) (0, 1)

// Pascal's triangle: [[1], [1, 1], [1, 2, 1], [1, 3, 3, 1], ...]
pascal_seq : Seq (List Int)
let pascal_seq =
  Seq.iterate
    (fun row -> List.zip_with (row ++ [0]) (+) ([0] ++ row))
    [1]
```

### Коиндуктивные потоки: простые числа, числа Хэмминга и рациональные числа

Самые знаменитые однострочники Haskell «завязывают ленивый узел» на бесконечном
списке: `fibs = 0 : 1 : zipWith (+) fibs (tail fibs)`, решето Эратосфена, числа
Хэмминга и перечисление Калкина-Уилфа для всех положительных рациональных чисел.

В строгом языке ту же самую алгебру даёт конструктор потока `Stream` с
отложенным хвостом `Unit -> Stream a`. Каждый шаг вычисляет следующий элемент
только при явном вызове хвоста:

```flick
type Stream a = Cons a (Unit -> Stream a)

take_stream : Int -> Stream a -> List a
let rec take_stream n s =
  if n <= 0 then
    []
  else
    match s with
    | Cons x rest -> [x] ++ take_stream (n - 1) (rest ())

map_stream : (a -> b) -> Stream a -> Stream b
let rec map_stream f (Cons x rest) = Cons (f x) (fun () -> map_stream f (rest ()))

filter_stream : (a -> Bool) -> Stream a -> Stream a
let rec filter_stream p (Cons x rest) =
  if p x then Cons x (fun () -> filter_stream p (rest ())) else filter_stream p (rest ())

from_stream : Int -> Stream Int
let rec from_stream n = Cons n (fun () -> from_stream (n + 1))

zip_with_stream : (a -> b -> c) -> Stream a -> Stream b -> Stream c
let rec zip_with_stream f (Cons x rx) (Cons y ry) =
  Cons (f x y) (fun () -> zip_with_stream f (rx ()) (ry ()))

tail_stream : Stream a -> Stream a
let tail_stream (Cons _ rest) = rest ()

// Self-referential Fibonacci stream
fibs_stream : Unit -> Stream Int
let rec fibs_stream () =
  Cons 0 (fun () ->
    Cons 1 (fun () -> zip_with_stream (+) (fibs_stream ()) (tail_stream (fibs_stream ())))
  )

// Trial-division primes
primes_trial : Unit -> Stream Int
let primes_trial () =
  sieve : Stream Int -> Stream Int
  let rec sieve (Cons p xs) =
    Cons p (fun () -> sieve (filter_stream (fun n -> n % p != 0) (xs ())))
  sieve (from_stream 2)

// Ordered stream difference and Sieve of Eratosthenes
diff_stream : Stream Int -> Stream Int -> Stream Int
let rec diff_stream (Cons x rx) (Cons y ry) =
  if x < y then
    Cons x (fun () -> diff_stream (rx ()) (Cons y ry))
  else if x > y then
    diff_stream (Cons x rx) (ry ())
  else
    diff_stream (rx ()) (ry ())

multiples_from : Int -> Int -> Stream Int
let rec multiples_from start step =
  Cons start (fun () -> multiples_from (start + step) step)

primes_eratosthenes : Unit -> Stream Int
let primes_eratosthenes () =
  sieve : Stream Int -> Stream Int
  let rec sieve (Cons p xs) =
    Cons p (fun () -> sieve (diff_stream (xs ()) (multiples_from (p * p) p)))
  sieve (from_stream 2)

// Ordered merge without duplicates, and Hamming numbers (2^i * 3^j * 5^k)
union_stream : Stream Int -> Stream Int -> Stream Int
let rec union_stream (Cons x rx) (Cons y ry) =
  if x < y then
    Cons x (fun () -> union_stream (rx ()) (Cons y ry))
  else if x > y then
    Cons y (fun () -> union_stream (Cons x rx) (ry ()))
  else
    Cons x (fun () -> union_stream (rx ()) (ry ()))

hamming : Unit -> Stream Int
let rec hamming () =
  Cons 1 (fun () ->
    let s2 = map_stream (* 2) (hamming ())
    let s3 = map_stream (* 3) (hamming ())
    let s5 = map_stream (* 5) (hamming ())
    union_stream s2 (union_stream s3 s5)
  )
```

Все положительные рациональные числа без повторов можно перечислить через
рекуррентную формулу Гиббонса, Лестера и Бёрда (последовательность
Калкина-Уилфа `1/1, 1/2, 2/1, 1/3, 3/2, 2/3, 3/1, ...`) прямо поверх
`Seq.iterate`:

```flick
// Positive rationals as reduced (numerator, denominator) pairs:
// (1, 1), (1, 2), (2, 1), (1, 3), (3, 2), (2, 3), (3, 1), ...
rationals : Seq (Int, Int)
let rationals =
  Seq.iterate
    (fun (p, q) ->
      let whole = p / q
      let rem = p % q
      (q, whole * q + q - rem)
    )
    (1, 1)

first_ten_rationals : List (Int, Int)
let first_ten_rationals = Seq.to_list (Seq.take 10 rationals)
```

## Магия монад и `do`

Прелюдия Flick даёт экземпляры `Functor`, `Applicative`, `Monad` и
`Alternative` для `Option`, `List`, `Seq` и `Result` (и `Monad` для `Eff r e`),
а блок `do { ... }` раскрывается напрямую в `flat_map`, `map2` (`and`) и
фильтры `Alternative` (`if cond`).

### Декартовы произведения, булеан и применение списка функций

```flick
// Sequence a list of applicative/monadic values into a list inside `m`
sequence_m : Applicative m => List (m a) -> m (List a)
let sequence_m =
  List.fold_right (fun action acc -> map2 (fun x xs -> List.append [x] xs) action acc) (pure []) _

// All combinations across N lists: [["a", "c"], ["a", "d"], ["b", "c"], ["b", "d"]]
combinations : List (List String)
let combinations = sequence_m [["a", "b"], ["c", "d"]]

// Equivalent with `do` and list comprehension
combinations_do : List (String, String)
let combinations_do = do {
  x <- ["1", "2"]
  y <- ["4", "5"]
  pure (x, y)
}

combinations_for : List (String, String)
let combinations_for = [for x <- ["1", "2"]; y <- ["4", "5"] yield (x, y)]

// Apply a list of functions to one argument: [true, false]
apply_all : a -> List (a -> b) -> List b
let apply_all x fs = List.map (_ x) fs

is_even : Int -> Bool
let is_even n = n % 2 == 0

is_odd : Int -> Bool
let is_odd n = n % 2 != 0

parity_of_four : List Bool
let parity_of_four = apply_all 4 [is_even, is_odd]

// Powerset (all subsequences) via monadic filter_m over the List monad!
filter_m : Monad m => (a -> m Bool) -> List a -> m (List a)
let rec filter_m pred xs =
  match xs with
  | [] -> pure []
  | [x, ...rest] -> do {
    keep <- pred x
    map (fun ys -> if keep then List.append [x] ys else ys) (filter_m pred rest)
  }

powerset : List a -> List (List a)
let powerset = filter_m (fun _ -> [true, false])
```

Посмотрите на `powerset`: функция `filter_m` ничего не знает о подмножествах.
Передавая `fun _ -> [true, false]` в монаде `List`, мы разветвляем каждый
элемент на «взять» и «пропустить», а `flat_map` собирает все ветви в полный
булеан.

### Композиция функций, поднятие операций, `join` и отбор в `for`

```flick
// Forward function pipeline over a list of transforms
pipe_all : List (a -> a) -> a -> a
let pipe_all fs x = List.fold_left (fun acc f -> f acc) x fs

pipeline_result : Int
let pipeline_result = pipe_all [(* 3), (+ 1)] 2

// Lifting functions into a monad / applicative
added_option : Option Int
let added_option = map2 (+) (Some 4) (Some 2)

// Lifting a binary operation over two functions that share one argument
lift_fn2 : (b -> c -> d) -> (a -> b) -> (a -> c) -> a -> d
let lift_fn2 op f g x = op (f x) (g x)

even_and_positive : Int -> Bool
let even_and_positive = lift_fn2 (fun a b -> a && b) (fun n -> n % 2 == 0) (> 0)

// Passing the same argument twice (the Reader/function `join`)
dup_apply : (a -> a -> b) -> a -> b
let dup_apply f x = f x x

double : Int -> Int
let double = dup_apply (+)

// Running sum with List.map_accum: (55, [1, 3, 6, 10, 15, 21, 28, 36, 45, 55])
running_sums : (Int, List Int)
let running_sums = List.map_accum 0 (fun acc n -> (acc + n, acc + n)) (List.range 1 11)

// Filtering `Some` values directly in a `for` comprehension
only_somes : List (Option Int) -> List Int
let only_somes xs = [for Some x <- xs yield x]
```

### Скачущие всадники

Классическая задача со страницы *Blow your mind*: на круговой дорожке есть
единственное место, где всадники могут обгонять друг друга (сколько угодно
всадников одновременно). Могут ли `n` всадников безостановочно скакать с
разными постоянными скоростями так, чтобы любой обгон случался только в этой
точке?

Если положить скорость самого быстрого всадника равной `1`, а остальных равными
`s / (s + 1)`, двое всадников с параметрами `a < b` встречаются только в точке
обгона, когда `b - a` делит `a * (a + 1)`. Пошаговое расширение кандидатов в
монаде `List` находит наборы скоростей для `2, 3, ...` всадников:

```flick
// Suffixes of a list, longest first (including [])
tails : List a -> List (List a)
let tails xs =
  let n = List.length xs
  List.initialize (n + 1) (List.drop _ xs)

// Extend one search state: (candidate suffix lists, chosen speeds so far)
extend_horsemen : (List (List Int), List Int) -> List (List (List Int), List Int)
let extend_horsemen (candidates, chosen) = do {
  branch <- candidates
  match branch with
  | [] -> nothing
  | [a, ...rest] ->
    let compatible = List.filter (fun b -> (a * (a + 1)) % (b - a) == 0) rest
    pure (tails compatible, [a] ++ chosen)
}

format_speeds : List Int -> String
let format_speeds chosen =
  let parts = List.map (fun s -> "\{s}/\{s + 1}") (List.reverse chosen)
  String.join " " (["1"] ++ parts)

horsemen_solutions : Int -> Int -> Option String
let horsemen_solutions max_param count =
  let initial = [(tails (List.range 1 (max_param + 1)), [])]
  step : Int -> List (List (List Int), List Int) -> List (List (List Int), List Int)
  let rec step k states =
    if k <= 0 then states else step (k - 1) (flat_map extend_horsemen states)
  match List.head (step (count - 1) initial) with
  | Some (_, chosen) -> Some (format_speeds chosen)
  | None -> None
```

## Другие идиомы

### Аналог лисповского `cond` и проверка конструктора

Охранные условия в `match () with` дают многоветвевой выбор без вложенных
`if`/`else`, а табличный `cond_list` берёт первую ветвь с истинным условием:

```flick
cond_match : Int -> String
let cond_match n =
  match () with
  | () when n < 0 -> "negative"
  | () when n == 0 -> "zero"
  | () -> "positive"

cond_list : List (Bool, a) -> a -> a
let cond_list branches fallback =
  List.fold_right (fun (ok, value) rest -> if ok then value else rest) fallback branches

// Constructor check independent of payload shape
is_some_shape : Option a -> Bool
let is_some_shape = fun
  | Some _ -> true
  | None -> false
```

### Магия электронных таблиц (`loeb`)

Одна из самых остроумных идиом HaskellWiki называется `loeb`: электронная
таблица задаётся списком формул, где каждая формула получает целиком вычисленную
таблицу и вычисляет собственную ячейку.

В строгом Flick представление каждой вычисленной ячейки функцией-отсрочкой
`Unit -> a` позволяет ячейкам ссылаться друг на друга по индексу (включая ссылки
вперёд, пока нет циклов):

```flick
loeb : List (List (Unit -> a) -> a) -> List (Unit -> a)
let loeb formulas =
  go : Unit -> List (Unit -> a)
  let rec go () = List.map (fun formula -> fun () -> formula (go ())) formulas
  go ()

cell_at : Int -> a -> List (Unit -> a) -> a
let cell_at index fallback sheet =
  match List.get index sheet with
  | Some thunk -> thunk ()
  | None -> fallback

// Cell 0 reads cell 5 (17); cell 1 is 3; cell 2 sums cells 0 and 1 (20);
// cell 3 doubles cell 2 (40); cell 4 is the sheet length (6); cell 5 is 17.
spreadsheet_values : List Int
let spreadsheet_values =
  let sheet =
    loeb [
      fun s -> cell_at 5 0 s,
      fun _ -> 3,
      fun s -> cell_at 0 0 s + cell_at 1 0 s,
      fun s -> cell_at 2 0 s * 2,
      fun s -> List.length s,
      fun _ -> 17,
    ]
  List.map (_ ()) sheet
```

Вычисление `spreadsheet_values` даёт `[17, 3, 20, 40, 6, 17]`.

## Многочлены

В общей алгебре многочлены над кольцом складывают, вычитают, меняют им знак и
перемножают точно так же, как числа. Если хранить коэффициенты в порядке
возрастания степеней `x` списком `[c0, c1, c2, ...]`, то `[f, ...fs]` означает
`f + x * fs`.

Отсюда сразу получаются два алгебраических тождества:

```text
(f + x*fs) + (g + x*gs) = (f + g) + x*(fs + gs)
(f + x*fs) * (g + x*gs) = f*g + x*(f*gs + fs*(g + x*gs))
```

Во Flick встроенный класс `Numeric` закрыт (`FLICK-C012`), поэтому мы объявляем
небольшой класс `Ring` с операциями `zero`, `one`, `add`, `neg` и `mul`, а затем
реализуем `Ring` для `Poly a`:

```flick
class Ring a =
  zero : a
  one : a
  add : a -> a -> a
  neg : a -> a
  mul : a -> a -> a

instance Ring Int =
  let zero = 0
  let one = 1
  let add x y = x + y
  let neg x = 0 - x
  let mul x y = x * y

type Poly a = Poly (List a)
  deriving Eq, Show

add_coeffs : Ring a => List a -> List a -> List a
let rec add_coeffs xs ys =
  match (xs, ys) with
  | (fs, []) -> fs
  | ([], gs) -> gs
  | ([f, ...fs], [g, ...gs]) -> [add f g] ++ add_coeffs fs gs

mul_coeffs : Ring a => List a -> List a -> List a
let rec mul_coeffs xs ys =
  match (xs, ys) with
  | ([], _) -> []
  | (_, []) -> []
  | ([f, ...fs], [g, ...gs]) ->
    let scaled_gs = List.map (mul f) gs
    let shifted = add_coeffs scaled_gs (mul_coeffs fs ([g] ++ gs))
    [mul f g] ++ shifted

instance Ring a => Ring (Poly a) =
  let zero = Poly []
  let one = Poly [one]
  let add (Poly xs) (Poly ys) = Poly (add_coeffs xs ys)
  let neg (Poly xs) = Poly (List.map neg xs)
  let mul (Poly xs) (Poly ys) = Poly (mul_coeffs xs ys)

// Integer exponentiation comes for free for any Ring!
pow_ring : Ring a => a -> Int -> a
let rec pow_ring base n =
  if n <= 0 then
    one
  else if n % 2 == 0 then
    let half = pow_ring base (n / 2)
    mul half half
  else
    mul base (pow_ring base (n - 1))

// (1 + x)^3 = 1 + 3x + 3x^2 + x^3  -->  Poly [1, 3, 3, 1]
binomial_cube : Poly Int
let binomial_cube = pow_ring (Poly [1, 1]) 3

// Pascal's triangle as powers of (1 + x)
pascal_via_poly : Seq (Poly Int)
let pascal_via_poly = Seq.map (pow_ring (Poly [1, 1])) (Seq.from 0)
```

В `add_coeffs` и `mul_coeffs` нет ни индексации, ни подсчёта степеней, а
благодаря универсальному `pow_ring` вызов `pow_ring (Poly [1, 1]) n` сразу
выдаёт `n`-ю строку треугольника Паскаля.

## Что читать дальше

- [Алгебра многочленов](../add-polynomials/): разреженные многочлены как
  упорядоченные пары `(степень, коэффициент)`.
- [Числа Пеано](../peano-numbers/): унарная арифметика на уровне значений, в
  классах типов и через `type let rec`.
- [Задача о ходе коня](../the-knights-tour/): поиск с возвратом через `List`,
  алгебраические эффекты `abort` и ленивый `Seq`.
- [Всё о монадах](../all-about-monads/): полный разбор `Monad`, `Alternative`,
  нотации `do` и трансформеров монад во Flick.
- [Blow your mind](https://wiki.haskell.org/Blow_your_mind): оригинальная
  страница на HaskellWiki.
