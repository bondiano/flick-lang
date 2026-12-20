---
title: "Числа Пеано"
description: "Представление натуральных чисел через Zero и Succ на уровне значений, в двунаправленных отношениях классов типов, в type let rec с доказательствами и в ленивом подсчёте."
source_hash: "c71d8448d7df0ece"
---

**Числа Пеано** задают натуральные числа с помощью одного лишь нуля и
конструктора следующего числа. Эта глава переносит во Flick статью HaskellWiki
[Peano numbers](https://wiki.haskell.org/Peano_numbers), разбирая унарную
арифметику на уровне значений, через классы типов с функциональными
зависимостями, через завершающиеся функции на уровне типов с проверяемыми
доказательствами и в виде ленивых счётчиков для последовательностей.

## Числа Пеано как значения

Объявим алгебраический тип с двумя конструкторами:

```flick
type Peano =
  | Zero
  | Succ Peano
  deriving Eq, Ord, Show

add : Peano -> Peano -> Peano
let rec add a b =
  match a with
  | Zero -> b
  | Succ n -> Succ (add n b)

mul : Peano -> Peano -> Peano
let rec mul a b =
  match a with
  | Zero -> Zero
  | Succ n -> add b (mul n b)

sub : Peano -> Peano -> Option Peano
let rec sub a b =
  match (a, b) with
  | (n, Zero) -> Some n
  | (Zero, Succ _) -> None
  | (Succ m, Succ n) -> sub m n

to_int : Peano -> Int
let rec to_int = fun
  | Zero -> 0
  | Succ n -> 1 + to_int n

from_int : Int -> Peano
let rec from_int n = if n <= 0 then Zero else Succ (from_int (n - 1))

two : Peano
let two = Succ (Succ Zero)

three : Peano
let three = Succ two

five : Int
let five = to_int (add two three)
```

Здесь `Zero` имеет тип `Peano`, а `Succ` имеет тип `Peano -> Peano`. Ноль
записывается как `Zero`, единица как `Succ Zero`, двойка как `Succ (Succ Zero)`
и так далее. По унарным значениям легко рассуждать структурной индукцией, но для
обычных вычислений они слишком громоздки по сравнению с `Int` и `BigInt`.
Поэтому чаще всего кодировка Пеано раскрывается на **уровне типов**.

## Числа Пеано как типы

Во Flick есть два взаимодополняющих способа вычислять числа Пеано на уровне
типов: открытые **отношения в классах типов** (как в Haskell с функциональными
зависимостями) и замкнутые **функции на уровне типов** (`kind`, `type let rec`
и встроенный кинд `Nat`).

### Отношения и функциональные зависимости

Объявим номинальные типы `Z` (ноль) и `S a` (следующее число) и свяжем их
многопараметрическим классом типов:

```flick
type Z = Z
type S a = S a

class Add a b ab | a b -> ab =
  add_peano : a -> b -> ab

instance Add Z b b =
  let add_peano Z b = b

instance Add a b ab => Add (S a) b (S ab) =
  let add_peano (S a) b = S (add_peano a b)

one : S Z
let one = S Z

two : S (S Z)
let two = S (S Z)

three : S (S (S Z))
let three = add_peano one two
```

Функциональная зависимость `| a b -> ab` говорит компилятору, что пара `a` и
`b` однозначно определяет сумму `ab`.

Поскольку класс типов выражает **отношение**, а не однонаправленную функцию,
добавление второй функциональной зависимости `a ab -> b` даёт **вычитание на
уровне типов** из тех же двух экземпляров:

```flick
type Z = Z
type S a = S a

class Add a b ab | a b -> ab, a ab -> b =
  add_peano : a -> b -> ab

instance Add Z b b =
  let add_peano Z b = b

instance Add a b ab => Add (S a) b (S ab) =
  let add_peano (S a) b = S (add_peano a b)

// Knowing `a` and `ab`, the checker deduces `b` uniquely!
type Proxy a = Proxy

diff_proxy : Add a b ab => Proxy a -> Proxy ab -> Proxy b
let diff_proxy _ _ = Proxy

// 3 - 1 = 2 at the type level
three_minus_one : Proxy (S (S Z))
let three_minus_one = diff_proxy (Proxy : Proxy (S Z)) (Proxy : Proxy (S (S (S Z))))
```

Попытка вычислить невозможное вычитание вроде `1 - 3` не находит экземпляра и
отвергается на этапе компиляции с кодом `FLICK-C001`:

```flick fail C001
# type Z = Z
# type S a = S a
# class Add a b ab | a b -> ab, a ab -> b =
#   add_peano : a -> b -> ab
# instance Add Z b b =
#   let add_peano Z b = b
# instance Add a b ab => Add (S a) b (S ab) =
#   let add_peano (S a) b = S (add_peano a b)
# type Proxy a = Proxy
# diff_proxy : Add a b ab => Proxy a -> Proxy ab -> Proxy b
# let diff_proxy _ _ = Proxy
impossible_sub : Proxy Z
let impossible_sub = diff_proxy (Proxy : Proxy (S (S (S Z)))) (Proxy : Proxy (S Z))
```

### Функциональная арифметика Пеано через `kind`, `type let rec` и `proof`

Во Flick необязательно кодировать натуральные числа как значения кинда `Type`,
когда нужны прямые вычисления. Собственный `kind` отделяет индексы Пеано от
обычных типов, `type let rec` вычисляет их напрямую, а `proof` проверяет
равенства в ядре доказательств:

```flick
kind PNat = PZ | PS PNat

type PAdd : PNat -> PNat -> PNat
type let rec PAdd a b =
  match a with
  | PZ -> b
  | PS n -> PS (PAdd n b)

type PMul : PNat -> PNat -> PNat
type let rec PMul a b =
  match a with
  | PZ -> PZ
  | PS n -> PAdd b (PMul n b)

type Tag (n : PNat) = Tag

type P2 : PNat
type let P2 = PS (PS PZ)

type P3 : PNat
type let P3 = PS (PS (PS PZ))

type P6 : PNat
type let P6 = PS (PS (PS (PS (PS (PS PZ)))))

proof two_times_three where same_type (Tag (PMul P2 P3)) (Tag P6) = refl
```

Для повседневных индексированных типов во Flick встроен кинд `Nat` со структурой
Пеано (`0` и `Succ m`, а также `+`, `*` и `-`), который естественно сочетается
с GADT вроде вектора фиксированной длины `Vec`:

```flick
type Vec (n : Nat) a =
  | VNil : Vec 0 a
  | VCons a (Vec m a) : Vec (Succ m) a

head_vec : forall n a. Vec (Succ n) a -> a
let head_vec = fun
  | VCons x _ -> x

three_items : Vec 3 Int
let three_items = VCons 1 (VCons 2 (VCons 3 VNil))

first_item : Int
let first_item = head_vec three_items
```

Передача `VNil` в `head_vec` приводит к ошибке типов (`FLICK-T003`), так как `0`
не может совпасть с `Succ n`:

```flick fail T003
# type Vec (n : Nat) a =
#   | VNil : Vec 0 a
#   | VCons a (Vec m a) : Vec (Succ m) a
# head_vec : forall n a. Vec (Succ n) a -> a
# let head_vec = fun
#   | VCons x _ -> x
bad_head : Int
let bad_head = head_vec VNil
```

## Применения

### Ленивый подсчёт

В Haskell проверка `length xs == 0` обходит весь связный список, хотя уже по
первому узлу ясно, что список не пуст, а сравнение `length xs == length ys`
проходит оба списка до конца, даже если в первом два элемента, а второй
бесконечен. Ленивые числа Пеано решают обе проблемы: сравнение двух ленивых
длин шагает синхронно и останавливается, как только более короткое число доходит
до `Zero`.

Во Flick `List` представляет собой плотный массив, и `List.length` работает за
`O(1)`, поэтому похожая ситуация возникает на **ленивых последовательностях**
(`Seq a`), которые могут быть сколь угодно длинными или бесконечными. Если
поместить в конструктор `LSucc` отложенную функцию, получится явный тип
`LazyPeano`, запрашивающий ровно столько элементов, сколько нужно:

```flick
type LazyPeano =
  | LZero
  | LSucc (Unit -> LazyPeano)

// Count a sequence lazily, pulling one element per LSucc forced.
// Here we step via a small lazy cursor over a List or Seq prefix.
type Cursor a =
  | Done
  | Next a (Unit -> Cursor a)

cursor_from_list : List a -> Cursor a
let rec cursor_from_list = fun
  | [] -> Done
  | [x, ...rest] -> Next x (fun () -> cursor_from_list rest)

lazy_length : Cursor a -> LazyPeano
let rec lazy_length = fun
  | Done -> LZero
  | Next _ rest -> LSucc (fun () -> lazy_length (rest ()))

// Equality stops as soon as the shorter Peano reaches LZero!
eq_lazy : LazyPeano -> LazyPeano -> Bool
let rec eq_lazy a b =
  match (a, b) with
  | (LZero, LZero) -> true
  | (LSucc next_a, LSucc next_b) -> eq_lazy (next_a ()) (next_b ())
  | _ -> false

// Check whether a lazy count is at least `n` without counting further
at_least : Int -> LazyPeano -> Bool
let rec at_least n count =
  if n <= 0 then
    true
  else
    match count with
    | LZero -> false
    | LSucc next -> at_least (n - 1) (next ())

// An infinite sequence of ones still has a valid LazyPeano length:
ones_cursor : Unit -> Cursor Int
let rec ones_cursor () = Next 1 ones_cursor

// Terminates after inspecting only 3 elements!
not_length_two : Bool
let not_length_two =
  eq_lazy (lazy_length (cursor_from_list [10, 20])) (lazy_length (ones_cursor ()))

has_at_least_five : Bool
let has_at_least_five = at_least 5 (lazy_length (ones_cursor ()))
```

`not_length_two` возвращает `false`, прочитав всего три элемента из бесконечного
`ones_cursor ()`, а `has_at_least_five` возвращает `true` за пять шагов.

### Решение уравнений и пороговые проверки

Тот же приём («считать только до малого порога») встречается в решателях систем
уравнений и ограничений, таких как библиотека `unique-logic` в Haskell: уравнение
с несколькими переменными можно решить, как только число *неизвестных*
переменных падает до **единицы** (`Succ Zero`). Проверка `unknowns == Succ Zero`
на ленивом числе Пеано останавливается, как только встретились две неизвестные,
и не тратит время на подсчёт остальных.

Во Flick такую же пороговую проверку можно записать через `at_least 2` на
`LazyPeano` или прямо поверх ленивой последовательности `Seq` через `Seq.take 2`:

```flick
has_single_unknown : Seq Bool -> Bool
let has_single_unknown is_unknown =
  let first_two =
    is_unknown
    |> Seq.filter identity
    |> Seq.take 2
    |> Seq.to_list
  List.length first_two == 1
```

## Что читать дальше

- [GADT для чайников](../gadts-for-dummies/): как связаны `type let`, классы
  типов и GADT.
- [Примеры вычислений на уровне типов](../type-level-examples/): запускаемые
  проекты с `SNat`, `Vec` и проверяемыми доказательствами.
- [Доказательства](../../reference/proofs/): `proof`, `same_type` и `refl`.
- [Peano numbers](https://wiki.haskell.org/Peano_numbers): оригинальная статья
  на HaskellWiki.
