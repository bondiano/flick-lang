---
title: "GADT для чайников"
description: "Разбираем GADT шаг за шагом: от псевдонимов типов через функции на уровне типов и классы типов к конструкторам, которые сами задают свой результирующий тип."
source_hash: "33f574953514f30a"
---

Обобщённые алгебраические типы данных (GADT) поначалу кажутся загадочными: те,
кто их уже понял, считают идею очевидной, а один лишь синтаксис редко объясняет,
*почему* это работает. Как только вы начнёте смотреть на объявление `type` как
на функцию из типов в конструкторы данных, вся картина встанет на свои места.

Эта глава переносит во Flick ментальную модель классического руководства
[GADTs for dummies](https://wiki.haskell.org/GADTs_for_dummies). Мы пройдём
путь шаг за шагом: от обычных псевдонимов типов через функции на уровне типов и
классы типов к GADT. За практическими приёмами (фантомными маркерами состояний,
свидетелями типа результата, экзистенциальными контейнерами, типизированными
событиями FFI и индексами строк) обращайтесь к
[справочнику по GADT](../../reference/gadts/).

## Функции над типами

Объявление `type` задаёт сразу и **конструктор типа**, и один или несколько
**конструкторов данных**. Например:

```flick
type Either a b =
  | Left a
  | Right b
```

Здесь объявлен конструктор типа `Either` и два конструктора данных: `Left` и
`Right`. Обычные функции работают со значениями, собранными конструкторами
данных:

```flick
# type Either a b =
#   | Left a
#   | Right b
is_left : Either a b -> Bool
let is_left = fun
  | Left _ -> true
  | Right _ -> false
```

Точно так же можно работать и с конструкторами типов. Объявление `type alias`
задаёт простую **функцию над типами**:

```flick
# type Either a b =
#   | Left a
#   | Right b
type alias Both a = Either a a
```

`Both` принимает тип `a` и возвращает тип `Either a a`. Вызвать `Both` на
обычном значении во время выполнения нельзя, только на типе. На уровне типов
конструкторы вроде `Either`, `List` и `Option` выступают как базовые данные, а
функции над типами строят из них новые типы.

Сам по себе `type alias` сильно уступает обычным функциям: в нём нет
сопоставления с образцом по аргументу, нескольких ветвей и рекурсии.

## Полноценные функции над типами

В оригинальной статье про Haskell следующим шагом приходится выдумывать
*гипотетическое* расширение, которое даёт функциям над типами те же средства,
что есть у обычных функций: сопоставление с образцом, несколько ветвей,
рекурсию, охранные условия и предикаты. Во Flick в этом нет ничего
гипотетического: `type let` и `type let rec` встроены в язык (см.
[Типы, строки и кинды](../../reference/syntax/#типы-строки-и-кинды)).

### Сопоставление с образцом и несколько ветвей

Функция `type let` может разбирать переданный тип через `match`. Ниже `ToSet`
превращает любой `List a` в `Set a`, а остальные типы оставляет без изменений:

```flick
type Set a = Set (List a)

type ToSet : Type -> Type
type let ToSet t =
  match t with
  | List a -> Set a
  | other -> other

as_set : ToSet (List Int) -> Set Int
let as_set s = s
```

Когда есть сопоставление с образцом, несколько ветвей получаются сами собой:

```flick
type SwapPrimitive : Type -> Type
type let SwapPrimitive t =
  match t with
  | Bool -> Float
  | String -> Int
  | other -> other

bool_to_float : SwapPrimitive Bool -> Float
let bool_to_float x = x

str_to_int : SwapPrimitive String -> Int
let str_to_int n = n
```

### Рекурсия

Если добавить `rec`, функция на уровне типов сможет обходить сколь угодно
вложенные типы. `BaseType` снимает любые слои `List`, `Map` и `Set` и находит
исходный тип элемента:

```flick
type Set a = Set (List a)
type Map k v = Map (List (k, v))

type BaseType : Type -> Type
type let rec BaseType t =
  match t with
  | List a -> BaseType a
  | Map _ v -> BaseType v
  | Set a -> BaseType a
  | other -> other

deep_base : BaseType (List (List (List (Set Int)))) -> Int
let deep_base n = n
```

Во время проверки типов компилятор вычисляет вызов шаг за шагом:

```text
BaseType (List (List (List (Set Int))))
= BaseType (List (List (Set Int)))
= BaseType (List (Set Int))
= BaseType (Set Int)
= BaseType Int
= Int
```

Каждый рекурсивный вызов получает строго меньшую часть, извлечённую из `t` (`a`
или `v`), поэтому компилятор допускает `BaseType` как гарантированно
завершающуюся функцию.

### Предикаты над типами и условия

Функция на уровне типов может возвращать булево значение уровня типов `Truth`
(`Yes` или `No`) из модуля `Row` и работать как **предикат над типами**.
`IsSimple` распознаёт скалярные типы, а `OnlySimple` использует его в `if`:

```flick
import Row exposing (Truth(..))

type IsSimple : Type -> Truth
type let IsSimple t =
  match t with
  | Bool -> Yes
  | Int -> Yes
  | Float -> Yes
  | _ -> No

type OnlySimple : Type -> Type
type let OnlySimple t =
  if IsSimple t then t else Never

simple_int : OnlySimple Int -> Int
let simple_int n = n
```

С помощью рекурсии и `||` можно написать предикат `HasInt`, который обходит
составной тип и проверяет, встречается ли внутри `Int`:

```flick
import Row exposing (Truth(..))

type Set a = Set (List a)
type Map k v = Map (List (k, v))

type HasInt : Type -> Truth
type let rec HasInt t =
  match t with
  | Int -> Yes
  | List a -> HasInt a
  | Set a -> HasInt a
  | Map k v -> HasInt k || HasInt v
  | _ -> No

type Verdict (t : Truth) = Verdict

contains_int : Verdict (HasInt (List (Map String (Set Int)))) -> Verdict Yes
let contains_int v = v

no_int : Verdict (HasInt (List (Map String (Set Bool)))) -> Verdict No
let no_int v = v
```

А рекурсивная функция `Replace` заменяет все вхождения одного типа на другой
внутри вложенных коллекций:

```flick
import Row exposing (Truth(..))

type Set a = Set (List a)
type Map k v = Map (List (k, v))

type Replace : Type -> Type -> Type -> Type
type let rec Replace t from_ty to_ty =
  if t == from_ty then
    to_ty
  else
    match t with
    | List inner -> List (Replace inner from_ty to_ty)
    | Set inner -> Set (Replace inner from_ty to_ty)
    | Map k v -> Map (Replace k from_ty to_ty) (Replace v from_ty to_ty)
    | other -> other

replaced :
  Replace (List (Map String (Set Int))) Int Float ->
  List (Map String (Set Float))
let replaced x = x
```

`type let` проверяет ветви `match` по порядку и ждёт, пока входной тип не
станет известен, поэтому запасная ветвь `other -> other` никогда не срабатывает
раньше времени.

## Многозначные функции над типами

Каждая функция `type let` выше возвращает **один** результат для каждого входа.
Теперь представим гипотетическое расширение: функцию над типами, которая может
вернуть **несколько** типов для одного и того же аргумента:

```text
// Гипотетическая многозначная функция над типами
Collection a = List a
Collection a = Set a
Collection a = Map k a
```

При таком прочтении у `Collection Int` сразу много значений: `List Int`,
`Set Int`, `Map String Int`, `Map Bool Int` и так далее, то есть любой
контейнер с элементами типа `Int`. Обратите внимание на переменную `k` в правой
части последней строки: слева она не упомянута, потому что многозначная функция
может выдать отдельный ответ для каждого типа ключа `k`.

Многозначную функцию нельзя подставить на место конкретного типа поля, ведь
одного конкретного типа тут нет. Но она сразу обретает смысл, если прочитать её
как **отношение** (или предикат) между типом контейнера и типом его элементов:

```text
// Та же идея в виде двуместного отношения
Collection (List a) a
Collection (Set a) a
Collection (Map k a) a
```

Как предикат в Прологе, отношение связывает свои аргументы в обе стороны. Можно
ограничить функцию так, чтобы она принимала любую коллекцию элементов `Int`, а
можно вывести тип элемента `a` из типа коллекции `c`, например чтобы хранить
вместе коллекцию `c` и значение по умолчанию типа `a`.

## Отношения в настоящем Flick: классы типов

Во Flick многозначные отношения между типами уже есть: это **классы типов**.

Однопараметрический класс задаёт предикат над типами вроде `IsSimple`:

```flick
class Simple a
instance Simple Bool
instance Simple Int
instance Simple Float
```

Многопараметрический класс задаёт отношение вроде `Collection`, где есть и
сопоставление с образцом, и несколько правил, и рекурсия, и охранные условия
(ограничения в контексте экземпляра). Функциональная зависимость `| c -> a`
сообщает компилятору, что тип коллекции `c` однозначно определяет тип элемента
`a`:

```flick
# class Simple a
# instance Simple Bool
# instance Simple Int
# instance Simple Float
type Set a = Set (List a)
type Map k v = Map (List (k, v))
type Box c = Box c
type PackedArray a = PackedArray (List a)

class Collection c a | c -> a

instance Collection (List a) a
instance Collection (Set a) a
instance Collection (Map k a) a
instance Collection c a => Collection (Box c) a
instance Simple a => Collection (PackedArray a) a
```

Здесь `List a`, `Set a` и `Map k a` дают сопоставление с образцом и несколько
ветвей, `Box c` добавляет рекурсию, а `Simple a =>` работает как охранное
условие в контексте экземпляра.

В отличие от `type let`, экземпляры классов типов **не** перебираются в порядке
объявления: во Flick заголовки экземпляров не могут пересекаться
(`FLICK-C003`). За счёт этого роли чётко разделены:

- `type let` и `type let rec` подходят для замкнутого сопоставления по порядку,
  которое вычисляет один тип (`BaseType`, `HasInt`, `Replace`);
- `class` и `instance` подходят для открытых отношений, к которым можно
  добавлять новые типы, особенно когда отношение несёт **методы**.

Если добавить метод, `Collection` превращается из чистого отношения на типах в
переиспользуемый код:

```flick
type Set a = Set (List a)
type Map k v = Map (List (k, v))
type Box c = Box c

class Collection c a | c -> a =
  fold1 : (a -> a -> a) -> c -> Option a

instance Collection (List a) a =
  let fold1 f xs =
    match xs with
    | [] -> None
    | [x, ...rest] -> Some (List.fold_left f x rest)

instance Collection (Set a) a =
  let fold1 f (Set xs) = fold1 f xs

instance Collection (Map k a) a =
  let fold1 f (Map pairs) =
    match pairs with
    | [] -> None
    | [(_, v), ...rest] ->
      Some (List.fold_left (fun acc (_, x) -> f acc x) v rest)

instance Collection c a => Collection (Box c) a =
  let fold1 f (Box inner) = fold1 f inner

class Addable a =
  add : a -> a -> a

instance Addable Int =
  let add x y = x + y

sum_collection : (Addable a, Collection c a) => c -> Option a
let sum_collection = fold1 add

total : Option Int
let total = sum_collection (Box (Set [1, 2, 3]))
```

Одна и та же функция `sum_collection` работает для `List Int`, `Set Int`,
`Map String Int` и `Box (Set Int)` без изменений в теле.

## Возвращаемся к GADT

Посмотрим на всю картину целиком:

| Конструкция | Что отображает |
| - | - |
| Функции `let` | значения в значения |
| `type alias`, `type let` | типы в один тип |
| `class` / `instance` | типы в открытые отношения (и словари методов) |
| Объявления `type` | типы в **конструкторы данных** |

Последняя строка и есть разгадка. Объявление `type` задаёт **многозначную
функцию из типов в конструкторы данных**. Возьмём `Maybe` (встроенный во Flick
`Option` устроен точно так же):

```flick
type Maybe a =
  | Just a
  | Nothing
```

Для любого типа `a` тип `Maybe a` порождает два конструктора данных: `Just a` и
`Nothing`. Если записать это в той же гипотетической многозначной нотации, что
и `Collection`:

```text
type Maybe a = Just a
     Maybe a = Nothing
```

То же самое верно для рекурсивного списка и `Either`:

```text
type MyList a = Cons a (MyList a)
     MyList a = Nil

type Either a b = Left a
     Either a b = Right b
```

Теперь проверим, какие возможности из разобранных выше есть у обычных
объявлений `type`, если смотреть на них как на функции:

- есть **несколько правил** (несколько конструкторов), **многозначность** и
  **рекурсия** (как в `MyList`);
- **нет сопоставления с образцом и конкретных типов в левой части**.

Поскольку в левой части обычного `type` могут стоять только свободные
переменные типов (`a`, `b`), у всех правил левая часть совпадает (`Either a b`).
Поэтому повторяющуюся левую часть выносят один раз:

```flick
type Either a b =
  | Left a
  | Right b
```

**Вот здесь и появляются GADT.** По сути, GADT позволяет писать в левой части
объявления `type` образцы и конкретные типы.

Допустим, мы хотим написать:

```text
// Гипотетическое сопоставление с образцом в левой части `type`
type T String   = D1 Int
     T Bool     = D2
     T (List a) = D3 (a, a)
```

Обычным `type` это выразить нельзя: каждый конструктор строит свою подстановку
`T`. В синтаксисе GADT каждый конструктор сам указывает после `:` точный тип,
который он строит:

```flick
type T a =
  | D1 Int : T String
  | D2 : T Bool
  | D3 (a, a) : T (List a)
```

Если читать каждую строку справа налево, получится ровно то же самое:

- `T String` строится конструктором `D1 Int`;
- `T Bool` строится конструктором `D2`;
- `T (List a)` строится конструктором `D3 (a, a)`.

В этом и состоит вся идея GADT: тип данных, в котором каждый конструктор
выбирает свой результирующий тип вместо общего `T a`.

## Что узнаёт сопоставление с образцом

Поскольку каждый конструктор фиксирует свой тип результата, разбор значения
GADT в `match` даёт компилятору информацию и о значении, и о **типе**.

Рассмотрим небольшой язык выражений `Term a`, где параметр `a` задаёт тип
результата вычисления:

```flick
type Term a =
  | Lit Int : Term Int
  | IsZero (Term Int) : Term Bool
  | Pair (Term x) (Term y) : Term (x, y)
  | If (Term Bool) (Term a) (Term a) : Term a

eval : forall a. Term a -> a
let rec eval = fun
  | Lit n -> n
  | IsZero x -> eval x == 0
  | Pair x y -> (eval x, eval y)
  | If cond yes no -> if eval cond then eval yes else eval no

answer : (Int, Bool)
let answer = eval (Pair (Lit 42) (IsZero (Lit 0)))
```

Что компилятор узнаёт в каждой ветви `eval`:

- В ветви `Lit n` аргумент мог прийти только из конструктора `Lit`, значит `a`
  равно `Int`. Поэтому возвращаемое `n : Int` имеет тип `a`.
- В ветви `IsZero x` тип `a` равен `Bool`, и `eval x == 0 : Bool` подходит под
  `a`.
- В ветви `Pair x y` тип `a` равен паре `(x, y)`, поэтому возвращается
  `(eval x, eval y)`.
- В ветви `If cond yes no` условие `cond` имеет тип `Term Bool`, а ветви `yes`
  и `no` обе вычисляются в `a`.

Отсюда сразу вытекают два следствия:

1. **Бессмысленные выражения отвергаются при компиляции.** Передать `Term Bool`
   туда, где `IsZero` ждёт `Term Int`, означает получить `FLICK-T003`:

```flick fail T003
# type Term a =
#   | Lit Int : Term Int
#   | IsZero (Term Int) : Term Bool
#   | Pair (Term x) (Term y) : Term (x, y)
#   | If (Term Bool) (Term a) (Term a) : Term a
bad : Term Bool
let bad = IsZero (IsZero (Lit 0))
```

2. **Невозможные ветви не нужно писать.** Функции с аргументом `Term Int` нужны
   только ветви для конструкторов, способных построить `Term Int` (`Lit` и
   `If`); конструкторы `IsZero` и `Pair` здесь невозможны:

```flick
# type Term a =
#   | Lit Int : Term Int
#   | IsZero (Term Int) : Term Bool
#   | Pair (Term x) (Term y) : Term (x, y)
#   | If (Term Bool) (Term a) (Term a) : Term a
# eval : forall a. Term a -> a
# let rec eval = fun
#   | Lit n -> n
#   | IsZero x -> eval x == 0
#   | Pair x y -> (eval x, eval y)
#   | If cond yes no -> if eval cond then eval yes else eval no
eval_int : Term Int -> Int
let rec eval_int = fun
  | Lit n -> n
  | If cond yes no -> if eval cond then eval_int yes else eval_int no
```

## Ограничения классов типов внутри GADT

Вспомним идею с коллекцией и запасным элементом из раздела о классах: хранить
вместе коллекцию `c` и значение её типа элемента `a` с проверкой
`Collection c a`. В оригинальной статье на HaskellWiki автор жалел, что такое
ограничение нельзя повесить прямо на конструктор данных
(`data Safe c = (Collection c a) => Safe c a`).

Во Flick конструкторы GADT умеют хранить словари классов типов напрямую (см.
[Словари в значениях](../../reference/classes/#словари-в-значениях)). Здесь
`Safe c` скрывает тип элемента `a`, сохраняя внутри значения оба словаря
`Collection c a` и `Show a`:

```flick
# class Collection c a | c -> a =
#   fold1 : (a -> a -> a) -> c -> Option a
# instance Collection (List a) a =
#   let fold1 f xs =
#     match xs with
#     | [] -> None
#     | [x, ...rest] -> Some (List.fold_left f x rest)
type Safe c =
  | (Collection c a, Show a) => Safe c a : Safe c

show_first : Safe c -> String
let show_first = fun
  | Safe xs fallback ->
    match fold1 (fun acc _ -> acc) xs with
    | Some x -> show x
    | None -> show fallback

first_text : String
let first_text = show_first (Safe [1, 2, 3] 0)
```

При разборе `Safe xs fallback` оба сохранённых словаря попадают в область
видимости ветви, поэтому `fold1` и `show` работают, хотя сама функция
`show_first` ничего не знает о типе `a`. Попытка собрать `Safe` с неподходящим
запасным значением завершается ошибкой `FLICK-C001` в месте создания:

```flick fail C001
# class Collection c a | c -> a =
#   fold1 : (a -> a -> a) -> c -> Option a
# instance Collection (List a) a =
#   let fold1 f xs =
#     match xs with
#     | [] -> None
#     | [x, ...rest] -> Some (List.fold_left f x rest)
# type Safe c =
#   | (Collection c a, Show a) => Safe c a : Safe c
bad_safe : Safe (List Int)
let bad_safe = Safe [1, 2, 3] "oops"
```

## Что читать дальше

- [Справочник по GADT](../../reference/gadts/): практические приёмы во Flick
  (фантомные маркеры, переменный тип возврата, экзистенциальные контейнеры,
  типизированные события FFI, `TypeEq`, индексы строк сервисов, ошибок и
  захватов, а также ограничения).
- [Классы и экземпляры](../../reference/classes/): функциональные зависимости,
  квантифицированные ограничения и словари в значениях.
- [Примеры вычислений на уровне типов](../type-level-examples/): запускаемые
  проекты с `type let`, `type let rec`, `SNat`, `Vec` и проверяемыми
  доказательствами.
- [GADTs for dummies](https://wiki.haskell.org/GADTs_for_dummies): оригинальное
  руководство с HaskellWiki, модель которого перенесена на эту страницу.
- Ralf Hinze, [«Fun with phantom types»](https://www.cs.ox.ac.uk/ralf.hinze/publications/With.pdf):
  практические примеры GADT, включая бинарное сжатие и типизированный `printf`.
- Conor McBride, [«Faking It: Simulating Dependent Types in Haskell»](https://www.cambridge.org/core/journals/journal-of-functional-programming/article/faking-it-simulating-dependent-types-in-haskell/A90B21790886B1785B8E1C1A9A7820A0):
  классическая статья о программировании на уровне типов с помощью классов
  типов.
