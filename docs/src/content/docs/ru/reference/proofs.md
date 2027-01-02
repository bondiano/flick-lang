---
title: "Доказательства"
source_hash: "2be64fdfa9fcbd15"
---

`proof` формулирует свойство определений модуля и доказывает его.
Компилятор проверяет каждое доказательство небольшим ядром и затем стирает
его: у доказательства нет значения, оно нигде не выполняется и ничего не
меняет в программе. Доказательства подключаются по желанию, и модуль без них
компилируется как прежде.

## Объявления доказательств

```flick
proof rebuilt (v : Option a)
where equal (match v with | None -> None | Some x -> Some x) v =
  match v with
  | None -> refl
  | Some y -> refl

proof same where same_type a a = refl
```

У доказательства есть имя, параметры, цель после `where` и доказательство
после `=`. Параметр — это образец с типом, и его переменные типов жёсткие:
доказательство верно для любого типа, как переменные сигнатуры. Стороны цели —
обычные выражения одного типа; доказательство — выражение из правил ниже.
`proof` — ключевое слово только в начале объявления, а `equal`, `holds`,
`same_type` и правила в других местах остаются именами.

## Цели

| Цель | Утверждает |
| - | - |
| `equal l r` | `l` и `r` одного типа — одно и то же значение |
| `holds p` | `Bool` `p` равен `true`, как `equal p true` |
| `same_type A B` | два типа — один и тот же тип |

Если у леммы есть посылка `(h : equal x y)`, в её доказательстве можно
использовать `h` как доказательство равенства `x` и `y`. При применении
леммы нужно доказать каждую посылку. В посылках допустимы `equal` и
`holds`. За `same_type` в посылке компилятор выдаст `FLICK-T082`.

```flick
is_some : Option a -> Bool
let is_some = fun
  | Some _ -> true
  | None -> false

proof some_is_some (x : a) where holds (is_some (Some x)) = refl

proof lifted (x : a) (y : a) (h : equal x y)
where equal (Some x) (Some y) = cong (fun z -> Some z) h
```

### Вычисляемые индексы

По обе стороны `same_type` можно использовать
[функции уровня типов](../syntax/#типы-строки-и-кинды). Здесь ядро
доказательств заново вычисляет `Next 2` и сверяет ход вычисления с тем,
что записал модуль проверки типов. Обе стороны сводятся к `Page 3`, поэтому
достаточно `refl`.

```flick
type Page (n : Nat) = Page

type Next : Nat -> Nat
type let Next n = n + 1

proof third where same_type (Page (Next 2)) (Page 3) = refl
```

Если заменить правую часть на `Page 4`, получим `FLICK-T080`. Даже когда
обе стороны записаны одинаково, вычисления должны быть определены.
Вычитание единицы из нуля не определено для `Nat`, поэтому ядро отклоняет
следующую цель ещё до сравнения типов.

```flick fail T082
type Page (n : Nat) = Page

type Previous : Nat -> Nat
type let Previous n = n - 1

proof below where same_type (Page (Previous 0)) (Page (Previous 0)) = refl
```

## Правила

| Правило | Доказывает |
| - | - |
| `refl` | `l = r`, когда обе стороны вычисляются в одну нормальную форму |
| `symm p` | `r = l` из `p : l = r` |
| `trans m p q` | `l = r` из `p : l = m` и `q : m = r` |
| `cong (fun x -> e) p` | `e[a/x] = e[b/x]` из `p : a = b` |
| `funext (fun x -> p)` | `f = g` из `p : f x = g x` для каждого `x` |
| `match v with …` | цель в каждом случае параметра `v`, по ветке на конструктор |
| посылка `h` | её цель |
| `let h = p`, затем доказательство | это доказательство, где `h` доказывает то же, что `p` |
| лемма `name args` | цель более раннего доказательства при `args`, с доказанными посылками |

```flick
proof back (x : a) (y : a) (h : equal x y) where equal y x = symm h

proof eta (f : a -> b) where equal (fun x -> f x) f = funext (fun y -> refl)

proof through (x : a) (y : a) (z : a) (p : equal x y) (q : equal y z)
where equal x z = trans y p q
```

`match` в доказательстве разбирает параметр: каждая ветка доказывает цель,
в которой параметр заменён образцом ветки, а пропущенная ветка — это
`FLICK-T009`, как в любом `match`.

## Определения и леммы

Доказательство видит тела определений, которые называет: своего модуля,
импортированных модулей и экземпляров ядра, — и раскрывает их при
вычислении. Метод берётся из экземпляра, к которому разрешается его
ограничение.

```flick
twice : (a -> a) -> a -> a
let twice f x = f (f x)

proof unfolded (f : a -> a) (x : a) where equal (twice f x) (f (f x)) = refl

proof twice_identity (x : a)
where equal (twice identity x) x = trans (identity (identity x)) (unfolded identity x) refl

proof right_identity (v : Option a)
where equal (flat_map pure v) v =
  match v with
  | None -> refl
  | Some x -> refl
```

Доказательство, проверенное раньше, — лемма для следующих, а доказательства
модуля доказательств — леммы для импортирующих его модулей, как `M.name`.
Лемма принимает значение своего типа для каждого параметра и доказательство
каждой посылки; аргумент другого типа отклоняется с `FLICK-T003`.
Лемма доказывает свою цель ровно о тех определениях, которые называет:
`unfolded identity x` доказывает `twice identity x = identity (identity x)`, а
не `twice identity x = x`, поэтому `trans` добавляет шаг, раскрывающий
`identity`.

## Списки и индукция

У `match` по параметру-списку две ветви: `[]` и `[x, ...rest]`. Во второй
доказательство вправе сослаться на себя по собственному имени — для `rest`: это
индукция по списку, и ядро проверяет, что каждое такое обращение относится к
более короткому списку. Остальные аргументы могут быть любыми. `cong`
переносит сказанное о `rest` под первый элемент.

```flick
append : List a -> List a -> List a
let append xs ys =
  match xs with
  | [] -> ys
  | [x, ...rest] -> [x] ++ append rest ys

proof append_empty (xs : List a) where equal (append xs []) xs =
  match xs with
  | [] -> refl
  | [x, ...rest] -> cong (fun tail -> [x] ++ tail) (append_empty rest)

proof append_associative (xs : List a) (ys : List a) (zs : List a)
where equal (append (append xs ys) zs) (append xs (append ys zs)) =
  match xs with
  | [] -> refl
  | [x, ...rest] -> cong (fun tail -> [x] ++ tail) (append_associative rest ys zs)
```

Обращение к самому списку, к более длинному или к остатку другого параметра
ничего не доказывает — это `FLICK-T083`:

```flick fail T083
proof circular (xs : List a) where equal xs [] =
  match xs with
  | [] -> refl
  | [_, ..._] -> circular xs
```

Определение, которое вызывает себя, раскрывается в том же случае: один из его
параметров — список, и каждый вызов передаёт на это место `rest`, который дал
`match` этого параметра. Ядро видит это по телу, пометок не нужно. Две
функции, вызывающие друг друга, и вызов на `drop 1 rest` остаются вне области.
Вне её и `++` после списка, который не выписан, как в `xs ++ ys`: в
доказательстве нужна функция вроде `append` выше.

## Область

Доказательство говорит о значениях `PureTotalV1`: чистых тотальных функциях
над `Bool`, типами данных, которые не содержат сами себя, списками, кортежами
и функциями. Утверждение, которое называет что-то другое, лежит вне области —
`FLICK-T082`, и доказательство не проверяется: другая рекурсия и рекурсивные
типы, внешний код, эффекты, примитивные операции вроде `+` над `Int`, записи,
а также метод или определение, принимающие словари.

```flick fail T082
proof add_zero (x : Int) where equal (x + 0) x = refl
```

```flick fail T082
interleave : List a -> List a -> List a
let interleave xs ys =
  match xs with
  | [] -> ys
  | [x, ...rest] -> [x] ++ interleave ys rest

proof nothing_first (ys : List Int) where equal (interleave [] ys) ys = refl
```

Тотальность значит, что доказательство ничего не говорит о функции, которая
падает или зацикливается: закон, доказанный для `Option`, верен для каждой
тотальной функции, а программа вправе вызывать и нетотальные.

## Отказы

| Код | Доказательство |
| - | - |
| `FLICK-T080` | ложно: стороны — разные значения |
| `FLICK-T081` | не закрывает цель; сообщение показывает, что осталось |
| `FLICK-T082` | называет что-то вне области |
| `FLICK-T083` | не является корректным сертификатом, как набор без леммы для закона |
| `FLICK-T084` | требует больше шагов, чем позволяет бюджет ядра |

```flick fail T080
proof never (x : a) where equal (Some x) None = refl
```

```flick fail T081
proof constant (f : Bool -> Bool) where equal (f true) (f false) = refl
```

Доказательство проверяется только в модуле без других ошибок, и его
диагностики относятся к модулю, в котором оно стоит.

## Законы и наборы

Класс формулирует свои законы членами `law`: закон — утверждение, которое
должен выполнять каждый экземпляр; он типизируется как метод по умолчанию и не
имеет доказательства. Компилятор стирает его.

```flick
class Wrap (f : Type -> Type) =
  wrap : a -> f a
  unwrap : f a -> a
  law round (x : a) where equal (unwrap (wrap x : f a)) x
```

`Functor`, `Applicative` и `Monad` формулируют свои законы в ядре.
Доказательство с целью `lawful C T` — набор: оно доказывает законы `C` и
каждого его суперкласса для экземпляра, к которому разрешается `C T`. Тело —
запись, которая для каждого закона называет лемму, доказанную раньше; законы
суперкласса — запись в поле этого суперкласса, как в словаре.

```flick
type Box a = Box a

instance Functor Box =
  let map = fun
    | f, Box x -> Box (f x)

proof box_identity (v : Box a)
where equal (map (fun x -> x) v) v =
  match v with
  | Box x -> refl

proof box_composition (g : b -> c) (h : a -> b) (v : Box a)
where equal (map (fun x -> g (h x)) v) (map g (map h v)) =
  match v with
  | Box x -> refl

proof box where lawful Functor Box = {
  identity = box_identity
  composition = box_composition
}
```

Каждый закон читается при словаре и типах набора, и его лемма должна
утверждать ровно этот закон: те же параметры тех же типов и стороны закона с
методами этого экземпляра. Лемма о другой функции, типе или словаре ничего не
доказывает об экземпляре, а пропущенное поле для закона — это `FLICK-T083`.

```flick fail T083
type Box a = Box a

instance Functor Box =
  let map = fun
    | f, Box x -> Box (f x)

proof box_identity (v : Box a)
where equal (map (fun x -> x) v) v =
  match v with
  | Box x -> refl

proof box where lawful Functor Box = { identity = box_identity }
```

Сломанный экземпляр не получает набора, потому что для его законов нет лемм:
`map`, который отбрасывает каждое значение, нарушает уже `identity`.

```flick fail T080
type Bag a = Empty | Full a

instance Functor Bag =
  let map _ _ = Empty

proof bag_identity (v : Bag a)
where equal (map (fun x -> x) v) v =
  match v with
  | Empty -> refl
  | Full x -> refl
```

### Именованные словари

`lawful C T from d` удостоверяет словарь, который хранит значение верхнего
уровня `d`, вместо экземпляра. Каждый закон читается на полях этого
словаря. Компилятор следует определению `d` до `C.dictionary { … }`,
который его строит: через псевдоним другого значения, функцию, строящую
словарь, и `let` по пути. Затем он ставит методы и поля суперклассов этого
словаря на место методов класса, так что лемма формулирует закон этих полей.

```flick
class KeyEq a =
  key_eq : a -> a -> Bool
  law reflexive (x : a) where holds (key_eq x x)

class KeyEq a => KeyHash a =
  key_hash : a -> Bool
  law respects (x : a) (y : a) (same : holds (key_eq x y))
  where equal (key_hash x) (key_hash y)

all_equal : Bool -> Bool -> Bool
let all_equal _ _ = true

constant_hash : Bool -> Bool
let constant_hash _ = false

equality : KeyEq.Dict Bool
let equality = KeyEq.dictionary { key_eq = all_equal }

mk : KeyEq.Dict Bool -> (Bool -> Bool) -> KeyHash.Dict Bool
let mk e h = KeyHash.dictionary { KeyEq = e; key_hash = h }

good : KeyHash.Dict Bool
let good = mk equality constant_hash

proof all_reflexive (x : Bool)
where holds (all_equal x x) = refl

proof constant_respects
  (x : Bool) (y : Bool) (same : holds (all_equal x y))
where equal (constant_hash x) (constant_hash y) = refl

proof good_laws where lawful KeyHash Bool from good = {
  KeyEq = { reflexive = all_reflexive }
  respects = constant_respects
}
```

Сертификат говорит о полях, а не о строителе или голове класса: для
`mk equality identity` лемма о `constant_hash` ничего не доказывает, а
`respects` ложен для `identity` на `true` и `false`. Суперкласс, чей
`key_eq` отвечает `false`, не выполняет `reflexive`, каким бы ни был хеш.

```flick fail T081
# class KeyEq a =
#   key_eq : a -> a -> Bool
#   law reflexive (x : a) where holds (key_eq x x)
#
# class KeyEq a => KeyHash a =
#   key_hash : a -> Bool
#   law respects (x : a) (y : a) (same : holds (key_eq x y))
#   where equal (key_hash x) (key_hash y)
#
# all_equal : Bool -> Bool -> Bool
# let all_equal _ _ = true
#
# constant_hash : Bool -> Bool
# let constant_hash _ = false
#
# equality : KeyEq.Dict Bool
# let equality = KeyEq.dictionary { key_eq = all_equal }
#
# mk : KeyEq.Dict Bool -> (Bool -> Bool) -> KeyHash.Dict Bool
# let mk e h = KeyHash.dictionary { KeyEq = e; key_hash = h }
#
# proof all_reflexive (x : Bool)
# where holds (all_equal x x) = refl
#
# proof constant_respects
#   (x : Bool) (y : Bool) (same : holds (all_equal x y))
# where equal (constant_hash x) (constant_hash y) = refl

by_identity : KeyHash.Dict Bool
let by_identity = mk equality identity

proof identity_laws where lawful KeyHash Bool from by_identity = {
  KeyEq = { reflexive = all_reflexive }
  respects = constant_respects
}
```

Словарь без определения, которое можно прочитать, лежит вне области
(`FLICK-T082`): параметр, вызов, записанный в цели, или внешний код.
Сначала назовите словарь, как `good` выше. Модуль проверяется заново при
каждом запуске, поэтому правка определения, которое читает набор, тоже
проверяется заново.
[Контракт модуля](../modules/#контракты-модулей-и-параметризованные-модули)
может требовать словарь вместе с его сертификатом:
`proof name where lawful C T from value`.

## Контракты функций

Предусловие `require` задаёт допустимую сумму списания. Постусловие
`ensure` утверждает, что остаток неотрицателен и в сумме со списанием
даёт исходный баланс.

```flick
withdraw : Int -> Int -> Int
let withdraw balance amount
where
  require (0 <= amount && amount <= balance)
  ensure (fun remaining -> 0 <= remaining && remaining + amount == balance)
=
  balance - amount
```

При обычной компиляции, в том числе в песочнице, Flick проверяет прямые
вызовы функций из того же модуля, если переданы все аргументы. Если
компилятор может установить, что `require` ложно, он отклоняет вызов
с ошибкой [FLICK-T148](../errors/flick-t148/). Это работает и в `main`
без контракта.

| Вызов | Результат |
| --- | --- |
| `withdraw 1000 350` | Допустим. Предусловие выполнено. |
| `withdraw (-1000) 150505` | FLICK-T148. Условие `150505 <= -1000` ложно. |
| `withdraw 1000 1500` | FLICK-T148. Сумма `1500` превышает баланс `1000`. |
| `withdraw 1000 (500 + 600)` | FLICK-T148. Выражение даёт `1100`. |
| `withdraw balance amount` с неизвестными аргументами | Допустим. Данных для проверки предусловия недостаточно. |
| `withdraw balance amount` внутри функции, контракт которой проверяется | `flick prove` должен доказать предусловие в месте вызова. |

Flick умеет вычислять простые целочисленные и логические выражения,
включая вызовы небольших чистых предикатов из того же модуля. Если
вычислить предусловие не удалось, компилятор пропускает вызов. При запуске
программы условия контракта не вычисляются. Если сумму вводит пользователь,
перед вызовом проверьте `if amount >= 0 && amount <= balance` и обработайте
ошибку в ветке `else`.

Команда `flick prove` проверяет `ensure` для всех значений, допустимых
по `require`. Чтобы доказать предусловия вызываемой функции с проверенным
контрактом, она использует предусловия вызывающей функции и условия веток,
ведущих к вызову. Если этих сведений недостаточно, см.
[FLICK-T088](../errors/flick-t088/).

В границах `Int` должен оставаться не только итог, но и результат каждой
операции `+`, `-` и смены знака в теле. Выражение `x + 1 - 1` возвращает `x`
при любом `x`, но без `require (x < 2147483647)` это ошибка
[FLICK-T089](../errors/flick-t089/).

Само условие вычисляется в целых числах: `x + 1 > x` в условии верно при
любом `x`. Функция с контрактом принимает только `Int`, поэтому, если условие
её вызывает, `flick prove` проверяет, что каждое переданное целое число
помещается в `Int`. Если в условии стоит `double (x + 1)`, а `x` ничем не
ограничен, это ошибка [FLICK-T088](../errors/flick-t088/). Добавьте границу
в `require`, здесь `x < 2147483647`, или запишите условие без вызова.

Контракт говорит, что функция обещает, а не сохранила ли это правка.
`flick prove --against <rev>` сравнивает функцию и её контракт с теми, что были в
ревизии Git; см. [проверку рефакторинга](../../handbook/verified-refactoring/).

## Модули доказательств и `flick prove`

Доказательства могут стоять рядом с определениями в любом модуле или в
модулях доказательств в `project.proof-dir` (по умолчанию `proofs/`). Модули
доказательств импортируют модули проекта и друг друга, а модуль исходников не
импортирует их. `flick check`, `build`, `test` и `pack` их не читают, поэтому
доказательства библиотеки ничего не стоят её пользователям; `flick prove`
проверяет их, а редактор — открытый модуль доказательств ([cli](../cli/)).

Модуль с доказательствами проверяется заново при каждом запуске, поэтому
доказательство следует за правкой тела, которое называет, даже если сигнатура
не меняется. Ядро доказывает двенадцать законов своих экземпляров `Option` в
`packages/core/proofs/Laws/Option.fl` и подтверждает их набором
`lawful Monad Option`.

## Что обещает доказательство

Проверенное доказательство обещает, что его цель верна для определений,
которые прочитал компилятор, при каждом значении области. Ядро, его чтение
скомпилированных определений, а также компилятор и среды выполнения, которые
запускают программу, остаются доверенными;
[контракт доказательств](https://github.com/bondiano/flick-lang/blob/main/docs/formal/proofs.md)
описывает правила и границу доверия.

Для контрактов функций в Lean доказано, что правила проверки корректны: если
контракт принят, функция выполняет его при любых аргументах, которые допускает
`require`, в 32-битной арифметике `Int` самой программы. Функция может
опираться на контракт другой функции только после его проверки и никогда — на
свой собственный. Доказательство относится к модели этих правил, а не к коду
компилятора.
