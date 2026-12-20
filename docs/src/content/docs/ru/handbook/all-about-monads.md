---
title: "Всё о монадах"
description: "Полное руководство по монадам во Flick: законы монад и доказательства, каталог стандартных монад, трансформеры, порядок стека и место монад рядом со встроенными эффектами."
source_hash: "3848fb5e63ce3655"
---

Эта глава переносит во Flick классический учебник Джеффа Ньюберна с HaskellWiki
[All About Monads](https://wiki.haskell.org/All_About_Monads). В ней собраны
все три части оригинала:

1. **Понимание монад**: конструкторы типов, `Option`, `List` и `Seq`, классы
   `Functor`, `Applicative`, `Monad` и `Alternative`, нотация `do`, законы
   монад с проверкой через `proof`, упражнения с решениями и переиспользуемые
   комбинаторы.
2. **Каталог стандартных монад**: `Identity`, `Option`, `Result` (ошибки),
   `List` и `Seq`, `Eff`, `State`, `Reader`, `Writer` и `Cont`.
3. **Монады в реальных задачах**: ручное совмещение монад, трансформеры и
   `MonadTrans`, логическая головоломка о калотанцах (`StateT` над `List`),
   задача о N ферзях (`WriterT` над `StateT` над `List`), порядок стека,
   подъём вычислений, аналогия с конвейером и сравнение со встроенными строками
   эффектов Flick.

Если хочется сначала вырастить монаду из крошечного вычислителя шаг за шагом,
начните с серии [Монадический путь](../the-monadic-way/).

---

# Часть I. Понимание монад

## Введение

### Что такое монада?

**Монада** задаёт стратегию сборки вычислений из типизированных шагов в единый
конвейер. В командной оболочке конвейер передаёт вывод одной программы на вход
следующей без проверки типов; монада работает как *статически типизированный*
конвейер, который сам решает, как соединить два соседних шага:

- `Option a` обрывает цепочку, как только любой шаг вернул `None`;
- `Result e a` останавливается на первом `Err e`, сохраняя причину сбоя;
- `List a` и ленивый `Seq a` передают каждого кандидата с одного шага на
  следующий, исследуя сразу все допустимые ветви;
- `Eff r e a` упорядочивает вычисления с эффектами, отслеживая нужные сервисы
  `r` и типизированные ошибки `e`.

Зачем разбираться в монадах во Flick, если в языке уже есть прямые вызовы
эффектов и оператор раннего выхода `?`? Три практических плюса сохраняются и
здесь:

1. **Модульность**: отделение *содержания* каждого шага от *способа* их
   соединения позволяет запускать один и тот же алгоритм по разным стратегиям.
2. **Гибкость**: полиморфный код с ограничениями `Monad m` или `Alternative m`
   без изменений работает с `Option`, `List`, `Seq`, `Result` и любыми
   пользовательскими монадами.
3. **Чистые модели предметной области**: поиск с возвратом, парсеры, конечные
   автоматы и интерпретаторы остаются чистыми значениями, которые легко
   тестировать без внешних сервисов.

## Знакомство с монадами

### Конструкторы типов

Объявление вроде `Option` принимает параметр типа `a` и строит конкретный тип:

```flick
// Built into Flick's Prelude:
// type Option a = None | Some a

country : Option String
let country = Some "Iceland"
```

`Option` имеет кинд `Type -> Type` и служит **конструктором типа**, а `None` и
`Some` служат **конструкторами данных**. Когда в полиморфной сигнатуре стоит
`m a`, переменная `m` обозначает *любой* конструктор типа кинда `Type -> Type`:
`Option`, `List`, `Seq`, `Result e`, `State s` и так далее.

### Пример с клонированными овцами (`Option`)

Предположим, мы ведём учёт клонированных овец: у животного может не быть
матери или отца, поэтому оба поиска возвращают `Option Sheep`:

```flick keep
type Sheep = Sheep {
  name : String;
  mother : Option Sheep;
  father : Option Sheep;
}

mother : Sheep -> Option Sheep
let mother (Sheep s) = s.mother

father : Sheep -> Option Sheep
let father (Sheep s) = s.father

// Manual pattern matching grows nested fast:
maternal_grandfather : Sheep -> Option Sheep
let maternal_grandfather s =
  match mother s with
  | None -> None
  | Some m -> father m

mothers_paternal_grandfather : Sheep -> Option Sheep
let mothers_paternal_grandfather s =
  match mother s with
  | None -> None
  | Some m ->
    match father m with
    | None -> None
    | Some gf -> father gf
```

Каждый `match` повторяет одно правило: если предыдущий поиск вернул `None`,
вернуть `None`; если `Some x`, передать `x` в следующий шаг. Вынесем это
правило в полиморфный комбинатор `comb`:

```flick
# type Sheep = Sheep {
#   name : String;
#   mother : Option Sheep;
#   father : Option Sheep;
# }
# mother : Sheep -> Option Sheep
# let mother (Sheep s) = s.mother
# father : Sheep -> Option Sheep
# let father (Sheep s) = s.father
comb : Option a -> (a -> Option b) -> Option b
let comb value next =
  match value with
  | None -> None
  | Some x -> next x

mothers_paternal_grandfather : Sheep -> Option Sheep
let mothers_paternal_grandfather s =
  Some s
  |> comb _ mother
  |> comb _ father
  |> comb _ father
```

`Option` (конструктор типа), `Some` (упаковка обычного значения) и `comb`
(связывание значения со следующим шагом) уже образуют полноценную монаду.

### `List` и `Seq` тоже монады

`List` описывает вычисления с нулём, одним или несколькими результатами:

- `pure x` создаёт одноэлементный список `[x]`;
- `flat_map f xs` применяет `f` к каждому элементу `xs` и склеивает полученные
  списки.

`Seq` ведёт себя по тем же правилам, но каждый шаг выполняется **лениво** по
требованию, что особенно удобно, когда в поиске нужен только первый ответ.

## Оформляем через классы типов

### Иерархия `Functor`, `Applicative` и `Monad` во Flick

Прелюдия Flick выстраивает трёхуровневую иерархию классов над `Type -> Type`:

```text
class Functor (f : Type -> Type) =
  map : (a -> b) -> f a -> f b

class Functor f => Applicative (f : Type -> Type) =
  pure : a -> f a
  map2 : (a -> b -> x) -> f a -> f b -> f x

class Applicative m => Monad (m : Type -> Type) =
  flat_map : (a -> m b) -> m a -> m b
```

(В настоящей Прелюдии каждая сигнатура дополнена квалификаторами строк
захвата `^c`, `^d`, `^v`, чтобы локальные ресурсы не могли ускользнуть через
контейнер; см. [Классы и экземпляры](../../reference/classes/) и
[Области и захваты](../../reference/regions/#квалификаторы).)

Обратите внимание на порядок аргументов: `flat_map f ma` во Flick ставит
функцию первой (в пару к `map f fa`, чтобы удобно писать конвейеры
`ma |> flat_map f`), а модуль `Std.Base` дополнительно экспортирует
`bind ma f = flat_map f ma` для хаскелловского порядка `>>=`.

Экземпляры `Functor`, `Applicative` и `Monad` для `Option`, `Result e`, `List`,
`Seq` и `Eff r e` уже объявлены в Прелюдии.

### Нотация `do`

Для любой монады работает встроенный блок `do { ... }`:

```flick keep
# type Sheep = Sheep {
#   name : String;
#   mother : Option Sheep;
#   father : Option Sheep;
# }
# mother : Sheep -> Option Sheep
# let mother (Sheep s) = s.mother
# father : Sheep -> Option Sheep
# let father (Sheep s) = s.father
// Written with `do` notation:
mothers_paternal_grandfather : Sheep -> Option Sheep
let mothers_paternal_grandfather s = do {
  m <- mother s
  gf <- father m
  father gf
}

// Exact desugaring into nested `flat_map` calls:
mothers_paternal_grandfather_desugared : Sheep -> Option Sheep
let mothers_paternal_grandfather_desugared s =
  flat_map (fun m -> flat_map (fun gf -> father gf) (father m)) (mother s)
```

Помимо последовательного связывания `x <- e`, блок `do` во Flick поддерживает
ещё две конструкции:

- **Аппликативное `and`:** запись `x <- a and y <- b` объединяет независимые
  вычисления через `Applicative.map2`; если после такой группы стоит только
  `pure`, экземпляр `Monad` даже не требуется.
- **Охранные условия `if`:** строка `if cond` без `then` внутри `do { ... }`
  раскрывается в `if cond then rest else nothing` через `Alternative`.

При написании переиспользуемых функций старайтесь ограничивать тип классом
`Monad m => ...` вместо фиксации одной конкретной монады: тогда функция сама
подстроится под любую монадическую стратегию.

## Законы монад и их доказательство во Flick

Каждая корректная `Monad` должна подчиняться трём алгебраическим законам:

1. **Левая единица:** `flat_map f (pure x) == f x`
2. **Правая единица:** `flat_map pure m == m`
3. **Ассоциативность:** `flat_map g (flat_map f m) == flat_map (fun x -> flat_map g (f x)) m`

В отличие от Haskell, Прелюдия Flick объявляет эти законы прямо как члены `law`
внутри `Functor`, `Applicative` и `Monad`, а для чистых нерекурсивных типов
вроде `Option` и `Result` встроенное ядро доказательств проверяет их при
компиляции:

```flick
proof option_left_identity (f : a -> Option b) (x : a)
where equal (flat_map f (pure x)) (f x) = refl

proof option_right_identity (v : Option a)
where equal (flat_map pure v) v =
  match v with
  | None -> refl
  | Some _ -> refl

proof option_associativity (g : b -> Option c) (f : a -> Option b) (v : Option a)
where equal (flat_map g (flat_map f v)) (flat_map (fun x -> flat_map g (f x)) v) =
  match v with
  | None -> refl
  | Some _ -> refl
```

Каждое объявление `proof` выше проверяется компилятором и полностью стирается
до генерации кода; см. [Доказательства](../../reference/proofs/).

### Односторонние монады (`Eff`) и `Alternative` (ноль и сложение)

У класса `Monad` есть `pure` (вход в монаду) и `flat_map` (связывание шагов
внутри), но **нет** общего метода `extract : m a -> a`. Это позволяет строить
**односторонние монады**: из `Option` и `List` значение можно извлечь разбором
конструкторов, а `Eff r e a` удерживает побочные эффекты, сервисы и ошибки
внутри системы эффектов до тех пор, пока их не обработают или не запустят в
`main`.

Некоторые монады дополнительно поддерживают «ноль» провала (`nothing`, аналог
`mzero`) и операцию выбора (`or_else`, аналог `mplus`), собранные в классе
`Alternative`:

- для `Option`: `nothing` равен `None`, а `or_else first second` оставляет
  первый `Some`;
- для `List` и `Seq`: `nothing` пуст (`[]` или `Seq.empty`), а `or_else`
  объединяет обе ветви.

В корректной связке `Monad` и `Alternative` значение `nothing` поглощает
`flat_map` слева и служит нейтральным элементом для `or_else`.

## Упражнения и решения во Flick

Используя модель `Sheep` из примера выше:

1. **Упражнение 1 (раскрытие `do`):** перепишите `maternal_grandfather`,
   `fathers_maternal_grandfather` и `mothers_paternal_grandfather` через
   `flat_map` / `bind` и `pure` без `do`.
2. **Упражнение 2 (`Option` и `or_else`):** напишите `parent_opt` и
   `grandparent_opt : Sheep -> Option Sheep`, возвращающие одного подходящего
   предка.
3. **Упражнение 3 (`List`):** напишите `parent_list` и
   `grandparent_list : Sheep -> List Sheep`, возвращающие всех подходящих
   предков.
4. **Упражнение 4 (полиморфные `Monad` и `Alternative`):** напишите общие
   `parent_m` и `grandparent_m` с типом `(Monad m, Alternative m) => Sheep -> m Sheep`,
   которые подходят сразу и для `Option` (первое совпадение), и для `List` (все
   совпадения).

```flick keep
# type Sheep = Sheep {
#   name : String;
#   mother : Option Sheep;
#   father : Option Sheep;
# }
# mother : Sheep -> Option Sheep
# let mother (Sheep s) = s.mother
# father : Sheep -> Option Sheep
# let father (Sheep s) = s.father
// Exercise 1: explicit bind / flat_map without `do`
maternal_grandfather_ex1 : Sheep -> Option Sheep
let maternal_grandfather_ex1 s =
  pure s
  |> bind _ mother
  |> bind _ father

// Exercise 2: Option + Alternative (`or_else`)
parent_opt : Sheep -> Option Sheep
let parent_opt s = or_else (mother s) (father s)

grandparent_opt : Sheep -> Option Sheep
let grandparent_opt s = do {
  p <- parent_opt s
  parent_opt p
}

// Exercise 3: List monad (all parents and all grandparents)
parent_list : Sheep -> List Sheep
let parent_list s = Option.to_list (mother s) ++ Option.to_list (father s)

grandparent_list : Sheep -> List Sheep
let grandparent_list s = do {
  p <- parent_list s
  parent_list p
}

// Exercise 4: Polymorphic over any (Monad m, Alternative m)
from_option_alt : Alternative m => Option a -> m a
let from_option_alt = fun
  | Some x -> pure x
  | None -> nothing

parent_m : (Monad m, Alternative m) => Sheep -> m Sheep
let parent_m s = or_else (from_option_alt (mother s)) (from_option_alt (father s))

grandparent_m : (Monad m, Alternative m) => Sheep -> m Sheep
let grandparent_m s = do {
  p <- parent_m s
  parent_m p
}

// Instantiating the exact same `grandparent_m` at two monads:
one_grandparent : Sheep -> Option Sheep
let one_grandparent = grandparent_m

all_grandparents : Sheep -> List Sheep
let all_grandparents = grandparent_m
```

Посмотрите на разницу в упражнении 4: `one_grandparent` останавливается на
первом найденном предке (так как `or_else` для `Option` выбирает первый `Some`),
а `all_grandparents` собирает всех бабушек и дедушек (так как `or_else` для
`List` склеивает ветви).

## Стандартные монадические комбинаторы

Помимо `map`, `pure`, `map2`, `flat_map`, `nothing` и `or_else` из Прелюдии (и
`Foldable`, `Traversable`, `bind` из `Std.Prelude`), классические комбинаторы
из хаскелловского `Control.Monad` во Flick укладываются в пару строк:

```flick
# type Sheep = Sheep {
#   name : String;
#   mother : Option Sheep;
#   father : Option Sheep;
# }
# mother : Sheep -> Option Sheep
# let mother (Sheep s) = s.mother
# father : Sheep -> Option Sheep
# let father (Sheep s) = s.father
// Sequence a list of applicative/monadic actions
sequence_m : Applicative m => List (m a) -> m (List a)
let sequence_m =
  List.fold_right (fun action acc -> map2 (fun x xs -> List.append [x] xs) action acc) (pure []) _

sequence_unit : Applicative m => List (m Unit) -> m Unit
let sequence_unit = List.fold_right (map2 (fun () () -> ())) (pure ()) _

// Map a monadic function over a list
map_m : Applicative m => (a -> m b) -> List a -> m (List b)
let map_m f xs = sequence_m (List.map f xs)

// Monadic left fold
fold_m : Monad m => (b -> a -> m b) -> b -> List a -> m b
let rec fold_m step acc xs =
  match xs with
  | [] -> pure acc
  | [x, ...rest] -> do {
    next <- step acc x
    fold_m step next rest
  }

// Trace any lineage path through our cloned-sheep family tree:
trace_family : Sheep -> List (Sheep -> Option Sheep) -> Option Sheep
let trace_family = fold_m (fun sheep lookup -> lookup sheep)

paternal_grandmother : Sheep -> Option Sheep
let paternal_grandmother = trace_family _ [father, mother]

// Conditional execution & guards
when_m : Applicative m => Bool -> m Unit -> m Unit
let when_m cond action = if cond then action else pure ()

guard_m : Alternative m => Bool -> m Unit
let guard_m cond = if cond then pure () else nothing

// Lifting functions: Prelude `map` is `liftM` and `map2` is `liftM2`;
// higher arities compose cleanly with applicative `and` in `do`:
lift_m3 :
  forall m a b c d.
  Applicative m =>
  (a^u -> b^v -> c^w -> d)^k -> (m a)^r -> (m b)^r -> (m c)^r -> (m d)^(k + r)
let lift_m3 f ma mb mc = do {
  a <- ma and b <- mb and c <- mc
  pure (f a b c)
}

// Choice fold `msum`
msum : Alternative m => List (m a) -> m a
let msum = List.fold_right or_else nothing _
```

---

# Часть II. Каталог стандартных монад

Каждая монада ниже инкапсулирует одну стратегию вычисления:

| Монада | Тип вычисления | Стратегия связывания (`flat_map`) |
| - | - | - |
| `Identity a` | Чистое значение (база трансформеров) | Применяет `f` напрямую к обёрнутому значению |
| `Option a` | Вычисление, которое может не дать ответа | `None` пропускает `f`; `Some x` передаёт `x` в `f` |
| `Result e a` | Вычисление, которое может завершиться ошибкой `e` | `Err e` пропускает `f`; `Ok x` передаёт `x` в `f` |
| `List a` / `Seq a` | Недетерминированный поиск с несколькими ответами | Применяет `f` ко всем ветвям и объединяет результаты (`Seq` делает это лениво) |
| `Eff r e a` | Вычисление с сервисами `r` и ошибками `e` | Выполняет шаги по порядку в среде выполнения Flick |
| `State s a` | Вычисление с протягиваемым состоянием `s` | Передаёт `(значение, новое_состояние)` в следующий переход |
| `Reader r a` | Вычисление с общим окружением `r` | Передаёт одно и то же окружение `r` обоим шагам |
| `Writer w a` | Вычисление с накоплением журнала `Monoid w` | Выполняет `f` и соединяет журналы через `combine` |
| `Cont r a` | Вычисление в стиле передаваемых продолжений (`call_cc`) | Встраивает `f` в цепочку продолжений |

## Монада `Identity`

`Identity a` не добавляет никаких эффектов: `flat_map f (Identity x)` просто
вычисляет `f x`. Главная её роль: служить чистой базой под стеком трансформеров
(например, `State s a` получается как `StateT s Identity a`).

```flick
type Identity a = Identity a
  deriving Eq, Show

run_identity : (Identity a)^c -> a^c
let run_identity (Identity value) = value

instance Functor Identity =
  let map f (Identity value) = Identity (f value)

instance Applicative Identity =
  let pure value = Identity value
  let map2 f (Identity left) (Identity right) = Identity (f left right)

instance Monad Identity =
  let flat_map f (Identity value) = f value
```

## Монада `Option`

`Option` встроен в Прелюдию вместе с экземплярами `Functor`, `Applicative`,
`Monad` и `Alternative`. Ниже приведён классический пример поиска почтовых
настроек по полному имени с запасным поиском по прозвищу через `or_else`:

```flick
import OrderedMap

type MailPref =
  | Html
  | Plain
  deriving Eq, Show

type alias MailSystem = {
  full_names : OrderedMap.OrderedMap String String;
  nicknames : OrderedMap.OrderedMap String String;
  prefs : OrderedMap.OrderedMap String MailPref;
}

get_mail_pref : MailSystem -> String -> Option MailPref
let get_mail_pref sys name = do {
  addr <- or_else (OrderedMap.get name sys.full_names) (OrderedMap.get name sys.nicknames)
  OrderedMap.get addr sys.prefs
}
```

## Монада ошибок (`Result`) и класс `MonadError`

Во Flick тип `Result e` уже реализует `Monad` из Прелюдии. Класс `MonadError`
с функциональной зависимостью `| m -> e` добавляет общие операции `throw_error`
и `catch_error` для `Result e`, а позже и для стеков трансформеров.

Пример разбора шестнадцатеричных чисел из *All About Monads*: при недопустимом
символе сохраняется индекс ошибки, а `catch_error` превращает сбой в понятное
сообщение:

```flick
class Monad m => MonadError (m : Type -> Type) e | m -> e =
  throw_error : forall c a. e^c -> (m a)^c
  catch_error : forall c d a. (e^v -> (m a)^(c + v))^c -> (m a)^d -> (m a)^(c + d)

instance MonadError (Result e) e =
  let throw_error = Err
  let catch_error handler = fun
    | Err problem -> handler problem
    | Ok value -> Ok value

type alias ParseError = { location : Int; reason : String }

hex_digit_value : String -> Option Int
let hex_digit_value ch =
  match ch with
  | "0" -> Some 0
  | "1" -> Some 1
  | "2" -> Some 2
  | "3" -> Some 3
  | "4" -> Some 4
  | "5" -> Some 5
  | "6" -> Some 6
  | "7" -> Some 7
  | "8" -> Some 8
  | "9" -> Some 9
  | "a" | "A" -> Some 10
  | "b" | "B" -> Some 11
  | "c" | "C" -> Some 12
  | "d" | "D" -> Some 13
  | "e" | "E" -> Some 14
  | "f" | "F" -> Some 15
  | _ -> None

parse_hex_digit : String -> Int -> Result ParseError Int
let parse_hex_digit ch idx =
  match hex_digit_value ch with
  | Some d -> pure d
  | None -> throw_error { location = idx; reason = "Invalid character '\{ch}'" }

parse_hex : String -> Result ParseError Int
let parse_hex input =
  let chars = String.split "" input
  go : List String -> Int -> Int -> Result ParseError Int
  let rec go rest acc idx =
    match rest with
    | [] -> pure acc
    | [c, ...cs] -> do {
      d <- parse_hex_digit c idx
      go cs (acc * 16 + d) (idx + 1)
    }
  go chars 0 1

convert_hex : String -> String
let convert_hex input =
  let handled =
    catch_error
      (fun err -> pure "At index \{err.location}: \{err.reason}")
      (map show (parse_hex input))
  Result.with_default "" handled
```

## Монада `List` (и `Seq`)

Классическое применение `List` как недетерминированной монады: разбор
неоднозначной грамматики. Строка `"dead"` подходит и как шестнадцатеричное
число (`57005`), и как слово (`"dead"`), а `"10"` даёт и десятичное `10`, и
шестнадцатеричное `16`:

```flick
type Parsed =
  | Digit Int
  | Hex Int
  | Word String
  deriving Eq, Show

# hex_digit_value : String -> Option Int
# let hex_digit_value ch =
#   match ch with
#   | "0" -> Some 0 | "1" -> Some 1 | "2" -> Some 2 | "3" -> Some 3 | "4" -> Some 4
#   | "5" -> Some 5 | "6" -> Some 6 | "7" -> Some 7 | "8" -> Some 8 | "9" -> Some 9
#   | "a" | "A" -> Some 10 | "b" | "B" -> Some 11 | "c" | "C" -> Some 12
#   | "d" | "D" -> Some 13 | "e" | "E" -> Some 14 | "f" | "F" -> Some 15
#   | _ -> None
# fold_m : Monad m => (b -> a -> m b) -> b -> List a -> m b
# let rec fold_m step acc xs =
#   match xs with
#   | [] -> pure acc
#   | [x, ...rest] -> do {
#     next <- step acc x
#     fold_m step next rest
#   }
is_ascii_letter : String -> Bool
let is_ascii_letter ch = (ch >= "a" && ch <= "z") || (ch >= "A" && ch <= "Z")

parse_hex_step : Parsed -> String -> List Parsed
let parse_hex_step state ch =
  match state with
  | Hex n ->
    match hex_digit_value ch with
    | Some d -> pure (Hex (n * 16 + d))
    | None -> nothing
  | Digit _ | Word _ -> nothing

parse_digit_step : Parsed -> String -> List Parsed
let parse_digit_step state ch =
  match state with
  | Digit n ->
    match Int.parse ch with
    | Some d -> pure (Digit (n * 10 + d))
    | None -> nothing
  | Hex _ | Word _ -> nothing

parse_word_step : Parsed -> String -> List Parsed
let parse_word_step state ch =
  match state with
  | Word s -> if is_ascii_letter ch then pure (Word (s ++ ch)) else nothing
  | Hex _ | Digit _ -> nothing

parse_char : Parsed -> String -> List Parsed
let parse_char state ch =
  or_else (parse_hex_step state ch) (or_else (parse_digit_step state ch) (parse_word_step state ch))

parse_arg : String -> List Parsed
let parse_arg input = do {
  init <- or_else (pure (Hex 0)) (or_else (pure (Digit 0)) (pure (Word "")))
  fold_m parse_char init (String.split "" input)
}
```

## Монада `Eff` (аналог `IO` во Flick)

В Haskell `IO` собирает все внешние эффекты в одну монолитную одностороннюю
монаду. Во Flick отложенные вычисления с эффектами имеют тип `Eff r e a` и
точно указывают строку сервисов `r` (например `{Host.Console}` или `{Users, Log}`)
и строку типизированных ошибок `e` (например `{NotFound}`).

У `Eff r e` есть экземпляры `Functor`, `Applicative` и `Monad` из Прелюдии, так
что обобщённый монадический код работает и с ним. Поскольку `Monad (Eff r e)`
фиксирует одни и те же `r` и `e`, в обычном коде на Flick используют прямые
стрелки `->{r; e}` (они автоматически объединяют строки разных вызовов), а
`task { ... }` и `Eff` применяют, когда вычисление нужно сохранить или передать
как значение:

```flick
import Host
import Platform

translate_char : List String -> List String -> String -> String
let rec translate_char from_chars to_chars ch =
  match (from_chars, to_chars) with
  | ([], _) -> ch
  | ([x, ...xs], []) -> if x == ch then " " else translate_char xs [] ch
  | ([x, ...xs], [y]) -> if x == ch then y else translate_char xs [y] ch
  | ([x, ...xs], [y, ...ys]) -> if x == ch then y else translate_char xs ys ch

translate_string : String -> String -> String -> String
let translate_string set1 set2 text =
  let from_cs = String.split "" set1
  let to_cs = String.split "" set2
  text
  |> String.split ""
  |> List.map (translate_char from_cs to_cs)
  |> String.join ""

// Cold `Eff` computation built with `task` (preferred over `do` for `Eff`
// because direct calls inside `task` join rows automatically)
print_translated : String -> String -> String -> Eff {Host.Console} none Unit
let print_translated set1 set2 text = task {
  let out = translate_string set1 set2 text
  Platform.stdout_line out
}
```

## Монада `State`

`State s a` протягивает состояние `s` через чистые вычисления без ручной
передачи пар `(v1, s1)`, `(v2, s2)`. Как и в разделе об `Identity`, обычный
`State s a` получается применением трансформера `StateT s` к `Identity`. Ниже
показан детерминированный линейный конгруэнтный генератор псевдослучайных чисел
в `State Int`:

```flick
# type Identity a = Identity a
# run_identity : (Identity a)^c -> a^c
# let run_identity (Identity value) = value
# instance Functor Identity =
#   let map f (Identity value) = Identity (f value)
# instance Applicative Identity =
#   let pure value = Identity value
#   let map2 f (Identity left) (Identity right) = Identity (f left right)
# instance Monad Identity =
#   let flat_map f (Identity value) = f value
type StateT s (m : Type -> Type) a = StateT (s -> m (a, s))

run_state_t : (StateT s m a)^c -> s^d -> (m (a, s))^(c + d)
let run_state_t (StateT step) initial = step initial

instance Functor m => Functor (StateT s m) =
  let map f (StateT step) =
    StateT (fun s -> map (fun (a, s1) -> (f a, s1)) (step s))

instance Monad m => Applicative (StateT s m) =
  let pure value = StateT (fun s -> pure (value, s))
  let map2 f left right =
    StateT (fun s -> do {
      (a, s1) <- run_state_t left s
      (b, s2) <- run_state_t right s1
      pure (f a b, s2)
    })

instance Monad m => Monad (StateT s m) =
  let flat_map f action =
    StateT (fun s -> do {
      (a, s1) <- run_state_t action s
      run_state_t (f a) s1
    })

class Monad m => MonadState (m : Type -> Type) s | m -> s =
  get : m s
  put : forall c. s^c -> (m Unit)^c

instance Monad m => MonadState (StateT s m) s =
  let get = StateT (fun s -> pure (s, s))
  let put next = StateT (fun _ -> pure ((), next))

// Derive the plain `State` monad by applying `StateT` to `Identity`
type alias State s a = StateT s Identity a

run_state : (State s a)^c -> s^d -> (a, s)^(c + d)
let run_state action initial = run_identity (run_state_t action initial)

// Deterministic PRNG stepping a seed inside `State Int`
next_raw : State Int Int
let next_raw = do {
  seed <- get
  let next = (seed * 1103515245 + 12345) % 2147483647
  let positive = if next < 0 then 0 - next else next
  put positive
  pure positive
}

next_in_range : Int -> Int -> State Int Int
let next_in_range lo hi = do {
  raw <- next_raw
  pure (lo + raw % (hi - lo + 1))
}

type Sample = Sample Int Bool Int
  deriving Show

make_random_sample : Int -> (Sample, Int)
let make_random_sample =
  let gen = do {
    n <- next_in_range 1 100
    flag <- next_in_range 0 1
    m <- next_in_range (0 - n) n
    pure (Sample n (flag == 1) m)
  }
  run_state gen
```

## Монада `Reader`

`Reader r a` моделирует вычисления, читающие общее неизменяемое окружение `r` и
способные запускать подвычисления в локально изменённом окружении через `local`.

Ниже показан пример подстановки шаблонов из *All About Monads*, где включаемые
шаблоны получают дополнительные локальные переменные через `local`:

```flick
import OrderedMap

type Reader r a = Reader (r -> a)

run_reader : Reader r a -> r -> a
let run_reader (Reader f) env = f env

instance Functor (Reader r) =
  let map f (Reader g) = Reader (fun env -> f (g env))

instance Applicative (Reader r) =
  let pure a = Reader (fun _ -> a)
  let map2 f (Reader l) (Reader r) = Reader (fun env -> f (l env) (r env))

instance Monad (Reader r) =
  let flat_map f (Reader g) = Reader (fun env -> run_reader (f (g env)) env)

class Monad m => MonadReader (m : Type -> Type) r | m -> r =
  ask : m r
  local : forall c d a. (r^v -> r^(c + v))^c -> (m a)^d -> (m a)^(c + d)

instance MonadReader (Reader r) r =
  let ask = Reader identity
  let local f (Reader g) = Reader (fun env -> g (f env))

asks : forall c m r a. MonadReader m r => (r^v -> a)^c -> (m a)^c
let asks = map _ ask

type Template =
  | Text String
  | Var Template
  | Include Template (List (Template, Template))
  | Compound (List Template)

type alias TemplateEnv = {
  templates : OrderedMap.OrderedMap String Template;
  variables : OrderedMap.OrderedMap String String;
}

add_defs : List (String, String) -> TemplateEnv -> TemplateEnv
let add_defs defs env =
  let updated =
    List.fold_left (fun acc (k, v) -> OrderedMap.insert k v acc) env.variables defs
  { ...env; variables = updated }

# sequence_m : Applicative m => List (m a) -> m (List a)
# let sequence_m =
#   List.fold_right (fun action acc -> map2 (fun x xs -> List.append [x] xs) action acc) (pure []) _
# map_m : Applicative m => (a -> m b) -> List a -> m (List b)
# let map_m f xs = sequence_m (List.map f xs)
resolve : Template -> Reader TemplateEnv String
let rec resolve = fun
  | Text s -> pure s
  | Var name_tpl -> do {
    name <- resolve name_tpl
    found <- asks (OrderedMap.get name _.variables)
    pure (Option.with_default "" found)
  }
  | Include name_tpl defs -> do {
    name <- resolve name_tpl
    body <- asks (OrderedMap.get name _.templates)
    match body with
    | None -> pure ""
    | Some inner -> do {
      pairs <-
        map_m
          (fun (k_tpl, v_tpl) -> do {
            k <- resolve k_tpl
            v <- resolve v_tpl
            pure (k, v)
          })
          defs
      local (add_defs pairs) (resolve inner)
    }
  }
  | Compound parts -> map (String.join "") (map_m resolve parts)
```

## Монада `Writer`

`Writer w a` хранит пару из значения и накапливаемого журнала `w` с ограничением
`Monoid w` (`empty` и `combine`). Пример фильтра пакетов с операциями `tell`,
`listen`, `pass` и `censor`:

```flick
type Writer w a = Writer (a, w)

run_writer : Writer w a -> (a, w)
let run_writer (Writer pair) = pair

instance Functor (Writer w) =
  let map f (Writer (a, w)) = Writer (f a, w)

instance Monoid w => Applicative (Writer w) =
  let pure a = Writer (a, empty)
  let map2 f (Writer (a, w1)) (Writer (b, w2)) = Writer (f a b, combine w1 w2)

instance Monoid w => Monad (Writer w) =
  let flat_map f (Writer (a, w1)) =
    let (b, w2) = run_writer (f a)
    Writer (b, combine w1 w2)

class (Monad m, Monoid w) => MonadWriter (m : Type -> Type) w | m -> w =
  tell : forall c. w^c -> (m Unit)^c
  listen : forall c a. (m a)^c -> (m (a, w))^c
  pass : forall c d a. (m (a, (w -> w)^c))^d -> (m a)^(c + d)

instance Monoid w => MonadWriter (Writer w) w =
  let tell w = Writer ((), w)
  let listen (Writer (a, w)) = Writer ((a, w), w)
  let pass (Writer ((a, modify), w)) = Writer (a, modify w)

censor : MonadWriter m w => (w -> w) -> m a -> m a
let censor f action = pass (map (_, f) action)

// Firewall packet filtering example
type Action =
  | Accept
  | Reject

type alias Packet = { src : String; dst : String; payload : String }
type alias Rule = { action : Action; match_src : String; log_it : Bool }
type alias LogEntry = { count : Int; msg : String }

log_msg : String -> Writer (List LogEntry) Unit
let log_msg msg = tell [{ count = 1; msg }]

filter_one : List Rule -> Packet -> Writer (List LogEntry) (Option Packet)
let filter_one rules packet =
  match List.find (_.match_src == packet.src) rules with
  | None -> do {
    log_msg "DROPPING UNMATCHED PACKET from \{packet.src}"
    pure None
  }
  | Some rule -> do {
    if rule.log_it then log_msg "MATCH \{rule.match_src} -> \{packet.dst}" else pure ()
    match rule.action with
    | Accept -> pure (Some packet)
    | Reject -> pure None
  }
```

## Монада продолжений (`Cont`)

`Cont r a` записывает вычисление в стиле передаваемых продолжений (CPS): получив
функцию `a -> r`, которая описывает «остаток программы», оно возвращает итоговый
результат `r`.

Функция `call_cc` («вызвать с текущим продолжением») передаёт в ваш блок
продолжение выхода `exit`, позволяющее мгновенно прервать вложенные вычисления:

```flick
type Cont r a = Cont ((a -> r) -> r)

run_cont : (Cont r a)^c -> (a -> r) -> r^c
let run_cont (Cont f) k = f k

instance Functor (Cont r) =
  let map f (Cont c) = Cont (fun k -> c (fun a -> k (f a)))

instance Applicative (Cont r) =
  let pure x = Cont (_ x)
  let map2 f (Cont ca) (Cont cb) = Cont (fun k -> ca (fun a -> cb (fun b -> k (f a b))))

instance Monad (Cont r) =
  let flat_map f (Cont c) = Cont (fun k -> c (fun a -> run_cont (f a) k))

call_cc : ((a -> Cont r b) -> Cont r a) -> Cont r a
let call_cc f = Cont (fun k -> run_cont (f (fun a -> Cont (fun _ -> k a))) k)

// Nested escape continuations (Example 18 from All About Monads):
// `exit1` escapes both scopes; `exit2` escapes only the inner scope.
inner_step : Int -> List String -> (String -> Cont String Unit) -> Cont String Int
let inner_step n half_digits exit1 =
  call_cc (fun exit2 -> do {
    if List.length half_digits < 3 then exit2 (List.length half_digits) else pure ()
    if List.length half_digits < 5 then exit2 n else pure ()
    if List.length half_digits < 7 then
      exit1 (String.join "" (List.reverse half_digits))
    else
      pure ()
    pure (List.length half_digits * 10)
  })

describe_number : Int -> String
let describe_number n =
  run_cont
    (do {
      str <-
        call_cc (fun exit1 -> do {
          if n < 10 then exit1 (show n) else pure ()
          let half_digits = String.split "" (show (n / 2))
          n_prime <- inner_step n half_digits exit1
          pure "(digits = \{List.length half_digits}) \{n_prime}"
        })
      pure "Answer: \{str}"
    })
    identity
```

В прикладном коде во Flick для раннего выхода обычно гораздо яснее объявить
алгебраический эффект `abort` (`effect Escape = abort escape : forall b. String ->{} b`),
чем писать ручной CPS с `Cont` и `call_cc`; см.
[Задачу о ходе коня](../the-knights-tour/#второе-решение-ранний-выход-через-алгебраический-эффект-abort).

---

# Часть III. Монады в реальных задачах

## Совмещение монад и трансформеры монад

Реальным программам редко хватает одной монады: часто нужны состояние **и**
поиск с возвратом, либо конфигурация, журнал и ошибки одновременно.

Попытка совместить две монады вручную (например, вложить `Eff` внутрь `Cont`)
быстро засоряет каждую строку обёртками. **Трансформеры монад** решают эту
задачу, параметризуя монаду произвольной внутренней монадой `m : Type -> Type`:

| Обычная монада | Трансформер | Обычный тип | Тип с трансформером |
| - | - | - | - |
| `Option` | `MaybeT m a` | `Option a` | `m (Option a)` |
| `Result e` | `ExceptT e m a` | `Result e a` | `m (Result e a)` |
| `State s` | `StateT s m a` | `s -> (a, s)` | `s -> m (a, s)` |
| `Reader r` | `ReaderT r m a` | `r -> a` | `r -> m a` |
| `Writer w` | `WriterT w m a` | `(a, w)` | `m (a, w)` |
| `Cont r` | `Cont (m r) a` | `(a -> r) -> r` | `(a -> m r) -> m r` |

Во Flick класс `MonadTrans` использует квантифицированное ограничение
суперкласса, доказывающее, что `t m` остаётся `Monad` для любой `Monad m`:

```flick
class (forall m. Monad m => Monad (t m)) =>
  MonadTrans (t : (Type -> Type) -> Type -> Type) =
  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c
```

Подъём вычисления `Eff` в `Cont (Eff r e res)` (пример 21 из *All About Monads*)
записывается через `bind_eff`:

```flick
# type Cont r a = Cont ((a -> r) -> r)
# run_cont : (Cont r a)^c -> (a -> r) -> r^c
# let run_cont (Cont f) k = f k
# instance Functor (Cont r) =
#   let map f (Cont c) = Cont (fun k -> c (fun a -> k (f a)))
# instance Applicative (Cont r) =
#   let pure x = Cont (_ x)
#   let map2 f (Cont ca) (Cont cb) = Cont (fun k -> ca (fun a -> cb (fun b -> k (f a b))))
# instance Monad (Cont r) =
#   let flat_map f (Cont c) = Cont (fun k -> c (fun a -> run_cont (f a) k))
# call_cc : ((a -> Cont r b) -> Cont r a) -> Cont r a
# let call_cc f = Cont (fun k -> run_cont (f (fun a -> Cont (fun _ -> k a))) k)
lift_eff_cont : Eff re ee a -> Cont (Eff re ee res) a
let lift_eff_cont ma = Cont (bind_eff ma _)

cont_with_eff : Int -> Eff none none String
let cont_with_eff n =
  run_cont
    (do {
      s <-
        call_cc (fun exit -> do {
          if n < 10 then exit (show n) else pure ()
          doubled <- lift_eff_cont (pure (n * 2))
          pure (show doubled)
        })
      pure "Answer: \{s}"
    })
    pure
```

## Устройство `StateT` и связка `StateT` с `List` (головоломка о калотанцах)

Когда `StateT s` оборачивает `Alternative`-монаду вроде `List`, каждое `or_else`
**разветвляет** состояние по обеим ветвям, а `nothing` и охранные `if cond` в
`do` автоматически отсекают противоречивые ветви:

```flick
class (forall m. Monad m => Monad (t m)) =>
  MonadTrans (t : (Type -> Type) -> Type -> Type) =
  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c

type StateT s (m : Type -> Type) a = StateT (s -> m (a, s))

run_state_t : (StateT s m a)^c -> s^d -> (m (a, s))^(c + d)
let run_state_t (StateT step) initial = step initial

eval_state_t : Functor m => s^d -> (StateT s m a)^c -> (m a)^(c + d)
let eval_state_t initial action = map (fun (value, _) -> value) (run_state_t action initial)

instance Functor m => Functor (StateT s m) =
  let map f (StateT step) =
    StateT (fun s -> map (fun (a, s1) -> (f a, s1)) (step s))

instance Monad m => Applicative (StateT s m) =
  let pure value = StateT (fun s -> pure (value, s))
  let map2 f left right =
    StateT (fun s -> do {
      (a, s1) <- run_state_t left s
      (b, s2) <- run_state_t right s1
      pure (f a b, s2)
    })

instance Monad m => Monad (StateT s m) =
  let flat_map f action =
    StateT (fun s -> do {
      (a, s1) <- run_state_t action s
      run_state_t (f a) s1
    })

instance (Monad m, Alternative m) => Alternative (StateT s m) =
  let nothing = StateT (fun _ -> nothing)
  let or_else (StateT l) (StateT r) = StateT (fun s -> or_else (l s) (r s))

instance MonadTrans (StateT s) =
  let lift action =
    StateT (fun s -> do {
      value <- action
      pure (value, s)
    })
```

Применим `StateT ProblemState List` к классической **головоломке о калотанцах**
из примера 24 *All About Monads*: мужчины племени всегда говорят правду, женщины
никогда не произносят подряд два истинных или два ложных утверждения; первый
родитель сказал: «Киби ответил: „Я мальчик“», второй добавил: «Киби девочка.
Киби солгал». Требуется определить пол обоих родителей и ребёнка:

```flick
import OrderedMap

# type StateT s (m : Type -> Type) a = StateT (s -> m (a, s))
# run_state_t : (StateT s m a)^c -> s^d -> (m (a, s))^(c + d)
# let run_state_t (StateT step) initial = step initial
# eval_state_t : Functor m => s^d -> (StateT s m a)^c -> (m a)^(c + d)
# let eval_state_t initial action = map (fun (value, _) -> value) (run_state_t action initial)
# instance Functor m => Functor (StateT s m) =
#   let map f (StateT step) =
#     StateT (fun s -> map (fun (a, s1) -> (f a, s1)) (step s))
# instance Monad m => Applicative (StateT s m) =
#   let pure value = StateT (fun s -> pure (value, s))
#   let map2 f left right =
#     StateT (fun s -> do {
#       (a, s1) <- run_state_t left s
#       (b, s2) <- run_state_t right s1
#       pure (f a b, s2)
#     })
# instance Monad m => Monad (StateT s m) =
#   let flat_map f action =
#     StateT (fun s -> do {
#       (a, s1) <- run_state_t action s
#       run_state_t (f a) s1
#     })
# instance (Monad m, Alternative m) => Alternative (StateT s m) =
#   let nothing = StateT (fun _ -> nothing)
#   let or_else (StateT l) (StateT r) = StateT (fun s -> or_else (l s) (r s))
type Predicate =
  | Is String String
  | Equal String String
  | And Predicate Predicate
  | Or Predicate Predicate
  | Not Predicate

type alias Vars = OrderedMap.OrderedMap String String
type alias ProblemState = { vars : Vars; constraints : List Predicate }
type alias NDS a = StateT ProblemState List a

implies : Predicate -> Predicate -> Predicate
let implies a b = Not (And a (Not b))

xor_pred : Predicate -> Predicate -> Predicate
let xor_pred a b = Or (And a (Not b)) (And (Not a) b)

check_pred : Predicate -> Vars -> Option Bool
let rec check_pred pred vars =
  match pred with
  | Is v expected -> map (== expected) (OrderedMap.get v vars)
  | Equal v1 v2 -> map2 (==) (OrderedMap.get v1 vars) (OrderedMap.get v2 vars)
  | And p1 p2 -> map2 (fun a b -> a && b) (check_pred p1 vars) (check_pred p2 vars)
  | Or p1 p2 -> map2 (fun a b -> a || b) (check_pred p1 vars) (check_pred p2 vars)
  | Not p -> map not (check_pred p vars)

get_st : NDS ProblemState
let get_st = StateT (fun s -> [(s, s)])

put_st : ProblemState -> NDS Unit
let put_st next = StateT (fun _ -> [((), next)])

set_var : String -> String -> NDS Unit
let set_var name value = do {
  st <- get_st
  put_st { ...st; vars = OrderedMap.insert name value st.vars }
}

is_consistent : Bool -> NDS Bool
let is_consistent allow_partial = do {
  st <- get_st
  let checks = List.map (fun p -> Option.with_default allow_partial (check_pred p st.vars)) st.constraints
  pure (List.all identity checks)
}

try_all_values : String -> NDS Unit
let try_all_values var = do {
  or_else (set_var var "male") (set_var var "female")
  ok <- is_consistent true
  if ok
  pure ()
}

said : String -> Predicate -> Predicate
let said speaker stmt = implies (Is speaker "male") stmt

said_both : String -> Predicate -> Predicate -> Predicate
let said_both speaker p1 p2 =
  And
    (implies (Is speaker "male") (And p1 p2))
    (implies (Is speaker "female") (xor_pred p1 p2))

lied : String -> Predicate -> Predicate
let lied speaker stmt = xor_pred (And (said speaker stmt) (Not stmt)) (And (said speaker (Not stmt)) stmt)

solve_kalotan : Option (List (String, String))
let solve_kalotan =
  let problem = {
    vars = OrderedMap.empty;
    constraints = [
      Not (Equal "parent1" "parent2"),
      said "parent1" (said "child" (Is "child" "male")),
      said_both "parent2" (Is "child" "female") (lied "child" (Is "child" "male")),
    ];
  }
  let search = do {
    try_all_values "parent1"
    try_all_values "parent2"
    try_all_values "child"
    ok <- is_consistent false
    if ok
    st <- get_st
    pure (Seq.to_list (OrderedMap.to_seq st.vars))
  }
  List.head (eval_state_t problem search)
```

`solve_kalotan` находит единственное решение: `parent1` равен `"female"`,
`parent2` равен `"male"`, а `child` (Киби) равен `"female"`.

## Управление стеком трансформеров

### Выбор порядка трансформеров

При составлении стека **порядок меняет поведение**:

- `StateT s (Result e) a` раскрывается в `s -> Result e (a, s)`: ошибка
  возвращает `Err e` и отбрасывает промежуточное состояние;
- `ExceptT e (State s) a` раскрывается в `s -> (Result e a, s)`: при ошибке
  состояние, достигнутое к моменту сбоя, сохраняется.

Выбирайте порядок в зависимости от того, должно ли состояние откатываться или
сохраняться при ошибке.

### Многослойные стеки (`WriterT` + `StateT` + `List`) и подъём вычислений

Если поставить `WriterT (List String)` поверх `StateT QueensState List`, поиск
расстановки N ферзей одновременно перебирает допустимые позиции и ведёт журнал
для каждой выжившей ветви, а классы возможностей (`MonadState`, `MonadWriter`)
отделяют вспомогательные функции от конкретного порядка стека:

```flick
# class (forall m. Monad m => Monad (t m)) =>
#   MonadTrans (t : (Type -> Type) -> Type -> Type) =
#   lift : forall c m a. Monad m => (m a)^c -> (t m a)^c
# class Monad m => MonadState (m : Type -> Type) s | m -> s =
#   get : m s
#   put : forall c. s^c -> (m Unit)^c
# class (Monad m, Monoid w) => MonadWriter (m : Type -> Type) w | m -> w =
#   tell : forall c. w^c -> (m Unit)^c
# type StateT s (m : Type -> Type) a = StateT (s -> m (a, s))
# run_state_t : (StateT s m a)^c -> s^d -> (m (a, s))^(c + d)
# let run_state_t (StateT step) initial = step initial
# instance Functor m => Functor (StateT s m) =
#   let map f (StateT step) =
#     StateT (fun s -> map (fun (a, s1) -> (f a, s1)) (step s))
# instance Monad m => Applicative (StateT s m) =
#   let pure value = StateT (fun s -> pure (value, s))
#   let map2 f left right =
#     StateT (fun s -> do {
#       (a, s1) <- run_state_t left s
#       (b, s2) <- run_state_t right s1
#       pure (f a b, s2)
#     })
# instance Monad m => Monad (StateT s m) =
#   let flat_map f action =
#     StateT (fun s -> do {
#       (a, s1) <- run_state_t action s
#       run_state_t (f a) s1
#     })
# instance MonadTrans (StateT s) =
#   let lift action =
#     StateT (fun s -> do {
#       value <- action
#       pure (value, s)
#     })
# instance Monad m => MonadState (StateT s m) s =
#   let get = StateT (fun s -> pure (s, s))
#   let put next = StateT (fun _ -> pure ((), next))
type WriterT w (m : Type -> Type) a = WriterT (m (a, w))

run_writer_t : (WriterT w m a)^c -> (m (a, w))^c
let run_writer_t (WriterT action) = action

instance Functor m => Functor (WriterT w m) =
  let map f (WriterT action) = WriterT (map (fun (a, w) -> (f a, w)) action)

instance (Monoid w, Applicative m) => Applicative (WriterT w m) =
  let pure a = WriterT (pure (a, empty))
  let map2 f (WriterT l) (WriterT r) =
    WriterT (map2 (fun (a, w1) (b, w2) -> (f a b, combine w1 w2)) l r)

instance (Monoid w, Monad m) => Monad (WriterT w m) =
  let flat_map f (WriterT action) =
    WriterT
      (do {
        (a, w1) <- action
        (b, w2) <- run_writer_t (f a)
        pure (b, combine w1 w2)
      })

instance Monoid w => MonadTrans (WriterT w) =
  let lift action = WriterT (map (_, empty) action)

instance (Monoid w, Monad m) => MonadWriter (WriterT w m) w =
  let tell w = WriterT (pure ((), w))

instance (Monoid w, MonadState m s) => MonadState (WriterT w m) s =
  let get = lift get
  let put next = lift (put next)

// Concrete stack: WriterT over StateT over List
type alias QueensState = { placed : List (Int, Int) }
type alias QueensM a = WriterT (List String) (StateT QueensState List) a

// Give deep lifts a clear domain name rather than repeating `lift (lift ...)`
choose_col : List Int -> QueensM Int
let choose_col cols = lift (lift cols)

prune_branch : QueensM Unit
let prune_branch = lift (lift [])

attacks : (Int, Int) -> (Int, Int) -> Bool
let attacks (r1, c1) (r2, c2) =
  let dr = r1 - r2
  let dc = c1 - c2
  c1 == c2 || dr == dc || dr == 0 - dc

place_queen : Int -> Int -> QueensM Unit
let place_queen size row = do {
  st <- get
  col <- choose_col (List.range 0 size)
  let safe = not (List.any (attacks (row, col)) st.placed)
  if safe then
    do {
      tell ["row \{row} -> col \{col}"]
      put { placed = [(row, col)] ++ st.placed }
    }
  else
    prune_branch
}
```

Если функции достаточно `MonadWriter m (List String)` или `MonadState m Int`,
указывайте в сигнатуре полиморфное ограничение. А там, где всё же приходится
поднимать действие через несколько слоёв, прячьте `lift (lift ...)` за одним
именованным помощником вроде `choose_col`, чтобы смена стека затрагивала лишь
одну строку.

## Физическая аналогия: сборочный конвейер

Монаду удобно представлять как автоматизированную линию сборки:

1. **Лотки** (`Tray a`) перевозят детали по конвейерной ленте.
2. **Загрузчик** (`pure`) кладёт сырую деталь в лоток.
3. **Соединитель** (`flat_map`) открывает приехавший лоток, решает, подавать ли
   его содержимое следующему станку, и возвращает результат обратно на ленту.

Поскольку механика лотков и ленты отделена от рабочих станков, можно заменить
`Tray a` (как `Option a`: пустой лоток при браке) на `Tray2 a` (как
`Result String a`: лоток с отчётом о поломке), не переписывая саму линию сборки:

```flick
type Wood = Wood String
type Chopsticks = Chopsticks String
type Wrapped a = Wrapped a

type Tray a =
  | EmptyTray
  | Contains a

instance Functor Tray =
  let map f = fun
    | EmptyTray -> EmptyTray
    | Contains x -> Contains (f x)

instance Applicative Tray =
  let pure = Contains
  let map2 f l r =
    match (l, r) with
    | (Contains a, Contains b) -> Contains (f a b)
    | _ -> EmptyTray

instance Monad Tray =
  let flat_map f = fun
    | EmptyTray -> EmptyTray
    | Contains x -> f x

make_chopsticks : Wood -> Tray Chopsticks
let make_chopsticks (Wood grain) =
  if grain == "" then EmptyTray else Contains (Chopsticks "rough-\{grain}")

polish_chopsticks : Chopsticks -> Tray Chopsticks
let polish_chopsticks (Chopsticks s) = Contains (Chopsticks "polished-\{s}")

wrap_chopsticks : Chopsticks -> Tray (Wrapped Chopsticks)
let wrap_chopsticks c = Contains (Wrapped c)

assembly_line : Wood -> Tray (Wrapped Chopsticks)
let assembly_line wood = do {
  rough <- make_chopsticks wood
  smooth <- polish_chopsticks rough
  wrap_chopsticks smooth
}
```

После замены `Tray` на `Result String` функция `assembly_line` остаётся прежней,
но при браке сразу показывает, какой именно станок дал сбой.

## Монады и встроенные эффекты Flick

Во Flick оба инструмента полноценны, и у каждого своя область применения:

- **Монады и трансформеры** хороши для чистых вычислительных стратегий:
  недетерминизма (`List`, `Seq`), поиска с возвратом (`StateT s List`,
  `ChoiceT`), парсеров и чистых интерпретаторов. Полные запускаемые проекты
  лежат в
  [`examples/mtl`](https://github.com/bondiano/flick-lang/tree/main/examples/mtl)
  и
  [`examples/monad-choice`](https://github.com/bondiano/flick-lang/tree/main/examples/monad-choice).
- **Встроенные `service`, `effect` и строки типизированных ошибок** удобны для
  архитектуры приложений, ввода-вывода, конкурентности, ресурсов и тестов: они
  не зависят от порядка слоёв, не требуют `lift` и пишутся в прямом стиле. См.
  [Проектирование программы на эффектах](../designing-with-effects/) и
  [Эффекты и ошибки](../../reference/effects/).

## Что читать дальше

- [Монадический путь](../the-monadic-way/): пошаговый путь от вычислителя в три
  строки к `StateT` и встроенным эффектам.
- [Задача о ходе коня](../the-knights-tour/): сравнение `List`, алгебраического
  эффекта `abort` и ленивого `Seq` на одной задаче поиска.
- [Классы и экземпляры](../../reference/classes/): `Functor`, `Applicative`,
  `Monad`, `Alternative`, функциональные зависимости и квантифицированные
  ограничения.
- [Доказательства](../../reference/proofs/): проверка законов классов в ядре
  доказательств Flick.
- [All About Monads](https://wiki.haskell.org/All_About_Monads): оригинальный
  учебник Джеффа Ньюберна на HaskellWiki.
