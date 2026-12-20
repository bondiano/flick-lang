---
title: "Монадический путь, часть I: строим монадический вычислитель"
description: "Шаг за шагом превращаем арифметический вычислитель из трёх строк в монадический — с выводом, исключениями и счётчиком состояния."
source_hash: "09b14b1f0b0e86ba"
---

В части I серии [Монадический путь](../) мы переносим во Flick
[The Monadic Way/Part I](https://wiki.haskell.org/The_Monadic_Way/Part_I) и
статью Филипа Вадлера *Monads for functional programming*. Мы начнём с
крошечного чистого вычислителя и по очереди добавим вывод, исключения и счётчик
шагов: так станет видно, как монады появляются, когда мы выносим повторяющуюся
обвязку.

## Простой вычислитель

В нашем миниатюрном языке всего две формы: целочисленные константы (`Con Int`)
и сложение (`Add Term Term`):

```flick
type Term =
  | Con Int
  | Add Term Term
  deriving Show

eval : Term -> Int
let rec eval = fun
  | Con a -> a
  | Add t u -> eval t + eval u

eleven : Int
let eleven = eval (Add (Con 5) (Con 6))
```

Когда `eval` встречает `Con a`, он возвращает `a`. Когда встречает `Add t u`,
вычисляет `t`, вычисляет `u` и возвращает их сумму.

## Добавляем вывод без монад

Предположим, теперь нам нужна трасса каждого вычисленного подвыражения. Без
глобального изменяемого состояния чистая функция может возвращать **пару** из
результата и накопленного текста трассы:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
type alias Output = String
type alias MOut a = (a, Output)

format_line : Term -> Int -> Output
let format_line term value = "eval (\{show term}) <= \{value} - "

eval_out_plain : Term -> MOut Int
let rec eval_out_plain = fun
  | Con a -> (a, format_line (Con a) a)
  | Add t u ->
    let (a, x) = eval_out_plain t
    let (b, y) = eval_out_plain u
    (a + b, x ++ y ++ format_line (Add t u) (a + b))
```

Вызов `eval_out_plain (Add (Con 5) (Con 6))` вернёт:

```text
(11, "eval (Con 5) <= 5 - eval (Con 6) <= 6 - eval (Add (Con 5) (Con 6)) <= 11 - ")
```

Это работает, но `eval_out_plain` теперь смешивает две разные задачи: складывает
числа и распаковывает пары `(a, x)` и `(b, y)`, чтобы по порядку склеить строки
вывода.

## Переходим к монаде вручную

Посмотрите внимательнее на ветвь `Add`:

1. Запустить вычисление `m : MOut a` и получить `(a, x)`.
2. Передать значение `a` в следующее вычисление `f : a -> MOut b` и получить
   `(b, y)`.
3. Вернуть `(b, x ++ y)`.

Вынесем эту схему в функцию `bind_out` и добавим два простых примитива:
`mk_out` (упаковать значение с пустой строкой `""`) и `emit_out` (дописать
строку вывода и вернуть `()`):

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
# type alias Output = String
# type alias MOut a = (a, Output)
# format_line : Term -> Int -> Output
# let format_line term value = "eval (\{show term}) <= \{value} - "
mk_out : a -> MOut a
let mk_out = (_, "")

bind_out : MOut a -> (a -> MOut b) -> MOut b
let bind_out (a, x) f =
  let (b, y) = f a
  (b, x ++ y)

combine_out : MOut a -> MOut b -> MOut b
let combine_out first second = bind_out first (fun _ -> second)

emit_out : Output -> MOut Unit
let emit_out = ((), _)

eval_out_manual : Term -> MOut Int
let rec eval_out_manual = fun
  | Con a -> combine_out (emit_out (format_line (Con a) a)) (mk_out a)
  | Add t u ->
    bind_out (eval_out_manual t) (fun a ->
      bind_out (eval_out_manual u) (fun b ->
        combine_out (emit_out (format_line (Add t u) (a + b))) (mk_out (a + b))
      )
    )
```

### Что именно протягивает `bind`?

Проследите, как данные идут через вложенные функции `eval_out_manual`:

```text
eval_out_manual t  ==>  (a, out1)
                            |     \___ склейка через ++
            передано в `a` -+             |
                                          v
eval_out_manual u  ==>  (b, out2)   out1 ++ out2
                            |             |
            передано в `b` -+             v
                                     склейка через ++
emit_out (...)     ==>  ((), out3)        |
                                          v
mk_out (a + b)     ==>  (a + b, "")  out1 ++ out2 ++ out3 ++ ""
```

Каждый вызов `bind_out` распаковывает левую пару, передаёт **значение** в
следующую анонимную функцию и незаметно склеивает **вывод** на обратном пути.
Эта тройка (параметризованный тип `MOut a`, упаковка `mk_out` и комбинатор
связывания `bind_out`) и образует монаду.

## Включаем нотацию `do`: `type` против `type alias`

Почему нельзя сразу написать `instance Monad MOut`? Потому что `MOut` объявлен
через `type alias`: это прозрачное сокращение для `(a, String)`, а не новый
номинальный конструктор типа. Во Flick экземпляры классов разрешены только для
номинальных типов (`FLICK-C006` / `FLICK-C012`).

Если обернуть `(a, Output)` в номинальный тип `EvalOut a`, для него можно
реализовать классы `Functor`, `Applicative` и `Monad` из Прелюдии и сразу
пользоваться нотацией `do`:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
# type alias Output = String
# format_line : Term -> Int -> Output
# let format_line term value = "eval (\{show term}) <= \{value} - "
type EvalOut a = EvalOut (a, Output)
  deriving Show

run_eval_out : EvalOut a -> (a, Output)
let run_eval_out (EvalOut pair) = pair

instance Functor EvalOut =
  let map f (EvalOut (a, out)) = EvalOut (f a, out)

instance Applicative EvalOut =
  let pure a = EvalOut (a, "")
  let map2 f (EvalOut (a, o1)) (EvalOut (b, o2)) = EvalOut (f a b, o1 ++ o2)

instance Monad EvalOut =
  let flat_map f (EvalOut (a, o1)) =
    let (b, o2) = run_eval_out (f a)
    EvalOut (b, o1 ++ o2)

print_out : Output -> EvalOut Unit
let print_out text = EvalOut ((), text)

eval_io : Term -> EvalOut Int
let rec eval_io = fun
  | Con a -> do {
    print_out (format_line (Con a) a)
    pure a
  }
  | Add t u -> do {
    a <- eval_io t
    b <- eval_io u
    print_out (format_line (Add t u) (a + b))
    pure (a + b)
  }
```

Сравните `eval_io` с `eval_out_manual`:

- `a <- eval_io t` раскрывается в `flat_map (fun a -> ...) (eval_io t)`;
- `print_out ...` (без `<-`) раскрывается в `flat_map (fun _ -> ...) (print_out ...)`;
- `pure (a + b)` помещает итоговое `Int` в монаду с пустой строкой `""`.

Значение `EvalOut (54, "eval (Con 6) <= 6 - ...")` обёрнуто в номинальный
конструктор; когда нужна обычная пара `(Int, Output)`, её извлекает
`run_eval_out`.

## Добавляем исключения («Errare monadicum est»)

Теперь научим вычислитель прерываться с сообщением об ошибке, если какая-нибудь
сумма равна `42` («Главный ответ уже вычислен!»).

### Вычислитель с исключениями без монад

Без монады каждый рекурсивный вызов приходится вручную разбирать на `Raise` и
`Return`:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
type alias Exception = String

type MaybeFail a =
  | Raise Exception
  | Return a
  deriving Show

eval_err_plain : Term -> MaybeFail Int
let rec eval_err_plain = fun
  | Con a -> Return a
  | Add t u ->
    match eval_err_plain t with
    | Raise e -> Raise e
    | Return a ->
      match eval_err_plain u with
      | Raise e -> Raise e
      | Return b ->
        if a + b == 42 then
          Raise "The Ultimate Answer has been computed! Now I'm tired."
        else
          Return (a + b)
```

### Монадический вычислитель с исключениями

Если перенести вложенные `match` в `Monad`, сам вычислитель снова умещается в
пять понятных строк:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
# type alias Exception = String
type EvalErr a =
  | Except Exception
  | Done a
  deriving Show

instance Functor EvalErr =
  let map f = fun
    | Except e -> Except e
    | Done a -> Done (f a)

instance Applicative EvalErr =
  let pure a = Done a
  let map2 f left right =
    match (left, right) with
    | (Except e, _) -> Except e
    | (_, Except e) -> Except e
    | (Done a, Done b) -> Done (f a b)

instance Monad EvalErr =
  let flat_map f = fun
    | Except e -> Except e
    | Done a -> f a

raise_err : Exception -> EvalErr a
let raise_err = Except

eval_err : Term -> EvalErr Int
let rec eval_err = fun
  | Con a -> pure a
  | Add t u -> do {
    a <- eval_err t
    b <- eval_err u
    if a + b == 42 then
      raise_err "The Ultimate Answer has been computed! Now I'm tired."
    else
      pure (a + b)
  }
```

### Совмещаем вывод и исключения

Что произойдёт, если в одной монаде понадобятся **одновременно** вывод и
исключения? Тип хранит либо `Ex Exception`, либо `DoneOut (a, Output)`, а в
`flat_map` появляются два вложенных `match`:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
# type alias Output = String
# type alias Exception = String
# format_line : Term -> Int -> Output
# let format_line term value = "eval (\{show term}) <= \{value} - "
type EvalOutErr a =
  | Ex Exception
  | DoneOut (a, Output)
  deriving Show

instance Functor EvalOutErr =
  let map f = fun
    | Ex e -> Ex e
    | DoneOut (a, out) -> DoneOut (f a, out)

instance Applicative EvalOutErr =
  let pure a = DoneOut (a, "")
  let map2 f left right =
    match (left, right) with
    | (Ex e, _) -> Ex e
    | (_, Ex e) -> Ex e
    | (DoneOut (a, o1), DoneOut (b, o2)) -> DoneOut (f a b, o1 ++ o2)

instance Monad EvalOutErr =
  let flat_map f = fun
    | Ex e -> Ex e
    | DoneOut (a, o1) ->
      match f a with
      | Ex e -> Ex e
      | DoneOut (b, o2) -> DoneOut (b, o1 ++ o2)

raise_oe : Exception -> EvalOutErr a
let raise_oe = Ex

print_oe : Output -> EvalOutErr Unit
let print_oe text = DoneOut ((), text)

eval_oe : Term -> EvalOutErr Int
let rec eval_oe = fun
  | Con a -> do {
    print_oe (format_line (Con a) a)
    pure a
  }
  | Add t u -> do {
    a <- eval_oe t
    b <- eval_oe u
    let out = format_line (Add t u) (a + b)
    print_oe out
    if a + b == 42 then
      raise_oe (out ++ "The Ultimate Answer has been computed! Now I'm tired.")
    else
      pure (a + b)
  }
```

Тело вычислителя почти не изменилось, зато в `flat_map` добавился второй
`match`, проверяющий результат `f a` перед склейкой `o1 ++ o2`.

## Добавляем счётчик состояния

Теперь посчитаем, сколько раз вызывается `eval` при вычислении выражения.

### Немонадический счётчик и функции внутри номинальных типов

Без монады мы передаём текущее значение счётчика на вход и возвращаем
обновлённый счётчик на выходе:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
type alias Count = Int
type alias St a = Count -> (a, Count)

eval_state_plain : Term -> St Int
let rec eval_state_plain term count =
  match term with
  | Con a -> (a, count + 1)
  | Add t u ->
    let (a, c1) = eval_state_plain t count
    let (b, c2) = eval_state_plain u c1
    (a + b, c2 + 1)
```

Здесь есть тонкое различие, которое часто сбивает новичков:

- `St Int` объявлен через `type alias` как `Count -> (Int, Count)`, поэтому
  `eval_state_plain t 0` вызывается напрямую как функция двух аргументов;
- если обернуть функцию в номинальный тип (`type BoxFn a = BoxFn (a -> a)`),
  получится **значение, содержащее функцию**, а не сама функция: перед вызовом
  его нужно распаковать, например с помощью `run_box_fn (BoxFn f) x = f x`.

```flick
type alias PlainFn a = a -> a
type BoxFn a = BoxFn (a -> a)

run_box_fn : BoxFn a -> a -> a
let run_box_fn (BoxFn f) x = f x

square : Int -> Int
let square x = x * x

plain_call : Int
let plain_call =
  f : PlainFn Int
  let f = square
  f 4

boxed_call : Int
let boxed_call =
  let f : BoxFn Int = BoxFn square
  run_box_fn f 4
```

### Монадический вычислитель со счётчиком

Обернём `Count -> (a, Count)` в `EvalState a` и спрячем проброс счётчика внутрь
`flat_map`:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
type alias Count = Int
type EvalState a = EvalState (Count -> (a, Count))

run_eval_state : EvalState a -> Count -> (a, Count)
let run_eval_state (EvalState step) s = step s

instance Functor EvalState =
  let map f (EvalState step) =
    EvalState (fun s ->
      let (a, s1) = step s
      (f a, s1)
    )

instance Applicative EvalState =
  let pure a = EvalState (a, _)
  let map2 f left right =
    EvalState (fun s ->
      let (a, s1) = run_eval_state left s
      let (b, s2) = run_eval_state right s1
      (f a b, s2)
    )

instance Monad EvalState =
  let flat_map f action =
    EvalState (fun s ->
      let (a, s1) = run_eval_state action s
      run_eval_state (f a) s1
    )

inc_count : EvalState Unit
let inc_count = EvalState ((), _ + 1)

eval_counter : Term -> EvalState Int
let rec eval_counter = fun
  | Con a -> do {
    inc_count
    pure a
  }
  | Add t u -> do {
    a <- eval_counter t
    b <- eval_counter u
    inc_count
    pure (a + b)
  }

// run_eval_state (eval_counter (Add (Con 6) (Add (Con 16) (Add (Con 20) (Con 12))))) 0
// => (54, 7)
```

### Вывод и счётчик вместе

Чтобы вернуть вывод в `EvalState`, расширим возвращаемый кортеж до
`(a, Count, Output)`:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
# type alias Output = String
# type alias Count = Int
# format_line : Term -> Int -> Output
# let format_line term value = "eval (\{show term}) <= \{value} - "
type EvalStateOut a = EvalStateOut (Count -> (a, Count, Output))

run_sio : EvalStateOut a -> Count -> (a, Count, Output)
let run_sio (EvalStateOut step) s = step s

instance Functor EvalStateOut =
  let map f (EvalStateOut step) =
    EvalStateOut (fun s ->
      let (a, s1, out) = step s
      (f a, s1, out)
    )

instance Applicative EvalStateOut =
  let pure a = EvalStateOut (a, _, "")
  let map2 f left right =
    EvalStateOut (fun s ->
      let (a, s1, o1) = run_sio left s
      let (b, s2, o2) = run_sio right s1
      (f a b, s2, o1 ++ o2)
    )

instance Monad EvalStateOut =
  let flat_map f action =
    EvalStateOut (fun s ->
      let (a, s1, o1) = run_sio action s
      let (b, s2, o2) = run_sio (f a) s1
      (b, s2, o1 ++ o2)
    )

inc_sio : EvalStateOut Unit
let inc_sio = EvalStateOut ((), _ + 1, "")

print_sio : Output -> EvalStateOut Unit
let print_sio text = EvalStateOut ((), _, text)

eval_sio : Term -> EvalStateOut Int
let rec eval_sio = fun
  | Con a -> do {
    inc_sio
    print_sio (format_line (Con a) a)
    pure a
  }
  | Add t u -> do {
    a <- eval_sio t
    b <- eval_sio u
    inc_sio
    print_sio (format_line (Add t u) (a + b))
    pure (a + b)
  }
```

## Укрощаем сложность: вывод, счётчик и исключения одновременно

Теперь соединим все три возможности: счётчик, накопление вывода и прерывающие
выполнение исключения.

Частая ошибка, известная по письму Андреа Россато в рассылку `haskell-cafe`, —
поместить конструктор `Raise` **снаружи** функции состояния:
`type Broken a = Raise (Count -> ...) | Ok (Count -> ...)`. Такой вариант не
работает, потому что исключение зависит от значений, которые вычисляются
*внутри* этой функции: к моменту, когда `flat_map` видит внешний конструктор,
вычисление уже выбрало `Ok (fun s -> ...)`, и исключение не останавливает
оставшиеся шаги.

Правильное решение (его предложил Брайан Халли в оригинальном учебнике)
переносит выбор между `Good` и `Bad` **внутрь** результата функции состояния:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
# type alias Output = String
# type alias Exception = String
# type alias Count = Int
# format_line : Term -> Int -> Output
# let format_line term value = "eval (\{show term}) <= \{value} - "
type Outcome a =
  | Good a Count Output
  | Bad Count Output Exception
  deriving Show

type EvalAll a = EvalAll (Count -> Outcome a)

run_eval_all : EvalAll a -> Count -> Outcome a
let run_eval_all (EvalAll step) s = step s

instance Functor EvalAll =
  let map f (EvalAll step) =
    EvalAll (fun s ->
      match step s with
      | Bad count out err -> Bad count out err
      | Good a count out -> Good (f a) count out
    )

instance Applicative EvalAll =
  let pure a = EvalAll (Good a _ "")
  let map2 f left right =
    EvalAll (fun s ->
      match run_eval_all left s with
      | Bad c1 o1 err -> Bad c1 o1 err
      | Good a c1 o1 ->
        match run_eval_all right c1 with
        | Bad c2 o2 err -> Bad c2 (o1 ++ o2) err
        | Good b c2 o2 -> Good (f a b) c2 (o1 ++ o2)
    )

instance Monad EvalAll =
  let flat_map f action =
    EvalAll (fun s ->
      match run_eval_all action s with
      | Bad c1 o1 err -> Bad c1 o1 err
      | Good a c1 o1 ->
        match run_eval_all (f a) c1 with
        | Bad c2 o2 err -> Bad c2 (o1 ++ o2) err
        | Good b c2 o2 -> Good b c2 (o1 ++ o2)
    )

raise_all : Exception -> EvalAll a
let raise_all err = EvalAll (Bad _ "" err)

inc_all : EvalAll Unit
let inc_all = EvalAll (fun s -> Good () (s + 1) "")

print_all : Output -> EvalAll Unit
let print_all text = EvalAll (Good () _ text)

eval_all : Term -> EvalAll Int
let rec eval_all = fun
  | Con a -> do {
    inc_all
    print_all (format_line (Con a) a)
    pure a
  }
  | Add t u -> do {
    a <- eval_all t
    b <- eval_all u
    inc_all
    let out = format_line (Add t u) (a + b)
    print_all out
    if a + b == 42 then
      raise_all (out ++ "The Ultimate Answer has been computed! Now I'm tired.")
    else
      pure (a + b)
  }

summarize : Term -> String
let summarize expr =
  match run_eval_all (eval_all expr) 0 with
  | Bad count out err ->
    "Error at iteration \{count} - Output = \{out} - Exception = \{err}"
  | Good value count out ->
    "Result = \{value} - Iterations = \{count} - Output = \{out}"
```

`EvalAll` работает и сохраняет все строки вывода, записанные *до* исключения.
Но посмотрите на `flat_map`: каждая новая возможность умножает число веток,
которые приходится писать вручную.

В [части II: трансформеры монад](../part-2/) мы пойдём в обратную сторону:
вынесем состояние и вывод из `EvalAll` в `StateT`, а затем сравним итоговый
стек трансформеров со встроенными алгебраическими эффектами Flick.

## Что читать дальше

- [Монадический путь (обзор)](../)
- [Часть II: трансформеры монад](../part-2/)
- [Всё о монадах](../../all-about-monads/)
- [The Monadic Way/Part I](https://wiki.haskell.org/The_Monadic_Way/Part_I):
  оригинал на HaskellWiki.
