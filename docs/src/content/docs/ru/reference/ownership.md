---
title: "Владение, линейность и заимствование"
source_hash: "74ea5bcfccc709f0"
---

Слой владения Flick статически отслеживает значения, которые нельзя дублировать
или неявно отбрасывать, дополняя [регионы и захваты](../regions/) и
[ресурсы области](../resources/). Обычные типы остаются неограниченными; правила
перемещения, освобождения и кратности применяются только к типам с `affine`,
`linear`, `Owned` или `Once`.

## Владение в исходном коде и подсчёт ссылок в IR памяти

Владение на уровне языка и IR памяти фазы M (`docs/formal/memory.md`) — это
разные контракты:

- **Разрешения исходного языка (`Dup`, `Discard`)** обеспечивают статическую
  корректность протокола: можно ли дублировать значение (`Dup`) и неявно
  отбрасывать его (`Discard`). Они одинаково действуют на JS, Go и VM.
- **Инструкции подсчёта ссылок IR памяти (`Dup`, `Drop`, `Reuse`)** управляют
  физическим освобождением памяти и повторным использованием ячеек (FBIP) при
  понижении в бэкенд.

Физическое разделение памяти или сборщик мусора не разрешают дублирование,
запрещённое `Dup`, а сборщик мусора не снимает статическое обязательство
потребить `linear`-значение.

## `linear`, `affine`, `Dup` и `Discard`

Разрешения владения представлены двумя закрытыми классами из `Prelude`,
выводимыми компилятором:

- `Dup a` — значения типа `a` можно использовать более одного раза.
- `Discard a` — значения типа `a` можно игнорировать или отбрасывать без
  явного потребления.

Пользовательские экземпляры для этих классов запрещены (`FLICK-C004`). Любое
объявление типа по умолчанию не ограничено (`Dup + Discard`), пока его явно
не сузить:

- `affine type T` убирает `Dup` (использование не более одного раза; отбросить
  можно).
- `linear type T` убирает и `Dup`, и `Discard` (значение обязано быть
  потреблено на каждом продолжающемся пути).

Составные типы (кортежи, записи, ADT, `Option`, `Result`, `List`) структурно
наследуют `Dup` и `Discard` от своих полей. Неаннотированная переменная типа в
сигнатуре по умолчанию не ограничена (`Dup + Discard`). Чтобы принимать
ограниченных владельцев, укажите `forall (affine a).` или `forall (linear a).`:

```flick
linear type Ticket = Ticket Int

affine type Lease = Lease Int

close_ticket : Ticket -> Int
let close_ticket t =
  match t with
  | Ticket n -> n

swap_owners : forall (linear a) (linear b). (a, b) -> (b, a)
let swap_owners (x, y) = (y, x)

drop_affine : forall (affine a). a -> Unit
let drop_affine x = ignore x
```

Повторное использование `!Dup`-переменной после перемещения даёт `FLICK-T106`.
Непотреблённое `!Discard` (`linear`) значение при выходе из области, в шаблоне
`_`, при расхождении веток, раннем выходе (`?`) или перезаписи изменяемой
переменной даёт `FLICK-T107`.

## Протоколы с фазами типов и восстановление через `Uncertain`

Линейные типы с фантомным параметром фазы задают конечные автоматы, где каждый
переход потребляет прежний дескриптор и возвращает следующую фазу. При
восстановимых ошибках владелец возвращается через обычный `Result` или ADT, а
не через строку ошибок эффектов (сохраняя границу `NoCapture`):

```flick
type Writing = Writing

type Sealed = Sealed

type Uncertain = Uncertain

linear type Upload p = Upload Int

type PublishResult =
  | Published Int
  | Rejected (Upload Sealed)
  | Unknown (Upload Uncertain)

write_chunk : Int -> Upload Writing -> Upload Writing
let write_chunk delta u =
  match u with
  | Upload n -> Upload (n + delta)

seal_upload : Upload Writing -> Upload Sealed
let seal_upload u =
  match u with
  | Upload n -> Upload n

publish_upload : Bool -> Upload Sealed -> PublishResult
let publish_upload uncertain u =
  match u with
  | Upload n ->
    if uncertain then Unknown (Upload n) else Published n

reconcile_upload : Upload Uncertain -> Int
let reconcile_upload u =
  match u with
  | Upload n -> n
```

## Кратность функций, задач и ленивых вычислений (`Once`)

Потребление аргумента и число возможных запусков функции или отложенного
вычисления — разные свойства:

- Многоразовая функция `Ticket -> Int` может вызываться сколько угодно раз для
  разных владельцев `Ticket`.
- Замыкание, частичное применение или `task { … }`, захватившие внешнее
  `!Dup`-значение, выводятся как `Once (…)` (`linear type Once f`). Многоразовые
  функции и задачи преобразуются в `Once`, но не наоборот (`FLICK-T108`).
- `lazy { … }` с `!Dup`-результатом или `!Discard`-захватом потребляется
  однократно (`Lazy` / `Once (Lazy …)`). Перезапись `let lazy mut` с линейным
  значением допускается только после форсирования и потребления прежнего.

```flick
linear type Token = Token Int

consume_token : Token -> Int
let consume_token t =
  match t with
  | Token n -> n

run_once_task : Token ->{} Int
let run_once_task t =
  let job = task { consume_token t }
  await job
```

## Передача очистки (`defer` и `errdefer`)

Внутри `scope { … }`:

- `defer { … }` атомарно передаёт захваченных владельцев в безусловную очистку
  области; использовать их в теле после этого нельзя (`FLICK-T106`).
- `errdefer { … }` регистрирует очистку для аварийного выхода, оставляя
  владельцев живыми на нормальном пути. Конкурирующие обработчики очистки
  (`errdefer` вместе с `defer` или повторный `errdefer`), а также вызов
  рантайм- или ошибочного эффекта после перемещения защищённого `errdefer`
  владельца отклоняются (`FLICK-T106`).

```flick
linear type Handle = Handle Int

close_handle : Handle -> Int
let close_handle h =
  match h with
  | Handle n -> n

scoped_handoff : Handle ->{} Int
let scoped_handoff h =
  scope {
    errdefer {
      let _ = close_handle h
      ()
    }
    close_handle h
  }
```

## Передача исключительного хранилища (`Owned`)

Дескриптор `Owned r` создаётся только там, где установлен исключительный
доступ: литералом записи хранилища или разворотом изменяемой записи, чей
ожидаемый тип — `Owned r`, как результат `make_counter` ниже. Существующий
дескриптор `Local s r` или обычная изменяемая запись не становятся владельцем
от аннотации типа (`FLICK-T003`), а функция `foreign pure` не может создать
владельца (`FLICK-F001`).

Владелец никогда не держит разделяемое изменяемое состояние. Ни одно поле
записи `Owned` не может достигать обычной изменяемой записи, дескриптора
`Local` или `Ref` — напрямую или через список, кортеж, запись или
конструктор (`FLICK-T117`). Правило действует там, где запись создаётся, где
сигнатура или аннотация называет тип `Owned`, и там, где использование
обобщённой функции фиксирует переменную типа так, что её тип `Owned` держал
бы такое поле. Вложенные поля `Owned`, линейные значения и неизменяемые данные
допустимы, поэтому два псевдонима одной изменяемой записи нельзя упаковать в
одно исключительное значение. Непрозрачные дескрипторы стандартной
библиотеки над изменяемым состоянием, такие как `SynchronizedRef` или
`ScopedRef`, не показывают это состояние в своих типах и пока не
охвачены: этот пробел закроют контракты возможностей для непрозрачных типов.

Передача неявно потребляет прежнюю переменную. Владельца перемещают
связывание с новым именем, передача аргументом, деструктуризация
содержащего его результата, сопоставление через `let … else`, упаковка в
запись, кортеж или конструктор, захват замыканием и частичное применение
функции к нему. Замыкание или частичное применение, держащее владельца, —
одноразовая функция `Once` (`FLICK-T108` там, где ожидается многоразовая), а
запись с владельцем сама становится `affine`. Последующее использование
прежней переменной даёт `FLICK-T106`; диагностика отмечает место
использования и подписывает место передачи как «value moved here».

Поток управления отслеживается по каждому пути:

- Ветвь, перемещающая владельца, делает недопустимым любое последующее
  безусловное использование, и ошибка указывает на перемещение внутри ветви.
- Слияние ветвей остаётся пригодным, если каждая продолжающаяся ветвь
  возвращает владельца своим значением. Путь с ранним выходом — запасная
  ветвь `let … else`, `break` или `continue` — до слияния не доходит.
- Тело цикла не может перемещать владельца, объявленного вне цикла, если это
  не переменная `let mut`, которой тело присваивает нового владельца перед
  каждым переходом на следующую итерацию.

При восстановимой ошибке владелец возвращается вместе со значением ошибки и
никогда не проходит через строку ошибок эффекта. Операция, которая может
отказаться от передачи, возвращает владельца в своём результате:
`Queue.offer_owned : forall (e : ErrorRow) (linear a). a -> Queue e a ->{Async} Result a Unit`
даёт `Ok ()`, если очередь приняла владельца, и `Err returned` с тем же
владельцем, если не приняла. Исходная переменная вызывающего остаётся
перемещённой на обоих путях; владелец продолжает путь только через
`returned`. Выброшенная ошибка или `abort` владельца не возвращают: для
`affine`-владельца это отбрасывание, а для `linear` — ошибка (`FLICK-T107`,
`FLICK-T110`).

```flick
type alias Counter = { id : Int; mut count : Int }

make_counter : Int ->{} Owned Counter
let make_counter id = { id = id; count = 0 }

bump : Owned Counter ->{} Owned Counter
let bump c =
  c.count = c.count + 1
  c

try_bump : Bool -> Owned Counter ->{} Result (Owned Counter) (Owned Counter)
let try_bump ok c = if ok then Ok (bump c) else Err c

handoff : Bool ->{} Int
let handoff ok =
  let first = make_counter 1
  let moved = first
  let back =
    match try_bump ok moved with
    | Ok c -> c
    | Err c -> c
  back.count
```

Использование `first` после передачи в `moved` или после ветви, потребившей
его, отклоняется:

```flick fail T106
# type alias Counter = { id : Int; mut count : Int }
# make_counter : Int ->{} Owned Counter
# let make_counter id = { id = id; count = 0 }
# take : Owned Counter ->{} Int
# let take c = c.count
consumed_on_a_branch : Bool ->{} Int
let consumed_on_a_branch flag =
  let first = make_counter 1
  let n = if flag then take first else 0
  n + take first
```

Упаковка существующей изменяемой записи во владельца отклоняется:

```flick fail T117
# type alias Cell = { mut x : Int }
pack : Cell ->{} Owned { mut inner : Cell }
let pack c = { inner = c }
```

## Ограниченные синхронные заимствования (`borrow_owned`, `borrow_read`)

Дескриптор `Owned r` (`affine type Owned a`) даёт исключительное владение
изменяемым хранилищем вне блока `mut`. Для временного доступа без передачи
владения используйте ограниченные синхронные заимствования из `Prelude`:

- `borrow_owned : forall (linear r) (linear a). Owned r -> Once (forall (s : Region). Local s r ->{mut s} a) ->{} a`
  предоставляет исключительный изменяемый доступ (`Local s r` с `{mut s}`) на
  время выполнения колбэка.
- `borrow_read : forall (linear r) (linear a). Owned r -> Once (forall (s : Region). Local s r -> a) -> a`
  предоставляет чистый разделяемый доступ (`Local s r`) к неизменяемым полям;
  вложенные вызовы `borrow_read` для одного владельца допускаются.

Регион ранга 2 `s` не позволяет заимствованному дескриптору `Local s r`
покинуть колбэк (`FLICK-T007`), `{mut s}` запрещает приостановку внутри
заимствования (`FLICK-E001`), а перемещение или конфликтующее заимствование
внешней переменной `Owned` во время активного заимствования запрещено
(`FLICK-T106`). Общее нелексическое заимствование и заимствование через
приостановку выходят за рамки этого подмножества.

```flick
type alias Counter = { id : Int; mut count : Int }

make_counter : Int ->{} Owned Counter
let make_counter id = { id = id; count = 0 }

bump_local : forall (s : Region). Local s Counter ->{mut s} Int
let bump_local loc =
  loc.count = loc.count + 1
  loc.count

borrow_example : Unit ->{} Int
let borrow_example () =
  let c = make_counter 10
  let n = borrow_owned c bump_local
  let id = borrow_read c .id
  ignore c
  n + id
```

## Каналы, волокна и стандартная библиотека

- **`Queue`:** `Queue.offer_owned : forall (e : ErrorRow) (linear a). a -> Queue e a ->{Async} Result a Unit`
  атомарно передаёт владельца в очередь (`Ok ()`) либо возвращает того же
  владельца при отказе (`Err returned`). `Queue.take` и `Queue.close_drain`
  детерминированно передают владение обратно. `Queue.peek` требует `Dup`, а
  `Queue.shutdown` требует `Discard`.
- **`Fiber`:** `Fiber.spawn_once` запускает одноразовую дочернюю задачу
  `Once (Eff …)`, а `Fiber.join` однократно передаёт линейный результат
  (`Fiber.interrupt` требует `Discard`).
- **`Option`, `Result` и `List`:** сохраняющие владение комбинаторы
  `Option.map`, `Option.bind`, `Option.to_result`, `Option.to_list`,
  `Option.flatten`, `Option.match_`, `Result.map`, `Result.map_err`,
  `Result.bind`, `Result.flip`, `Result.merge`, `Result.transpose_option`,
  `List.singleton`, `List.initialize`, `List.map_effect`, `List.each_effect` и
  `List.fold_effect` принимают `linear`-значения; отбрасывающие проверки вроде
  `Option.is_some`, `Result.is_ok` и `List.length` принимают `affine`; операции
  с общим доступом (`Ref.get`, `Queue.peek`) требуют `Dup`.

## Контракты владения для FFI

Каждое объявление `foreign`, затрагивающее недублируемый тип (`linear`,
`affine`, `Owned` или `Once`), обязано явно описать владение:

- Каждый недублируемый параметр должен иметь `owned <index>` (вызываемый код
  потребляет его) либо `retention call` (временное заимствование на время
  вызова) (`FLICK-F002`).
- `retention owner` для недублируемого параметра требует `owned <index>`
  (`FLICK-F002`).
- Константа `foreign pure` не может иметь недублируемый тип, а `foreign pure`-функция
  не может создавать изменяемое хранилище `Owned` (`FLICK-F001`); используйте
  `foreign effect` (`->{}`).
- Внешние (не `"flick:*"`) объявления с недублируемыми типами требуют аннотацию
  аудита `reviewed "<fingerprint>"` (`FLICK-F002`).

## Руководство по миграции обобщённого кода

Неограниченный код не требует правок: неаннотированные переменные типа по-прежнему
имеют `Dup + Discard`. Чтобы перенести обобщённые библиотечные функции на
поддержку `affine` и `linear`:

1. Добавьте `forall (linear a).` к функциям, которые однократно перемещают `a`
   без дублирования и отбрасывания.
2. Добавьте `forall (affine a).` к функциям, которые могут отбросить `a`
   (например, `with_default`, `is_some`, `length`), но не дублируют его.
3. Оставьте неограниченное `a` (требующее `Dup a`) там, где возвращаются
   разделяемые псевдонимы или значение читается повторно (`Ref.get`,
   `Queue.peek`, `List.repeat`).
4. Замените параметры-колбэки, вызываемые не более одного раза, на `Once (...)`,
   чтобы вызывающий код мог передавать замыкания с захватом `affine` или
   `linear`.
