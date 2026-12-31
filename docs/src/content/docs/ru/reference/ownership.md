---
title: "Владение, линейность и заимствование"
source_hash: "3cb5fc332ff5ca4a"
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

Повторное использование `!Dup`-переменной после перемещения (или чтение
`!Dup`-элемента из изменяемой ячейки либо по индексу при составном присваивании)
даёт `FLICK-T106`. Непотреблённое `!Discard` (`linear`) значение при выходе из
области, в шаблоне `_`, при расхождении веток, раннем выходе (`?`), перезаписи
изменяемой переменной или поля, либо перезаписи по индексу (`arr[i] = v`) даёт
`FLICK-T107`. Запись дескриптора из внутренней области `mut` во внешний
`Local.Array` через `arr[i] = v` отклоняется проверкой утечки областей.
В as-образце `p as whole` переменная `whole` получает полное владение совпавшим
значением: подстановочные `_` и опущенные поля записи внутри `p` не считаются
отбрасыванием линейных частей (поскольку ими владеет `whole`, которую нужно
потребить), а любая внутренняя переменная, извлекаемая одновременно с `whole`,
требует `Dup` (`FLICK-T106`).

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
одно исключительное значение.

Каждое поле также должно обладать
[`Send`](#возможности-хранилища-send-share-deepimmutable), потому что тип
может достигать разделяемого состояния, не показывая этого. Полю-функции или
полю-`task` нужен квалификатор `^{}`: при любом другом типе код может
захватить ячейку, в которую всё ещё пишет его создатель. Непрозрачному типу
нужен контракт `Send` от его модуля. У `SynchronizedRef` он есть: этот тип
упорядочивает записи всех переменных, которые его разделяют. У `ScopedRef`
контракта нет, и он отклоняется.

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
`Queue.offer_owned : forall (e : ErrorRow) (linear a). Send a => a -> Queue e a ->{Async} Result a Unit`
даёт `Ok ()`, если очередь приняла владельца, и `Err returned` с тем же
владельцем, если не приняла. Исходная переменная вызывающего остаётся
перемещённой на обоих путях; владелец продолжает путь только через
`returned`. Выброшенная ошибка или `abort` владельца не возвращают: для
`affine`-владельца это отбрасывание, а для `linear` — ошибка (`FLICK-T107`,
`FLICK-T110`).

```flick
type alias Counter = { id : Int; mut count : Int }

make_counter : Int ->{Alloc} Owned Counter
let make_counter id = { id = id; count = 0 }

bump : Owned Counter ->{State} Owned Counter
let bump c =
  c.count = c.count + 1
  c

try_bump : Bool -> Owned Counter ->{State} Result (Owned Counter) (Owned Counter)
let try_bump ok c = if ok then Ok (bump c) else Err c

handoff : Bool ->{State} Int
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
# make_counter : Int ->{Alloc} Owned Counter
# let make_counter id = { id = id; count = 0 }
# take : Owned Counter ->{State} Int
# let take c = c.count
consumed_on_a_branch : Bool ->{State} Int
let consumed_on_a_branch flag =
  let first = make_counter 1
  let n = if flag then take first else 0
  n + take first
```

Упаковка существующей изменяемой записи во владельца отклоняется:

```flick fail T117
# type alias Cell = { mut x : Int }
pack : Cell ->{Alloc} Owned { mut inner : Cell }
let pack c = { inner = c }
```

## Ограниченные синхронные заимствования (`borrow_owned`, `borrow_read`)

Дескриптор `Owned r` (`affine type Owned a`) даёт исключительное владение
изменяемым хранилищем вне блока `mut`. Чтобы на время воспользоваться им, не
отдавая его, одолжите его синхронному колбэку через заём из `Prelude`:

- `borrow_owned : forall (linear r) (linear a). Owned r -> Once (forall (s : Region). Local s r ->{mut s} a) ->{} a`
  одалживает его исключительно: колбэк получает представление `Local s r` и
  может читать и писать его поля под `{mut s}`.
- `borrow_read : forall (linear r) (linear a). Owned r -> Once (forall (s : Region). Local s r -> a) -> a`
  одалживает его для чтения: колбэк чистый и читает только обычные поля.

У каждого займа свой свежий регион `s`, который существует, только пока
выполняется колбэк. Когда колбэк возвращается, владелец снова доступен и
видит всё, что колбэк записал. Многострочные и вложенные займы можно также
записывать плоско с помощью существующего синтаксиса продолжений `use p <- e`,
который раскрывается напрямую в тот же вызов с колбэком с идентичным
однократным вычислением получателя, временем жизни займа и диагностиками
(отдельный блочный синтаксис заимствования оценён и отложен после заморозки
грамматики в `docs/architecture/borrow-syntax.md`, чтобы не расширять ядро
грамматики, а базовый API с колбэками остаётся самостоятельным):

```flick
# type alias Counter = { id : Int; mut count : Int }
# make_counter : Int ->{Alloc} Owned Counter
# let make_counter id = { id = id; count = 0 }
borrow_with_use : Unit ->{State} Int
let borrow_with_use () =
  let c = make_counter 10
  let n =
    use loc <- borrow_owned c
    loc.count = loc.count + 1
    loc.count
  let id =
    use view <- borrow_read c
    view.id
  ignore c
  n + id
```

Проверка типов разделяет владельца и представление:

- Ничто, что достигает представления, не может пережить колбэк
  (`FLICK-T118`): ни само представление, ни запись, кортеж или конструктор с
  ним, ни значение, которое прячет его за экзистенциальным типом, ни
  замыкание или задача над ним.
- Пока заём активен, владелец заморожен: использовать его, перемещать или
  снова одалживать внутри колбэка нельзя (`FLICK-T119`).
- Обе диагностики указывают на место нарушения и на вызов, где начинается
  заём.
- Строка эффектов колбэка допускает только его собственный регион. Он не
  может приостанавливаться или использовать сервис (`FLICK-E001`), и ошибка
  не может покинуть его (`FLICK-E002`). `try`, цикл или блок `mut` внутри
  колбэка допустимы.

Внутри колбэка представление можно переименовывать и передавать
вспомогательным функциям `->{mut s}`; каждый псевдоним заканчивается вместе
с займом. Займы вкладываются друг в друга, [как описано ниже](#вложенные-займы).
Общее нелексическое заимствование и заимствование через приостановку выходят
за рамки этого подмножества.

```flick
type alias Counter = { id : Int; mut count : Int }

make_counter : Int ->{Alloc} Owned Counter
let make_counter id = { id = id; count = 0 }

bump_local : forall (s : Region). Local s Counter ->{mut s} Int
let bump_local loc =
  loc.count = loc.count + 1
  loc.count

borrow_example : Unit ->{State} Int
let borrow_example () =
  let c = make_counter 10
  let n = borrow_owned c bump_local
  let id = borrow_read c .id
  ignore c
  n + id
```

Замыкание, которое прочитало бы представление после закрытия займа,
отклоняется:

```flick fail T118
# type alias Counter = { id : Int; mut count : Int }
peek_later : Owned Counter ->{State} Int
let peek_later c =
  let read = borrow_owned c (fun loc -> fun () -> loc.count)
  ignore c
  read ()
```

### Вложенные займы

Займы разных владельцев вкладываются в колбэки друг друга:

- Исключительный заём может начаться прямо внутри колбэка исключительного
  займа. Его колбэк пишет своё представление и каждое представление вокруг
  него на любой глубине. Каждое представление по-прежнему остаётся внутри
  своего займа (`FLICK-T118`).
- Разделяемый заём может начаться в любом колбэке. Внутри исключительных
  займов его колбэк читает изменяемые поля их представлений, но ничего не
  меняет: присваивание такому представлению или вызов вспомогательной
  функции `->{mut s}` над ним отклоняется (`FLICK-T119`). Собственное
  представление по-прежнему даёт только обычные поля.
- Разделяемые займы одного владельца вкладываются друг в друга.
- Одолжить владельца, который уже одолжен, нельзя на любой глубине
  (`FLICK-T119`), как и начать исключительный заём внутри колбэка
  разделяемого займа: этот колбэк чистый.
- Эти правила действуют прямо внутри колбэка. Заём внутри блока `mut` или
  функции `->{mut s}` — обычный вызов среды выполнения (`FLICK-E001`), даже
  если этот блок находится внутри колбэка.

```flick
# type alias Counter = { id : Int; mut count : Int }
# make_counter : Int ->{Alloc} Owned Counter
# let make_counter id = { id = id; count = 0 }
nested_example : Unit ->{State} Int
let nested_example () =
  let c = make_counter 1
  let d = make_counter 2
  let n =
    borrow_owned c (fun outer ->
      let written =
        borrow_owned d (fun inner ->
          inner.count = outer.count + 1
          outer.count = inner.count
          inner.count
        )
      written + borrow_read d (outer.count + _.id)
    )
  ignore c
  ignore d
  n
```

Колбэк разделяемого займа, который пишет представление вокруг себя,
отклоняется:

```flick fail T119
# type alias Counter = { id : Int; mut count : Int }
copy_id : Owned Counter -> Owned Counter ->{State} Int
let copy_id c d =
  let n =
    borrow_owned c (fun outer ->
      borrow_read d (fun view ->
        outer.count = view.id
        view.id
      )
    )
  ignore c
  ignore d
  n
```

### Заём поля

Обычное поле представления, которое хранит запись `Owned`, можно одолжить на
месте: `borrow_owned lo.inner (fun li -> ...)` одалживает запись, которой
владеет `lo.inner`, и ничего не забирает из `lo`. Заём поля получает свежий
регион, поэтому `li`, как любое представление, остаётся внутри своего
колбэка (`FLICK-T118`).

- Исключительный заём поля замораживает его представление, пока колбэк не
  вернётся. Назвать там `lo`, в том числе в вызове вспомогательной функции
  или в другом займе его полей, нельзя (`FLICK-T119`), как и сделать любой
  шаг в регионе `lo`, например вызвать замыкание, которое пишет в него.
  Представления других владельцев вокруг займа остаются доступными для
  записи, как во вложенных займах.
- Разделяемый заём поля оставляет его представление доступным для чтения:
  его колбэк читает изменяемые поля исключительных представлений вокруг,
  включая `lo`, и ничего не меняет.
- Поля вкладываются: `borrow_owned li.deeper (...)` внутри колбэка поля
  одалживает следующее и, в свою очередь, замораживает `li`.
- Внутри колбэка разделяемого займа поле одалживается только разделяемо;
  исключительный заём там отклоняется (`FLICK-T119`). Внутри блока `mut` заём
  поля — вызов среды выполнения (`FLICK-E001`), как и другие займы.

```flick
# type alias Counter = { id : Int; mut count : Int }
# type alias Holder = { tag : Int; mut seen : Int; inner : Owned Counter }
field_example : Owned Holder ->{State} Int
let field_example h =
  let n =
    borrow_owned h (fun lo ->
      let counted =
        borrow_owned lo.inner (fun li ->
          li.count = li.count + 1
          li.count
        )
      lo.seen = counted
      lo.seen + borrow_read lo.inner .id
    )
  ignore h
  n
```

Использовать представление, пока его поле одолжено, нельзя:

```flick fail T119
# type alias Counter = { id : Int; mut count : Int }
# type alias Holder = { tag : Int; mut seen : Int; inner : Owned Counter }
peek : Owned Holder ->{State} Int
let peek h =
  let n =
    borrow_owned h (fun lo ->
      borrow_owned lo.inner (fun li ->
        li.count = lo.tag
        li.count
      )
    )
  ignore h
  n
```

## Каналы, волокна и стандартная библиотека

- **`Queue`:** `Queue.offer_owned : forall (e : ErrorRow) (linear a). Send a => a -> Queue e a ->{Async} Result a Unit`
  атомарно передаёт владельца в очередь (`Ok ()`) либо возвращает того же
  владельца при отказе (`Err returned`). Для ограниченных очередей `Suspend`,
  где вызывающий файбер может быть прерван в ожидании места,
  `Queue.offer_owned_or_cancel : forall (r : ServiceRow) (e : ErrorRow) (c : CaptureRow) (linear a). Send a => (a ->{r} Unit)^c -> a -> Queue e a ->{Async | r} Result a Unit`
  гарантирует единственного владельца при отмене:
  - **Отмена до принятия** (прерывание до того, как потребитель или освобождение
    места примут элемент): рантайм атомарно снимает ожидающую запись и ровно
    один раз непрерываемо вызывает `on_cancel message` перед пробросом
    прерывания. Ни один потребитель не увидит значение, а исходное связывание
    остаётся перемещённым.
  - **Отмена после принятия** (прерывание после того, как элемент уже попал в
    буфер очереди или напрямую передан ожидающему потребителю): `on_cancel` не
    вызывается; единственным владельцем остаётся очередь (и потребитель через
    `Queue.take` либо восстановление через `Queue.close_drain`).
  - **Отказ закрытой, упавшей или отбрасывающей очереди:** возвращает
    `Err message` без вызова `on_cancel`, отдавая исходное значение вызывающему
    коду для восстановления.
  `Queue.take` и `Queue.close_drain` детерминированно передают владение обратно
  (прерванный `Queue.take` не теряет буферизованный элемент и будит следующего
  потребителя). `Queue.peek` требует `Share a` (и `Dup`), а `Queue.shutdown`
  требует `Discard`.
- **`Fiber` и структурированная конкурентность:** `Fiber.spawn`,
  `Fiber.spawn_once`, `FiberHandle.run`, `FiberSet.run`, `FiberMap.run`,
  `parallel`, `parallel_all`, `parallel_results`, `parallel_exits`,
  `race_success`, `race_first`, `timeout`, `timeout_option`,
  `Effect.race_all`, `Effect.race_all_first`, `Effect.all`, `Effect.for_each`,
  `Effect.partition`, `Effect.validate`, `Effect.filter`,
  `Effect.filter_map_effect`, `Effect.replicate_effect` и
  `Effect.timeout_or_else` проверяют границы владельца выполнения как для
  захваченного окружения (`Send c` / `Share c`), так и для передаваемых
  результатов и ошибок (`Send a`, `Send e`). Даже на однопоточных исполнителях
  (JS и VM) захват локального псевдонима (`Ref`, `Local`, изменяемой записи вне
  `Owned` или неквалифицированного замыкания/задачи через обёртку) отклоняется
  (`FLICK-T120` / `FLICK-T121` / `FLICK-G001`), тогда как разделяемые снимки
  (`SynchronizedRef`, `Deferred`, `Queue`, записи с `atomic`, неизменяемые
  данные) и переносимые владельцы (`Owned`, `linear` через `Fiber.spawn_once`)
  проходят. `Fiber.join` однократно передаёт не-`Dup` результат (повторный
  `join` для `Fiber e (Owned r)` даёт `FLICK-T106`), а неограниченный
  неизменяемый результат можно соединять многократно (`Fiber.interrupt` требует
  `Discard`).
  - **Отказ до принятия:** `Fiber.spawn` и `Fiber.spawn_once` на уже
    закрывающемся владельце завершаются ошибкой до запуска дочернего файбера.
  - **Отмена после принятия:** прерывание запущенного дочернего файбера один
    раз выполняет его очистку `defer`/`errdefer`; исходное связывание,
    перемещённое в `spawn_once`, остаётся недоступным.
  - **Отмена до первого ожидания:** дочерний файбер всегда доходит до своей
    первой операции с `Async`. Прерывание, пришедшее раньше, в том числе от
    владельца, который закрылся сразу после запуска, срабатывает на ней.
    Зарегистрируйте `defer` или `errdefer` захваченного владельца до этой
    операции, и он будет освобождён, как бы рано ни пришло прерывание.
- **`Option`, `Result` и `List`:** сохраняющие владение комбинаторы
  `Option.map`, `Option.bind`, `Option.to_result`, `Option.to_list`,
  `Option.flatten`, `Option.match_`, `Result.map`, `Result.map_err`,
  `Result.bind`, `Result.flip`, `Result.merge`, `Result.transpose_option`,
  `List.singleton`, `List.initialize`, `List.map`, `List.each` и
  `List.fold_left` принимают `linear`-значения; отбрасывающие проверки вроде
  `Option.is_some`, `Result.is_ok` и `List.length` принимают `affine`; операции
  с общим доступом (`Ref.get`, `Queue.peek`) требуют `Dup`.

## Возможности хранилища (`Send`, `Share`, `DeepImmutable`)

Три запечатанных класса говорят, что значению можно делать между владельцами
выполнения. Компилятор выводит каждый из всего, до чего значение может
дотянуться: из его полей, содержимого его конструкторов и аргументов типов,
из которых оно составлено. Никакое объявление не добавляет такой класс, а
`instance`, `deriving` или `via` для него отклоняются (`FLICK-C012`).

| Класс | Выполняется, когда | Никогда для |
| - | - | - |
| `DeepImmutable a` | ничто достижимое не изменяемо | поле `mut` или `atomic`, `Ref`, `Local`, `Owned`, функция или вычисление |
| `Share a` | значение — `Dup`, а его единственное изменяемое состояние — поля `atomic`, чьё содержимое — `Share` | поле `mut`, `Ref`, `Local`, `Owned`, значение `affine` или `linear`, код без `^{}` |
| `Send a` | значение — `Share` или исключительный владелец, чьё содержимое — `Send` | поле `mut` вне записи `Owned`, `Ref`, `Local`, код без `^{}` |

Значение `DeepImmutable` также `Send`, а если оно `Dup`, то и `Share`;
значение `Share` также `Send`. Поля записи `Owned` перемещаются вместе с
владельцем, поэтому изменяемое поле в ней не мешает `Send`. Атомарное поле
не делает разделяемым обычное изменяемое поле рядом с ним. Функция,
вычисление (`Eff`, `Lazy`, `Seq`) или упакованный модуль никогда не
`DeepImmutable`. Они `Send` и `Share`, когда их квалификатор исключает
[хранилище, которым может пользоваться только владелец](../regions/#хранилище-которым-может-пользоваться-только-владелец),
а это делает только `^{}`, и каждое захваченное значение обладает классом.
Функция с типом `^{s}` или `^c` никогда не `Send`. Данные, хранящие функции
(`@stores`), подчиняются тому же правилу. Рекурсивный тип обладает классом, когда им
обладают поля каждого конструктора, причём для того же типа класс
предполагается, пока он раскрывается. Тип, аргумент которого растёт на
каждом уровне, как в `Nest (List a)` или `Nest (a, a)`, раскрывается во всё
большие типы, и проверка от него отказывается. Собственные переменные типа конструктора
обладают только теми возможностями, которые называют его ограничения.

```flick
type alias Point = { x : Int; y : Int }
type alias Hits = { atomic hits : Int; name : String }
type alias Counter = { id : Int; mut count : Int }

type Tree a = Leaf | Node (Tree a) a (Tree a)

need_send : forall (affine a). Send a => a -> Unit
let need_send _ = ()

need_share : Share a => a -> Unit
let need_share _ = ()

need_frozen : forall (affine a). DeepImmutable a => a -> Unit
let need_frozen _ = ()

frozen : Tree Point -> Unit
let frozen = need_frozen

shared : Hits -> Unit
let shared = need_share

moved : Owned Counter -> Unit
let moved = need_send
```

Отсутствующая возможность — это `FLICK-T120` для `Send`, `FLICK-T121` для
`Share` и `FLICK-T122` для `DeepImmutable`. Ошибка называет путь от значения
к части, у которой её нет:

```flick fail T121
type alias Stats = { atomic hits : Int; mut last : String }

need_share : Share a => a -> Unit
let need_share _ = ()

publish : Stats -> Unit
let publish = need_share
```

Каждая возможность решается как ограничение класса: сигнатура, которой она
нужна, требует её (`Send a =>`), а вызывающий код доказывает её для типа,
который передаёт. Во время выполнения эти проверки не требуют словаря.

**Непрозрачные и импортированные типы.** Внутри своего модуля непрозрачный
тип выводится из своего представления. Импортирующие модули представления не
видят, поэтому модуль публикует вместе с типом контракт: каждую возможность,
которой представление обладает, когда ею обладает каждый параметр, способный
хранить состояние (`Type` или `ErrorRow`). Импортирующий модуль читает этот
контракт и проверяет аргументы; непрозрачная обёртка над `Ref` или изменяемой
записью не публикует ничего и не обладает ни одним из трёх классов. Контракт
может требовать от аргумента больше, чем даёт сам: полю `atomic` с типом
параметра нужно содержимое `Share`, поэтому такой тип — `Send`, когда его
аргумент — `Share`. Импортированные типы ошибок подчиняются тому же правилу:
если конструктор ошибки виден (`exposing (Err(..))`), вывод проверяет его
поля напрямую и указывает путь к проблемному полю; если ошибка импортирована
без конструктора или через транзитивный интерфейс, вывод читает контракт,
опубликованный вместе с её определением.

**Строки ошибок и захватов.** `Send`, `Share` и `DeepImmutable` (в отличие от
`Dup` и `Discard`, которые остаются ограниченными киндом `Type`) принимают
аргумент кинда `ErrorRow` (`Send e`, `Share e`, `DeepImmutable e`). Строка
ошибок обладает классом, когда им обладает каждый тип ошибки в строке и все
данные в её конструкторе (для пустой строки `none` выполняется тривиально);
открытая строка проверяет свои конкретные элементы и хвост, а переменной
строки нужно соответствующее ограничение вроде `Share e =>`. `Send` и `Share`
(но не `DeepImmutable`) также принимают аргумент кинда `CaptureRow` (`Send c`,
`Share c`): квалификатор под таким ограничением допускает регионы областей
(проверяемые через `Fiber.Outlives`), но запрещает локальное изменяемое
хранилище владельца (`Ref`, `Local`, изменяемые записи и неквалифицированные
замыкания).

**Заявленные контракты.** У типа, представление которого типизация не видит,
то есть у типа без тела или нативного типа (`@native when …`), есть только
контракты, заявленные в его объявлении, кроме собственных типов языка:
скаляров, `String`, `FuncRef`, `ServiceTag`, а также `List` и `Redacted` от
аргументов, обладающих возможностью. `@capability` заявляет один класс;
`when` перечисляет через запятую класс, нужный каждому параметру:

```flick
@reviewed "native-pool@3.0.1 sha256:9f86d081884c7d659a2feaa0c55ad015a3bf4f1b2b0b822cd15d6c15b0f00a08"
@capability Share when Share a
type Pool a

@reviewed "native-pool@3.0.1 sha256:9f86d081884c7d659a2feaa0c55ad015a3bf4f1b2b0b822cd15d6c15b0f00a08"
@capability Send when Send k, Send v
type Table k v
```

- Заявленный `Share` или `DeepImmutable` даёт и `Send`, а `DeepImmutable`
  даёт `Share` типу, значения которого можно дублировать.
- Тип, тело которого типизация видит, выводится, и заявление перед ним —
  `FLICK-S014`; как и `when`, называющий не параметр типа, или класс,
  заявленный дважды.
- У нативного типа есть покрывающее тело, которое выполняют цели вне условия
  его `@native`. Это тело должно выводить каждое заявление, иначе заявление —
  `FLICK-T120`, `FLICK-T121` или `FLICK-T122` с частью, которой класса не
  хватает.
- Компилятор не видит представления, о котором говорит заявление, поэтому вне
  встроенных модулей каждому заявлению нужен `@reviewed` с пакетом и SHA-256
  проверенной кем-то версии (`FLICK-R016`). `@reviewed` стоит только вместе с
  заявлениями своего типа.
- Импортирующий модуль читает заявленный контракт так же, как выведенный, из
  интерфейса и проверяет по нему аргументы.

Стандартная библиотека заявляет `DeepImmutable` для `Bytes`, `Duration`,
`DateTime`, `TimeZone`, `Cron`, `BigDecimal`, `RegExp`, `Json`, а также адресов
и DNS-записей `Net`: их значения не меняются ни на одной цели. `NonEmpty`,
`Chunk`, `NonEmptyChunk` и `Trie` обладают каждым классом, когда им обладают
их элементы. `SynchronizedRef`, `SubscriptionRef`, `PubSub`,
`PartitionedSemaphore`, `TxRef`, `TxChunk`, `TxPubSub`, `TxSubscriptionRef` и
`TxPriorityQueue` — `Share`, когда их параметры — `Share`, а `Semaphore`,
`Latch`, `TxSemaphore` и `TxReentrantLock` — `Share`: Go охраняет их хранилище
блокировкой или транзакцией, а JS и VM выполняют файберы в одном потоке.
`DeepImmutable` они не бывают никогда. `Deferred`, `TxDeferred` и `TxQueue`
обладают `Share`, когда `Share` обладают и их параметр значения, и их строка
ошибок (`@capability Share when Share a, Share e`), `Queue` — когда её элементы
обладают `Send`, а строка ошибок — `Share`
(`@capability Share when Send a, Share e`, поскольку каждый элемент передаётся
не более чем одному потребителю, а `Queue.peek` отдельно требует `Share a`),
`Fiber.Owner` и `Layer.MemoMap` обладают `Share`, `Exit` обладает `Send` при `Send a, Send e` и
`Share` при `Share a, Share e`, `Failure` обладает `Send` при `Send e` и
`Share` при `Share e`, `Fiber.Fiber` обладает `Send` при `Send a, Send e`
и `Share` при `Share a, Share e`, `FiberHandle` и `FiberSet` обладают `Share`
при `Share a, Share e` (а `FiberMap` также требует `Share k`), `Arena.Value`
обладает `Send` при `Send a` и `Share` при `Share a`, `BufferPool` обладает
`Share` при `Share a`, `Pool` обладает `Share` при `Share a, Share e`
(`Pool.make` и `Pool.make_with_ttl` принимают `acquire` под `^{}`), `Request`
обладает каждым классом своего полезного значения `p`, `Request.Entry` и
`RequestResolver` обладают `Share` при `Share p, Share a, Share e` (построители
`RequestResolver` принимают колбэки и задачи под `^{}`), а `Cache` — когда
`Share` обладают его ключ, значение и строка ошибок (`Cache.make` и
`Cache.make_with` принимают колбэки с квалификатором `^{}`, так как кэш их
хранит).

Типы, хранящие функции, заявляют то, что позволяют принимаемые ими функции.
`EqHash` — `Share`, потому что `EqHash.with` принимает равенство и хеш под
`^{}`. `HashMap` обладает `Send` и `Share`, когда ими обладают его ключи и
значения, а `HashSet` — когда ими обладают его элементы. `TxHashMap` и `TxHashSet` — `Share`, когда их параметры —
`Share`. `Schema`, `Url` и `Form` — `Share` при любом параметре: их
построители принимают функции под `^{}`. `PureCodec`, `Codec` и `FieldCodec`
— `Share`, когда их параметры — `Share`, но только под `^{}`, как и другие
данные `@stores`. Теги `EqHash.Canonical`, `Sql.Pg`, `Sql.Sqlite`,
`Buffer.Managed`, а также теги расположения и направления `Memory.Placement` не
имеют значений и заявляют `DeepImmutable`.

## Атомарные поля записей

Поля, объявленные с модификатором `atomic` в типе записи (например,
`{ atomic hits : Int; label : String }`), нельзя читать или записывать через
обычное обращение `.field`, присваивание `.field =` или составное присваивание
(`FLICK-T003`, `FLICK-T069`). Каждый доступ выполняется через модуль `Atomic` с
типизированной меткой поля, проверяемой ограничением
`Record.HasAtomicField l r a`.

Поддерживаемые скалярные представления:

- **`AtomicScalar` (`load_field`, `store_field`, `swap_field`, `compare_and_set_field`, `compare_exchange_field`):**
  `Bool`, `Int` (32-битное знаковое), `Int8`, `Int16`, `Int64`, `UInt8`,
  `UInt16`, `UInt32`, `UInt64`.
- **`AtomicInt` (`fetch_add_field`, `fetch_sub_field`):** `Int`, `Int8`,
  `Int16`, `Int64`, `UInt8`, `UInt16`, `UInt32`, `UInt64` с арифметикой
  переполнения в дополнительном коде по ширине типа.
- Записи, у которых все изменяемые поля объявлены как `atomic` и имеют типы с
  `Share`, автоматически выводят `Share` и `Send`, поэтому их можно напрямую
  разделять между `Fiber.spawn`.
- На целевой платформе Go каждый `atomic`-слот выровнен по своей разрядности и
  опирается на аппаратные примитивы `sync/atomic`; в кооперативных однопоточных
  средах (JS и VM) каждая операция выполняется как один неделимый шаг.

Все операции по умолчанию используют последовательно согласованное
упорядочение (`SeqCst`):

| Операция | Ограничения | Эффект | Результат |
| - | - | - | - |
| `Atomic.load_field label r` | `HasAtomicField l r a`, `AtomicScalar a` | `State` | Текущее значение `a` |
| `Atomic.store_field label value r` | `HasAtomicField l r a`, `AtomicScalar a` | `State` | `Unit` |
| `Atomic.swap_field label value r` | `HasAtomicField l r a`, `AtomicScalar a` | `State` | Предыдущее значение `a` |
| `Atomic.fetch_add_field label delta r` | `HasAtomicField l r a`, `AtomicInt a` | `State` | Предыдущее значение `a` (сложение с переполнением) |
| `Atomic.fetch_sub_field label delta r` | `HasAtomicField l r a`, `AtomicInt a` | `State` | Предыдущее значение `a` (вычитание с переполнением) |
| `Atomic.compare_and_set_field label expected desired r` | `HasAtomicField l r a`, `AtomicScalar a` | `State` | `Bool` (`true`, если обмен выполнен) |
| `Atomic.compare_exchange_field label expected desired r` | `HasAtomicField l r a`, `AtomicScalar a` | `State` | `Ok previous` при совпадении, `Err observed` при конфликте |

Последовательность `load_field` и последующего `store_field` всегда остаётся
двумя раздельными атомарными событиями и может потерять обновление при
чередовании с другим файбером или потоком. Компилятор никогда не сворачивает
пару чтение+запись в неявный `fetch_add`; используйте явную RMW-операцию, когда
чтение и обновление должны быть неделимы.

### Расширенные порядки памяти (`Atomic.Ordered`)

Код, которому нужны явные порядки памяти, импортирует `Atomic.Ordered`.
Статические теги (`Relaxed`, `Acquire`, `Release`, `AcqRel`, `SeqCst`)
проверяются на этапе компиляции через классы `ValidLoadOrder`,
`ValidStoreOrder`, `ValidRmwOrder` и `ValidCasOrders`; динамический выбор
`MemoryOrder` проверяется до обращения к хранилищу через `validate_*` и `try_*`
(возвращая `Err OrderError` без изменения поля).

Таблица допустимости по семействам операций:

| Семейство операций | Допустимые порядки | Запрещённые порядки |
| - | - | - |
| `load_field` | `Relaxed`, `Acquire`, `SeqCst` | `Release`, `AcqRel` (`FLICK-C001` / `InvalidLoadOrder`) |
| `store_field` | `Relaxed`, `Release`, `SeqCst` | `Acquire`, `AcqRel` (`FLICK-C001` / `InvalidStoreOrder`) |
| `swap_field`, `fetch_add_field`, `fetch_sub_field` | `Relaxed`, `Acquire`, `Release`, `AcqRel`, `SeqCst` | Нет |
| `compare_and_set_field`, `compare_exchange_field` | 9 допустимых пар `(success, failure)` ниже | Любой `failure` с release-семантикой (`Release`, `AcqRel`) или `failure` сильнее `success` (`FLICK-C001` / `InvalidCasFailureOrder`) |

Допустимые пары `(success, failure)` для CAS:

- `(Relaxed, Relaxed)`
- `(Acquire, Relaxed)`, `(Acquire, Acquire)`
- `(Release, Relaxed)`
- `(AcqRel, Relaxed)`, `(AcqRel, Acquire)`
- `(SeqCst, Relaxed)`, `(SeqCst, Acquire)`, `(SeqCst, SeqCst)`

Матрица понижения и усиления по бэкендам (понижение **никогда не ослабляет**
запрошенный порядок):

| Профиль бэкенда | Принимаемые законные порядки | Фактическая синхронизация | Подтверждение |
| - | - | - | - |
| `flick/js` (кооперативный однопоточный) | Все законные пары load/store/RMW/CAS | Усиливается до `SeqCst` (единый последовательный порядок потока) | `flick/tests/atomic_ordered.rs` (`atomic_ordered_runs_on_js_1287`) |
| `flick/go` (`sync/atomic`) | Все законные пары load/store/RMW/CAS | Усиливается до `SeqCst` (модель памяти Go гарантирует `SeqCst` для `sync/atomic`) | `flick/tests/atomic_ordered.rs` (`atomic_ordered_runs_on_go_1287`), `runtime-go/flickrt/atomic_test.go` |
| `flick/vm` и эталонная модель | Все законные пары load/store/RMW/CAS | Усиливается до `SeqCst` (неделимые шаги `RefGet`/`RefSet`/`RefModify`) | `flick/tests/atomic_ordered.rs` (`atomic_ordered_runs_on_vm_1287`), `flick-model/tests/atomic_ordered.rs` |

### Версионированная публикация снимков (`AtomicRef`)

`AtomicRef a` публикует целостные `DeepImmutable`-снимки между файберами и
потоками (`@capability Send when DeepImmutable a`,
`@capability Share when DeepImmutable a`). Операции `make`, `load`, `get`,
`store`, `publish`, `swap`, `compare_and_set` и `compare_exchange` требуют
`DeepImmutable a`, отклоняя вложенные `Ref`, записи с `mut`- или
`atomic`-полями, изменяемые буферы, `SynchronizedRef`, неаннотированные
непрозрачные дескрипторы и неограниченные обобщённые параметры (`FLICK-T122` /
`FLICK-C001`).

Прежний `Ref.compare_and_set` по значению остаётся отдельно в модуле `Ref` (он
требует `Eq a` и сравнивает содержимое). В отличие от него `AtomicRef` выдаёт
неизменяемый `Snapshot a` при каждой публикации:

- **Целостность снимка:** публикация составного значения, например `(n, n)`,
  атомарна; читатели никогда не видят разорванную пару и могут удерживать
  старый `Snapshot a` сколь угодно долго (`Snapshot a` сам обладает
  `DeepImmutable`, `Send` и `Share`).
- **Идентичность публикации и защита от ABA:** `compare_and_set`,
  `compare_exchange` и `same_publication` сравнивают идентичность публикации, а
  не равенство значений. После `A -> B -> A` устаревший токен от первого `A`
  не может выполнить запись, а типу данных не требуется экземпляр `Eq`.
- **Область действия токена и политика переполнения/переиспользования:**
  `Snapshot a` действителен только для того `AtomicRef`, который его создал;
  токен от другого `AtomicRef` всегда даёт конфликт. На бэкендах со сборкой
  мусора (`flick/js`, `flick/go`) каждая публикация создаёт новый неизменяемый
  узел снимка и CAS сравнивает идентичность узла (пока вызывающий держит токен,
  узел остаётся живым и не может совпасть ни при `A -> B -> A`, ни при
  переполнении 64-битного счётчика `version`). В VM и эталонной модели снимок
  хранит `(ячейка_владельца, int64_версия, значение)` и проверяет как
  `RefSame` владельца, так и монотонную 64-битную версию.
- **Тесты соответствия:** `flick/tests/atomic_ref.rs` (JS, Go, VM: целостность
  пар и `A -> B -> A`), `runtime-go/flickrt/atomic_ref_test.go` (`go test -race`)
  и `flick-model/tests/atomic_ref.rs` (модель + VM с подсчётом ссылок).

#### Однократные (`try_modify`) и повторяющиеся (`modify_retry`) обновления

`AtomicRef` разделяет однократные и повторяющиеся обновления, чтобы при
конкуренции никогда не повторялись побочные эффекты и не переиспользовались
перемещённые захваты:

- **`AtomicRef.try_modify` / `try_update` (одна попытка):** принимает чистый
  одноразовый колбэк `Once (a -> (b, a))^c`, вычисляет его не более одного раза
  и выполняет единственный версионированный CAS. При успехе возвращает
  `Committed result snapshot`; при конфликте отбрасывает неопубликованного
  кандидата и возвращает `Conflict observed` без повтора. Допускает перемещение
  `affine`- или `Owned`-захватов в единственную попытку; эффекты времени
  выполнения внутри чистой стрелки отклоняются (`FLICK-E001` / `FLICK-E002`).
- **`AtomicRef.modify_retry` / `update_retry` (с повтором):** требует чистый
  многоразовый колбэк `(a -> (b, a))^{}`. При конфликте CAS загружает новый
  снимок и пересчитывает кандидата; наружу выходит только результат успешной
  попытки. Эффекты времени выполнения (`State`, `IO`, `Async`, `mut s`),
  внешние изменяемые захваты (`Ref`, `Local`) и одноразовые `Once`-захваты
  (`affine`, `linear`, `Owned`) отклоняются статически (`FLICK-E001`,
  `FLICK-E002`, `FLICK-G001`, `FLICK-T108`).
- **Дефект до CAS:** если колбэк завершается дефектом до выполнения CAS,
  текущая публикация и версия `AtomicRef` остаются неизменными.
- **Детерминированные перехватчики конфликтов:** `try_modify_before_cas` и
  `modify_retry_before_cas` позволяют тестам и расписаниям вводить конкуренцию
  или считать попытки непосредственно перед CAS, сохраняя сам колбэк чистым
  (`flick/tests/atomic_ref_modify.rs`, `flick-model/tests/atomic_ref_modify.rs`).

#### Защита читателей и освобождение устаревших снимков по бэкендам

Читатель, приостановившийся сразу после `AtomicRef.load`, обязан по-прежнему
читать исходный `Snapshot a` после произвольного числа замен и оборота памяти,
а устаревшие снимки освобождаются только после снятия всех защит (включая
завершение или отмену читателя):

| Профиль бэкенда | Заявляемые возможности | Стратегия защиты и освобождения | Проверенные допущения и подтверждение |
| - | - | - | - |
| `flick/js` | `storage.publication`, `storage.publication.gc` | Корневые ссылки GC на неизменяемые узлы `AtomicRefSnapshot` через кооперативные приостановки и отмену | GC V8/JS удерживает каждый живой `Snapshot` до освобождения или отмены; `flick/tests/atomic_reclaim.rs` (`atomic_reclaim_runs_on_js_1290`) |
| `flick/go` | `storage.publication`, `storage.publication.gc` | Конкурентные корни GC поверх неблокирующих чтений `atomic.Pointer[AtomicRefSnapshot]` | Трёхцветный GC Go удерживает указатели на стеке/в куче при вытеснении горутин и не переиспользует адрес живого снимка; `runtime-go/flickrt/atomic_ref_test.go` (`TestAtomicRefPausedReaderChurnAndGC` под `go test -race`), `flick/tests/atomic_reclaim.rs` (`atomic_reclaim_runs_on_go_1290`) |
| `flick/vm` | `storage.publication`, `storage.publication.rc` | Защищённый захват с подсчётом ссылок Perceus (`RefGet` увеличивает счётчик в шаге ячейки) + проверенный протокол эпох покоя (`vm/kernel/src/reclaim.rs`) | Активные читатели удерживают снимок (`RC >= 1` / охранник эпохи); отмена и выход детерминированно снимают защиту, покой освобождает все устаревшие слоты без утечек (`Heap::finish()`), переиспользование слота повышает версию; `vm/kernel/tests/reclaim.rs`, `flick-model/tests/atomic_reclaim.rs`, `flick/tests/atomic_reclaim.rs` (`atomic_reclaim_runs_on_vm_1290`) |
| `flick/wasm` | *(без `storage.publication`)* | Не поддерживается — нет проверенной стратегии освобождения для конкурентной публикации | Отклоняет `storage.publication` на этапе `check_target` до запуска; `flick/tests/atomic_reclaim.rs` (`enabled_and_unsupported_profiles_report_publication_reclamation_truthfully_1290`) |

### Гарантии прогресса по операциям и профилям (`Atomic.Progress`)

Семантическая атомарность и аппаратный прогресс без блокировок (lock-free)
отражаются раздельно через `Atomic.Progress`, возможности `describe()` бэкендов
и машиночитаемый отчёт `flick_backend_support::atomic_progress::profile_report_json`.
Запрос `RequireLockFreeStrict` отклоняется на предпроверке до запуска на любом
неподходящем профиле или операции; `RequireLockFreeOrFallback` явно показывает
допущенный запасной режим вызывающему коду и инструментам. Произвольные
повторяемые колбэки `modify_retry` и операции публикации с выделением памяти
никогда не наследуют безусловную гарантию lock-free.

| Профиль | Возможности прогресса в `describe()` | Скалярные `load`/`store`/`swap`/`fetch_add`/`CAS` | `AtomicRef.load` | `AtomicRef.store`/`swap`/`CAS` | `AtomicRef.try_modify` / `modify_retry` | Допущения и подтверждение |
| - | - | - | - | - | - | - |
| `flick/go` | `atomic.progress.scalar-lock-free`, `atomic.progress.snapshot-conditional` | **Lock-free** (`Bool`: 1Б; `Int8`/`Int16`/`Int`/`UInt8`/`UInt16`/`UInt32`: выравн. 4Б; `Int64`/`UInt64`: 8Б; `SeqCst`) | **Lock-free** (8Б `atomic.Pointer.Load`, без выделений) | **Условно** (аппаратный lock-free указатель; выделение узла и safepoints GC Go могут блокировать) | **Условно** (колбэк вызывающего, выделения, GC и повторы при конкуренции) | `runtime-go/flickrt/atomic.go`, `atomic_ref.go`, `flick-backend-support/tests/atomic_progress.rs` |
| `flick/js` | `atomic.progress.cooperative` | **Кооперативная атомарность** (`SeqCst`, однопоточный цикл событий — не вытесняющий lock-free) | **Кооперативная атомарность** | **Кооперативная атомарность** | **Кооперативная атомарность** | `runtime/src/core/atomic.ts`, `atomic_ref.ts`, `flick/tests/atomic_progress.rs` |
| `flick/vm` | `atomic.progress.cooperative` | **Кооперативная атомарность** (`SeqCst`, неделимый шаг `RefGet`/`RefSet`/`RefModify`) | **Кооперативная атомарность** | **Кооперативная атомарность** | **Кооперативная атомарность** | `flick-core/src/opt/perceus/source/std_atomic.rs`, `vm/kernel/src/reclaim.rs` |
| `flick/wasm` | *(нет)* | **Не поддерживается** | **Не поддерживается** | **Не поддерживается** | **Не поддерживается** | `backends/wasm/src/component.rs`, `flick/tests/atomic_progress.rs` |

Таблица говорит о хранилище одной программы. [`Js.Shared`](../ffi/#ячейки-общие-для-воркеров)
в неё не входит: его ячейки нужны воркерам JavaScript, и каждая операция над
ними выполняется без блокировок.

### Последовательный эталонный оракул и воспроизведение трасс (`flick-model::atomic_oracle`)

Реальные истории атомарных операций проверяются версионированным
последовательным эталонным оракулом (`ORACLE_VERSION = "0.1.0"` в
`flick-model/src/atomic_oracle.rs`) с учётом предшествования в реальном
времени, версионированных токенов снимков, корректности освобождения памяти и
литмус-правил порядков памяти. Категории свидетельств (`model_checking`,
`controlled_schedule`, `litmus`, `stress`) атрибутируются раздельно.

- **Версионированные эталонные и контрольные фикстуры (`tests/atomic_oracle/`):**
  - `golden_valid_concurrent.json` — корректный конкурентный `fetch_add`, принудительный `A -> B -> A` CAS и чтение удержанного снимка.
  - `control_lost_rmw.json`, `control_torn_snapshot.json`, `control_stale_token.json`, `control_premature_reclaim.json` — намеренно сломанные контрольные истории, которые оракул обязан отклонять и минимизировать.
- **Детерминированные сценарии и воспроизведение по seed/трассе:** `ForcedAba`, `PausedReaderChurn`, `CallbackRetryConflict` и `TwoWriterFetchAdd` записывают решения планировщика и побитово воспроизводят историю.
- **Команды воспроизведения:**
  - Оракул, контрольные отказы, воспроизведение по seed и литмус-матрица: `cargo test -p flick-model --test atomic_oracle`
  - Сбор и проверка живых трасс `flick/js`, `flick/go` и `flick/vm`: `cargo test -p flick --profile e2e --test atomic_oracle_replay -- --include-ignored`

## Массивы, общие для одного владельца (`MutableArray`)

`MutableArray a` — массив фиксированной длины, который живёт дольше блока
`mut`. Каждая переменная одного массива видит все записи в него; два вызова
`make` или `from_list` дают независимые массивы, а `from_list` и `to_list`
копируют элементы, поэтому список никогда не меняется. Границы у `get` и `set`
те же, что у `Local.Array`: индекс вне `0 .. length - 1` завершается ошибкой
`Local.Array.IndexError` и ничего не меняет, а отрицательный размер даёт пустой
массив.

```flick
module App.Visits exposing (..)

import Local.Array exposing (IndexError)
import MutableArray exposing (MutableArray)

/// One counter for each page, which every holder of the array sees.
visit : MutableArray Int -> Int ->{State; IndexError} Int
let visit pages page =
  let count = MutableArray.get pages page + 1
  MutableArray.set pages page count
  count

twice : Unit ->{State; IndexError} List Int
let twice () =
  let pages = MutableArray.make 3 0
  let alias = pages
  let _ = visit pages 1
  let _ = visit alias 1
  MutableArray.to_list pages
```

Массив остаётся у кода, который его создал. Он не обладает `Send`, поэтому
файбер не может его захватить (`FLICK-T120`), а запись `Owned` не может его
держать (`FLICK-T117`). Чтобы передать хранилище другому владельцу, заполните
`OwnedArray` и переместите его; `OwnedArray.thaw (MutableArray.snapshot a)`
копирует элементы существующего массива. Выбирайте по тому, где живёт
состояние:

| Массив | Живёт в | Псевдонимы | Переходит к другому владельцу |
| - | - | - | - |
| `Local.Array` | одном блоке `mut` | да, внутри блока | нет |
| `MutableArray` | владельце, который его создал | да | нет |
| `OwnedArray` | переменной, которая его держит | нет | да, перемещением |

VM, JavaScript и Go его поддерживают. Прямой Wasm отклоняет его с `FLICK-P012`.

## Непересекающиеся владеемые массивы (`OwnedArray`)

`OwnedArray a` (`affine type OwnedArray a`, `@capability Send when Send a`)
представляет исключительное владение непрерывным полуоткрытым диапазоном
`[start, end)` изменяемого буфера:

- **Потребляющее разбиение и переиспользование буфера без копирования:**
  `OwnedArray.split_at mid arr` потребляет `arr` и возвращает непересекающиеся
  диапазоны `[start, start + mid)` и `[start + mid, end)` поверх того же
  исходного буфера (`same_backing == true`, без копирования элементов).
  Разбиение по `0` или `length` даёт допустимый пустой диапазон, не принимающий
  записей и корректно соединяемый обратно; вложенные разбиения поддерживаются
  на любой глубине. Повторное использование родителя после `split_at` или уже
  потреблённой части в `join` отклоняется статически (`FLICK-T106`).
- **Проверка происхождения при соединении и сохранение владения при ошибках:**
  `OwnedArray.join left right` потребляет оба дескриптора и проверяет
  идентичность буфера (`same_backing`) и точную смежность
  (`left.end == right.start`) перед восстановлением `[left.start, right.end)`.
  Чужие буферы (`UnrelatedBacking`), перекрытия (`Overlapping`), обратный
  порядок (`Reordered`) и разрывы (`NonAdjacent`) отклоняются без создания
  второго владельца и возвращают оба исходных дескриптора в `Err`. Выход за
  границы в `split_at`, `get`, `set` и `swap` также сохраняет исходного
  владельца.
- **Синхронное заимствование в регионе:** `OwnedArray.borrow` одалживает
  `Slice s a`, привязанный к региону `s` ранга 2, статически запрещая удержание
  или утечку среза за пределы колбэка.
- **Граница глубокой непересекаемости:** непересекаемость индексов сама по себе
  не исключает псевдонимов на общий изменяемый объект внутри элементов.
  Поэтому `OwnedArray.make`, `initialize` и `from_list` требуют
  `DeepImmutable a` (скаляры и неизменяемые данные — отклоняя `Ref`, `Local`,
  обычные изменяемые записи вне `Owned`, `SynchronizedRef`, `AtomicRef` и
  `Buffer.Local.Mutable` ошибкой `FLICK-T122`), а `from_owned_list` и
  `initialize_owned` принимают исключительно владеемые элементы `Owned r`
  (`!Dup`, проверенные `FLICK-T117` на отсутствие разделяемого изменяемого
  состояния).
- **Структурированные параллельные чанки (`parallel_chunks`, `try_parallel_chunks`):**
  разбивают `OwnedArray` на детерминированные полуоткрытые диапазоны
  `OwnedArray.chunk_ranges len chunk_size` (независимые от числа воркеров),
  одалживают каждому воркеру проверенный непересекающийся `Slice s a` и
  дожидаются завершения всех воркеров до возврата собранного обратно
  `OwnedArray` (с переиспользованием буфера) и результатов в порядке индексов
  чанков.
  - **Расписания и параллельные профили:** `Sequential` и `Workers 1` выполняются
    детерминированно в вызывающем файбере; `Workers n` (`n > 1`) запускает
    реальные конкурентные горутины на `flick/go` (проверено без гонок через
    `go run -race` для `Workers 1/2/4/8` в `flick/tests/owned_array_parallel.rs`)
    и ограниченные структурированные файберы на `flick/js` и `flick/vm`.
  - **Запрет захватов, эффектов и утечки срезов:** `^{}` отклоняет захват
    внешних изменяемых псевдонимов (`Ref`, `Local`, изменяемые записи ->
    `FLICK-G001`) и недублируемых `Owned` (`FLICK-T108`); `forall (s : Region).`
    ранга 2 отклоняет удержание или возврат `Slice s a` (`FLICK-T007` /
    `FLICK-G002`); `->{State}` в `parallel_chunks` отклоняет
    `IO`/`Async`/`Console` (`FLICK-E002`); запись вне границ чанка возвращает
    `Err IndexOutOfBounds`, не затрагивая соседние диапазоны.
  - **Отмена, дефекты и восстановление после дренажа:** при ошибке, дефекте или
    прерывании одного воркера во время паузы другого все соседние воркеры
    прерываются и дожидаются полного завершения (`live_writers_after_drain == 0`);
    `try_parallel_chunks` возвращает восстановленный `OwnedArray` в
    `Err (ChunkFailed/Interrupted { partial_writes = true; live_writers_after_drain = 0 }, arr)`
    только после окончания всех заимствований.

## Копирование, заморозка и разморозка буферов

У `Local.Array`, `MutableArray`, `Buffer.Local` и `OwnedArray` преобразования
называются одинаково. По имени видно, что у результата общего с источником:

| Преобразование | Принимает | Возвращает | Память результата | Элементы |
| - | - | - | - | - |
| `to_list` | буфер, он остаётся доступен | список | копия | любые; изменяемые общие |
| `snapshot` | буфер, он остаётся доступен | список, который не изменится | копия | `DeepImmutable` |
| `clone` | буфер, он остаётся доступен | ещё один такой же буфер | копия | любые; изменяемые общие |
| `freeze` | `OwnedArray`, забирая его | список, который не изменится | не обещана | `DeepImmutable` |
| `into_list` | `OwnedArray`, забирая его | список | не обещана | любые, в том числе `Owned` |
| `thaw` | список, он остаётся доступен | новый буфер | копия | `DeepImmutable` |
| `from_list` | список, он остаётся доступен | новый буфер | копия | любые; изменяемые общие |

`OwnedArray` допускает меньше, потому что два таких массива не могут вести к
одному изменяемому значению: `from_list` и `clone` принимают только элементы с
`DeepImmutable`, а `to_list` у него нет. `snapshot` и `clone` возвращают вместе с
результатом и владельца. `Buffer.Local` заполняют через `make` и `copy`, а не
через `thaw`.

Копируется сам буфер, а не то, на что ссылаются его элементы:

```flick
module App.Twins exposing (..)

import Local.Array exposing (IndexError)
import MutableArray

type alias Cell = { mut value : Int }

/// Both arrays hold one cell, so this is 7 and not 1.
seen_through_the_source : Unit ->{State; IndexError} Int
let seen_through_the_source () =
  let cell : Cell = { value = 1 }
  let cells = MutableArray.make 1 cell
  let copy = MutableArray.clone cells
  (MutableArray.get copy 0).value = 7
  (MutableArray.get cells 0).value

/// Numbers cannot change: the snapshot stays `[1, 2]`.
snapshot_stays : Unit ->{State; IndexError} List Int
let snapshot_stays () =
  let numbers = MutableArray.thaw [1, 2]
  let before = MutableArray.snapshot numbers
  MutableArray.set numbers 0 9
  before
```

`MutableArray.snapshot cells` дал бы `FLICK-T122`: содержимое, которое кто-то
ещё может изменить, — не снимок. `freeze` требует единственного владельца, чтобы
после него никто не мог писать, поэтому есть только у `OwnedArray`. Обращение к
массиву после `freeze` — это `FLICK-T106`, и внутри заимствования тоже. На
`MutableArray` могут ссылаться другие переменные, а массив блока `mut` за его
пределами не виден, поэтому там последним шагом служит `snapshot`. Ни одна из
этих функций не обещает использовать память повторно или копировать вложенные
значения.

### Та же память без копирования

Ещё два преобразования `OwnedArray` никогда не копируют элементы.
`FrozenArray a` (`affine type`) — это массив, в который пока никто не пишет.
Владелец у него один, и другого доказательства не нужно: `thaw_unique` может
вернуть ту же память для записи на любой цели, где есть `OwnedArray`.

```flick
module App.Reuse exposing (..)

import OwnedArray exposing (OwnedArray)

/// Reads the first element of frozen contents and writes to them again. The
/// storage is the same all the way.
round_trip : OwnedArray Int ->{State} OwnedArray Int
let round_trip a =
  let frozen = OwnedArray.freeze_unique a
  let (_, frozen) = OwnedArray.frozen_get 0 frozen
  OwnedArray.thaw_unique frozen

/// The storage as a list, or a copy of the part this owner has. JavaScript only.
publish : OwnedArray Int ->{State} List Int
let publish a =
  match OwnedArray.freeze_zero_copy a with
  | Ok xs -> xs
  | Err part -> OwnedArray.freeze part
```

| Функция | Принимает | Возвращает |
| - | - | - |
| `freeze_unique` | `OwnedArray`, забирая его | `FrozenArray` |
| `frozen_length`, `frozen_get` | `FrozenArray` | ответ и тот же `FrozenArray` |
| `thaw_unique` | `FrozenArray`, забирая его | `OwnedArray` |
| `share` | `FrozenArray`, забирая его | `Ok` со списком или `Err` с `FrozenArray` |
| `freeze_zero_copy` | `OwnedArray`, забирая его | `Ok` со списком или `Err` с `OwnedArray` |

`share` и `freeze_zero_copy` превращают саму память массива в обычный список.

- Для этого список и массив должны быть одинаково устроены в памяти
  (`storage.reuse`). На других целях сборка останавливается на вызове с
  `FLICK-P012` или `FLICK-P013`. Копии вместо этого не будет.
- Диапазон должен охватывать всю память. Часть разделённого массива
  возвращается в `Err` без изменений: сначала соедините части через `join` или
  возьмите `freeze`.
- Пустой массив не исключение: его пустая память становится пустым списком.
- Обратного пути нет. Держать список может кто угодно, и никто их не считает,
  поэтому `thaw_unique` не принимает список, а `thaw` копирует его.
- Кто забрал массив, забрал его насовсем. Обращение к нему позже или пока
  одолжен его срез — это `FLICK-T106`.

## Детерминированные параллельные коллекции (`Parallel`)

Модуль `Parallel` реализует детерминированные параллельные операции над
коллекциями поверх непересекающихся разделов `OwnedArray` с конфигурациями
`Parallel.sequential chunk_size`, `Parallel.workers n chunk_size` и
`Parallel.default_config`:

- **`Parallel.tabulate`, `Parallel.map`, `Parallel.filter`:** требуют элементы
  с `DeepImmutable` и чистые колбэки `^{}`. Колбэки могут захватывать
  неизменяемые таблицы поиска (`List`, `HashMap`), тогда как эффекты времени
  выполнения (`IO`, `State`, `Async`) и изменяемые или недублируемые захваты
  (`Ref`, `Local`, изменяемые записи, `Owned`) отклоняются статически
  (`FLICK-E001`, `FLICK-G001`, `FLICK-T108`, `FLICK-T122`). Порядок результата
  всегда совпадает с последовательными оракулами (`Parallel.tabulate_reference`,
  `Parallel.map_reference`, `Parallel.filter_reference`) независимо от числа
  воркеров и порядка их завершения.
- **`Parallel.reduce`, `Parallel.scan_inclusive`, `Parallel.scan_exclusive`:**
  используют фиксированное логическое дерево группировки, определяемое только
  размером чанка `config.chunk_size` и независимое от числа воркеров
  (`Sequential`, `Workers 1/2/3/4/8`):
  - `Parallel.reduce` возвращает `zero` на `[]`; на непустом входе сворачивает
    каждый логический лист из `chunk_size` элементов слева направо и объединяет
    результаты листов поуровнево в фиксированном попарном бинарном дереве
    (`(L_0 ⊕ L_1), (L_2 ⊕ L_3), ...`), побитово совпадая с
    `Parallel.reduce_reference` даже на неассоциативном сложении IEEE-754
    (например, `[1e16, -1e16, 1.0]` при `chunk_size = 2` даёт `1.0`, а
    `[0.0, 1e16, -1e16, 1.0]` даёт `0.0` при `chunk_size = 2` и `1.0` при
    `chunk_size = 4`).
  - `Parallel.scan_inclusive` вычисляет локальные инклюзивные префиксы по
    логическим блокам параллельно, прогоняет суммы блоков слева направо в
    фиксированные переносы и параллельно сдвигает блоки `k >= 1` (`[]` -> `[]`),
    совпадая с `Parallel.scan_inclusive_reference`.
  - `Parallel.scan_exclusive` возвращает `([], zero)` на `[]` и
    `(префиксы_длины_n_начинающиеся_с_zero, total)` на непустых входах, совпадая
    с `Parallel.scan_exclusive_reference`.
- **`Parallel.sort`, `Parallel.sort_by`:** строго **стабильная**
  детерминированная параллельная сортировка поверх приватного непересекающегося
  временного буфера `OwnedArray` (никогда не выдаваемого наружу):
  - **Гарантия порядка равных ключей:** когда `cmp left right != GT` (`LT` или
    `EQ`), `left` всегда идёт раньше `right`, поэтому равные ключи сохраняют
    исходный порядок индексов идентично для `Sequential`, `Workers 1/2/4/8`,
    `List.sort_by` и `Parallel.sort_by_reference`.
  - **Чистота компаратора и fallback:** компаратор имеет тип
    `(a -> a -> Ordering)^{}`, разрешая захват неизменяемых таблиц приоритетов
    и отклоняя `IO`/`State`/`Async` и изменяемые либо `Owned`-захваты
    (`FLICK-E001`, `FLICK-G001`, `FLICK-T108`, `FLICK-T122`). Однопоточный
    режим (`Sequential` / `Workers 1`) и короткие входы используют ту же
    стабильную схему слияния с идентичным результатом; многопоточное выполнение
    на `flick/go` проверено без гонок через `go run -race` для `Workers 1/2/4/8`
    в `flick/tests/parallel_sort.rs`.

## Где хранить состояние

Берите первую подходящую строку. Каждая следующая открывает состояние
большему объёму кода и обещает о нём меньше.

| Состояние | Что использовать | Что отклоняется |
| - | - | - |
| Живёт в одном вызове: счётчик, накопитель | Запись или `let mut` в `mut { … }` ([локальное хранилище](../regions/#локальная-изменяемая-память)) | Замыкание или результат, который его удерживает: `FLICK-G002` |
| Буфер, который заполняют в одном вызове | `Local.Array` ([локальные массивы](../regions/#локальные-массивы)) | То же |
| Общее для кода одного файбера | Запись с полями `mut` или `MutableArray` | Захват в другом файбере: `FLICK-T120` |
| Используется кем-то одним и переходит между этапами или файберами | [`Owned r`](#передача-исключительного-хранилища-owned) или `OwnedArray` | Использование после перемещения: `FLICK-T106` |
| Число или флаг, который файберы обновляют вместе | [Поле `atomic`](#атомарные-поля-записей) | `field = field + 1`: `FLICK-T069` |
| Число, которое вместе обновляют воркеры JavaScript | [`Js.Shared`](../ffi/#ячейки-общие-для-воркеров) | Поле `atomic`: у другого воркера его нет |
| Неизменяемое значение, которое файберы заменяют целиком | [`AtomicRef`](#версионированная-публикация-снимков-atomicref) | Изменяемое содержимое: `FLICK-T122` |
| Вход для независимых вычислений | [`Parallel`](#детерминированные-параллельные-коллекции-parallel) или `OwnedArray.parallel_chunks` | Обратный вызов, который захватывает изменяемое состояние: `FLICK-G001` |
| Ячейка с существующим контрактом `Ref` | `Ref` | Захват в другом файбере: `FLICK-T120` |

`tests/run/stdlib/storage_choice.fl` использует эти места в одной программе и
печатает одинаковые строки на JS, Go и VM. В туре запускается
[та же программа](../../tour/storage/).

### Что работает на каждой цели

| | JS | Go | VM | Прямой Wasm |
| - | - | - | - | - |
| `mut { … }`, `Local.Array` | да | да | да | да |
| Изменяемые записи, `MutableArray` | да | да | да | нет: `FLICK-P012` или `FLICK-P013` |
| `Owned`, `OwnedArray` | да | да | да | нет: `FLICK-P012` или `FLICK-P013` |
| Поля `atomic`, `AtomicRef` | да | да | да | нет: `FLICK-P012` или `FLICK-P013` |
| Работа `Workers n` идёт одновременно | нет: файберы чередуются | да: горутины | нет: файберы чередуются | |
| `OwnedArray.split_at` и `join` не копируют элементы | да | да | да | |
| `freeze_unique` и `thaw_unique` не копируют элементы | да | да | да | |
| `share` и `freeze_zero_copy` | да | нет: у списка типизированные элементы | нет: список — другой объект | нет |
| Ячейки `Int`, общие для воркеров, в `Js.Shared` | да, если хост разделяет память | нет: модуля `Js` нет | нет: модуля `Js` нет | нет: модуля `Js` нет |
| Прогресс без блокировок | `Js.Shared`; остальное кооперативно | скаляры; `AtomicRef.load` | нет: кооперативный | |

Первые четыре строки говорят, что программа даёт тот же результат, а не что
она работает параллельно, делит память или продвигается без блокировок. Об
этом говорят остальные строки. Каждая операция есть в
[таблице прогресса](#гарантии-прогресса-по-операциям-и-профилям-atomicprogress). Таблица описывает компилятор этой версии
документации; о запущенной программе отвечает `Atomic.Progress`.

Пока недоступны: хеш-таблицы, очереди и построители на локальном хранилище и
вынос графа из арены. Блок `mut` всегда пишут явно: компилятор предлагает его
как исправление (`FLICK-E001`), но сам не добавляет. Копия `{ ...r; field = value }` изменяемой
записи создаёт новую запись; вложенные изменяемые значения остаются общими.

## Контракты владения для FFI

Каждое объявление `foreign`, затрагивающее заимствованное хранилище (`Local`),
записи хранилища или недублируемый тип (`linear`, `affine`, `Owned` или `Once`),
обязано явно описать владение и удержание:

- Обычные записи пересекают недоверенные внешние привязки как глубокие копии;
  необёрнутые записи с `mut`- или `atomic`-полями не допускаются на внешней
  границе FFI (`FLICK-F002`).
- Заимствованные параметры `Local s r` требуют `retention call` и (для внешних
  источников) `reviewed "<fingerprint>"`; `retention owner`, `owned <index>`,
  приостанавливающиеся `Async`-вызовы и возврат `Local` отклоняются
  (`FLICK-F002`). По живой ссылке `Local s r` передаётся только при объявлении
  `mut s`; заимствования только для чтения без `mut s` копируются на границе.
- `Range u a` и `Writer u a` одалживают элементы на месте функции, у которой в
  строке только `mut u` и есть `retention call` и `reviewed "<fingerprint>"`.
  Ни в другом параметре, ни в результате региона быть не может (`FLICK-F001`);
  см. [элементы на месте](../ffi/#изменяемость-заимствование-и-удержание-хранилища-на-границе).
- Каждый недублируемый параметр должен иметь `owned <index>` (вызываемый код
  потребляет его) либо `retention call` (только синхронное заимствование;
  `Async` запрещён для заимствованного `Owned`) (`FLICK-F002`).
- Аргумент, который заимствует `retention call`, остаётся у вызывающего. Прямой
  вызов со всеми аргументами заимствует локальное значение по имени: до возврата
  из вызова его нельзя использовать (`FLICK-T119`), а после возврата оно снова
  живо, поэтому `linear`-значение всё равно нужно потребить (`FLICK-T107`).
  Временное значение потребить уже некому, как и аргумент функции,
  использованной как значение или применённой к части аргументов; для
  `linear`-значения там будет `FLICK-T107`. Аргумент типа `Once` потребляется
  в любом случае.
- Хост, который потребляет значение, хранит его или возвращает, принимает его
  через `owned <index>`. Функция Go, которая так берёт `Lease` слота байтов,
  [сама возвращает слот](../ffi/#байты-на-месте), а функция JavaScript, которая
  берёт [`Js.Buffer`](../ffi/#байты-в-javascript), оставляет его память себе. Так
  же замена `@native` принимает каждый `linear`-параметр: функция, которую она
  заменяет, их потребляет (`FLICK-F002`).
- `retention owner` для недублируемого параметра требует `owned <index>`
  (`FLICK-F002`).
- Прямые внешние привязки без `effect` отклоняют приостанавливающиеся
  `Async`-колбэки (используйте `Js.promise_callback` или `foreign effect`) и
  `retention owner` для колбэков с `mut s` (`FLICK-F002`).
- Константа `foreign pure` не может иметь недублируемый тип, а
  `foreign pure`-функция не может создавать изменяемое хранилище `Owned`
  (`FLICK-F001`); используйте `foreign effect` (`->{}`).
- Внешние (не `"flick:*"`) объявления с заимствованным или недублируемым
  хранилищем требуют аннотацию аудита `reviewed "<fingerprint>"` (`FLICK-F002`).
  Неаннотированные непрозрачные внешние дескрипторы никогда не получают
  выведенные возможности `DeepImmutable`, `Share` или `Send` (`FLICK-T122`,
  `FLICK-T121`, `FLICK-T120`).

## Пошаговый переход с `Ref`

`Ref` по-прежнему поддерживается, и переносить ничего не обязательно. Смысл его
операций не меняется: `Ref.same` сравнивает ячейки, а не содержимое;
`Ref.compare_and_set` сравнивает содержимое через его экземпляр `Eq`;
`Ref.modify` вызывает колбэк один раз. Переносите по одной ячейке, когда другое
хранилище точнее описывает, как она используется:

| Использование `Ref` | На что перейти | Условие | Что меняется |
| - | - | - | - |
| Ячейка не покидает одну функцию: накопитель, счётчик цикла | Запись `Local` в блоке `mut s { … }` | После блока ячейку не удерживают ни замыкание, ни задача, ни результат | `State` уходит из типа функции |
| Ячейкой в каждый момент пользуется кто-то один, её передают от этапа к этапу | Запись `Owned`, которую каждый этап принимает и возвращает | После передачи никто не читает второй дескриптор; из полей не достижимы `Ref`, изменяемая запись или `Local` (`FLICK-T117`) | Использование старого дескриптора — `FLICK-T106`; владельца можно передать другому файберу, если содержимое `Send` |
| Значение заменяют целиком, а читатели сохраняют прочитанную версию | `AtomicRef` | Содержимое `DeepImmutable` | `AtomicRef.load` возвращает `Snapshot`; обмен сравнивает публикации, а не значения |
| Все псевдонимы ячейки должны видеть каждую запись в пределах одного файбера | Оставить `Ref` | | |

```flick
import AtomicRef
import Ref

type alias Counter = { mut count : Int }

// before: a shared cell
sum_ref : List Int ->{State} Int
let sum_ref xs =
  let total = Ref.make 0
  for x <- xs do Ref.update total (+ x)
  Ref.get total

// confined: the cell never leaves the block, so the function is pure
sum_confined : List Int -> Int
let sum_confined xs = mut s {
  let total : Local s Counter = { count = 0 }
  for x <- xs do total.count = total.count + x
  total.count
}

// owner transfer: each stage takes the counter and gives it back
bump_owned : Owned Counter ->{State} Owned Counter
let bump_owned counter =
  counter.count = counter.count + 1
  counter

// snapshot: a reader keeps the pair it loaded while a writer replaces it
kept_snapshot : Unit ->{State} ((Int, Int), (Int, Int))
let kept_snapshot () =
  let cell = AtomicRef.make (1, 1)
  let kept = AtomicRef.load cell
  AtomicRef.store (2, 2) cell
  (AtomicRef.value kept, AtomicRef.get cell)
```

Второй дескриптор исключает передачу владельца:

```flick fail T106
# type alias Counter = { mut count : Int }
# bump_owned : Owned Counter ->{State} Owned Counter
# let bump_owned counter =
#   counter.count = counter.count + 1
#   counter
two_handles : Owned Counter ->{State} Int
let two_handles counter =
  let bumped = bump_owned counter
  bumped.count + counter.count
```

Для части свойств `Ref` механической замены нет. Такие места перепишите вручную
или оставьте в них `Ref`:

| `Ref` | Почему замена не механическая |
| - | - |
| `Ref.compare_and_set cell expected next` | Обмен проходит, если содержимое равно `expected` по `Eq`, даже когда `expected` построено отдельно или между чтением и обменом в ячейку писали. `AtomicRef.compare_and_set` принимает `Snapshot` и отказывает после любой публикации, в том числе равного значения. Если у вызывающего есть только значение, передать ему нечего. |
| `Ref.modify cell f` | `f` выполняется один раз и может захватить `Ref`. `AtomicRef.modify_retry` повторяет `f` после каждого конфликта и принимает только колбэк без захвата изменяемых и одноразовых значений. `AtomicRef.try_modify` выполняет его не более одного раза, но вызывающий должен обработать `Conflict`. |
| `Ref.same a b` | Для записей `Local` и `Owned` такой проверки нет. `AtomicRef.same_publication` сравнивает снимки, поэтому для двух публикаций одной ячейки даёт `false`. |
| Содержимое с функцией, `Ref` или изменяемой записью | Оно не `DeepImmutable`, и `AtomicRef` его отклоняет (`FLICK-T122`). |

Эти сравнения выполняют `tests/run/runtime/ref_legacy.fl` и `ref_migration.fl`
на JS, Go, VM и эталонной модели. `ref_callback_calls.fl` считает вызовы колбэка
на JS и Go, потому что счётчик — функция хоста.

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
