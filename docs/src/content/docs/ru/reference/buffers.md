---
title: "Буферы с заданной ёмкостью"
source_hash: "fd50d684d948cba5"
---

В типе `Buffer m n a` параметр `m` указывает, где хранятся данные, а `n : Nat`
задаёт ёмкость в элементах. Статическая ёмкость не гарантирует размещения
на стеке. `Buffer.from_list` принимает список длиной до `n` и инициализирует
начало буфера. `Buffer.exact` требует ровно `n` элементов. Обе функции
возвращают буфер с управляемой памятью.

```flick
import Buffer exposing (Buffer, Fin, Managed, Size)
import Buffer.Local as LocalBuffer

four : Size 4
let four = Buffer.double (Buffer.double Buffer.one)

read_at : Buffer m n a -> Fin n -> Option a
let read_at = (Buffer.read _2 _1)

sample : Size n -> Option Int
let sample bound =
  match (Buffer.from_list bound [10, 20, 30], Buffer.fin bound 1) with
  | (Some b, Some i) ->
    match Buffer.slice 1 2 b with
    | Ok view -> read_at view i
    | Err _ -> None
  | _ -> None

fixed : Option Int
let fixed = sample four

dynamic : Int -> Option (Option Int)
let dynamic = (Buffer.with_size _ sample)

built : Option (Buffer Managed 4 Int)
let built = LocalBuffer.build four 0 0 (fun b -> ignore (LocalBuffer.fill b 0 2 7))
```

Здесь `fixed` даёт `Some 30`. Срез разделяет память с исходным буфером
и сохраняет его ёмкость 4 и число инициализированных элементов 3.
Смещение равно 1, видимая длина равна 2. Индексы отсчитываются от начала
среза. Даже для вложенных срезов функция проверяет запрошенную длину
по остатку до сложения смещений.

Для недопустимого диапазона возвращается `Buffer.RangeError` с числами
из вызова:

| Ошибка | Причина |
| - | - |
| `NegativeRange { start; count }` | Одно из чисел меньше нуля. |
| `RangeOutOfBounds { start; count; length }` | Диапазон выходит за `length` элементов среза или мест в буфере. |
| `RangeLeavesGap { start; length }` | Запись начинается дальше первых `length` элементов, то есть инициализированных. |
| `RangesOverlap { shared }` | `shared` элементов входят и в источник, и в место назначения копии. |

`Buffer.fin` проверяет `0 <= i < n`, поэтому получить `Fin 0` невозможно.
Даже при импорте из другого модуля `Buffer.read` в профилях debug и release
пропускает проверку знака из `Buffer.at`. Проверка видимой длины остаётся.
Индекс 3 укладывается в ёмкость, но ни в исходном буфере, ни в срезе по нему
нет доступного элемента. Список также сохраняет свои проверки границ.

`Buffer.with_size` отклоняет отрицательное значение и передаёт функции
новый размер. Например, `dynamic 4` даёт `Some (Some 30)`, а `dynamic 2`
даёт `Some None`. Если результат `next` или `double` выходит за пределы
`Int`, то `Buffer.size` и функции создания буфера возвращают `None`.

Внутри `mut` вызов `LocalBuffer.make four 0 0` резервирует четыре места.
Читать пока нечего. Места — это
[локальный массив](../regions/#локальные-массивы), поэтому Go укладывает в них
числа и `Bool` плотно, как и релизная сборка для JS, если чисел 40 или больше
и каждое не длиннее четырёх байт. Для замены или добавления без пропусков используйте
`write` с индексом `Fin` или `set` с целым числом. Функции `fill` и `copy`
проверяют весь диапазон назначения до записи. При ошибке они возвращают ту же
`RangeError` и ничего не пишут. `copy` переносит только видимую часть
источника. `to_list` возвращает инициализированное начало отдельным списком,
`snapshot` делает то же для элементов, которые не могут измениться, а `clone`
даёт ещё один буфер
([что у них общего с источником](../ownership/#копирование-заморозка-и-разморозка-буферов)).
`build` ограничивает запись
регионом и возвращает новый буфер с управляемой памятью. В примере
`built` содержит две семёрки при ёмкости четыре.

## Диапазоны на месте

`Buffer.slice` даёт срез неизменяемого буфера. Срез можно хранить, и вместе
с ним в памяти остаётся весь исходный буфер. Изменяемая память вместо этого
одалживает диапазон обратному вызову:

| Функция | Что одалживает |
| - | - |
| `LocalBuffer.lend b start count body` | `Range` по инициализированным элементам |
| `Arena.lend b start count body` | `Range` |
| `BufferPool.lend slot start count body` | `Range` |
| `BufferPool.lend_writer slot start count body` | `Writer` |

Все они возвращают `Result RangeError`. Если диапазон недопустим, `body` не
вызывается. Одна функция над `Range` читает элементы любого владельца, в том
числе из другого модуля. Для записи одалживается только арендованный слот.

```flick
import Buffer exposing (Managed, RangeError(..))
import Buffer.Range as Range exposing (Range, Writer)
import BufferPool exposing (Lease)

sum : Range u Int ->{mut u} Int
let sum range =
  let go i total =
    match Range.get range i with
    | Some x -> go (i + 1) (total + x)
    | None -> total
  go 0 0

frame : Writer u Int ->{mut u} Result RangeError Int
let frame w =
  Range.split w 2 (fun header body ->
    Range.fill body 7
    ignore (Range.set header 0 1)
    sum (Range.view body)
  )

send : Lease t Managed 8 Int ->{State} Result RangeError (Result RangeError Int)
let send lease =
  let sent = BufferPool.borrow lease (BufferPool.lend_writer _ 0 8 frame)
  BufferPool.release lease
  sent
```

`Range.slice`, `get` и `to_list` читают. `Range.set`, `fill` и `write_from`
пишут через `Writer`, а `Range.view` даёт его прочитать. `Range.split`
одалживает две части `Writer` одному обратному вызову. `Range.read_into`
копирует между частями одного займа. Если у них есть общие элементы, функция
ничего не копирует и возвращает `RangesOverlap`.

Диапазон живёт до конца обратного вызова. Остальное отклоняет компилятор:

- диапазон, который покидает свой обратный вызов;
- `Writer`, пока одолжены его части, а также слот или буфер, пока одолжен их
  диапазон, под любым именем;
- повторный заём той же аренды (`FLICK-T135`).

Чтобы сохранить элементы, скопируйте их через `to_list`. Функция Go может читать
и писать байты любого диапазона [на месте](../ffi/#байты-на-месте), а функция
JavaScript — байты [целого `Js.Buffer`](../ffi/#байты-в-javascript).
Свидетельство `Aligned` относится к началу своего буфера, поэтому у диапазона
его нет.

## Двоичные форматы

`Memory.Layout` описывает байты сообщения независимо от того, как хост
размещает поля записи. Для каждого числа задаётся ширина, а для многобайтовых
чисел ещё и порядок байтов. `Align 2` добавляет нули до чётного смещения
от начала сообщения. `Pad 2` всегда добавляет два нулевых байта. Обе операции
задают формат данных и не гарантируют выравнивания физического адреса.

```flick
import Bytes
import Memory.Layout as Layout exposing (Endian(..), Field(..), Value(..))

fields : List Field
let fields = [U8, Align 2, U16 Little, U32 Big, Pad 2, U16 Big, U32 Little]

values : List Value
let values = [V8 171u8, V16 4660u16, V32 2147483903u32, V16 65535u16, V32 305419896u32]

golden : List Int
let golden = [171, 0, 52, 18, 128, 0, 0, 255, 0, 0, 255, 255, 120, 86, 52, 18]

matches_format : Bool
let matches_format =
  match Layout.layout fields with
  | None -> false
  | Some layout ->
    match Layout.encode layout values with
    | None -> false
    | Some bytes ->
      Layout.width layout == 16
        && Bytes.to_list bytes == golden
        && Layout.decode layout bytes == Some values
```

Пример сверяет каждый байт с эталонной последовательностью и проверяет
декодирование. Функция `layout` отклоняет отрицательную длину заполнения,
выравнивание, отличное от положительной степени двойки, и ширину за пределами
`Int`. Функция `encode` проверяет типы и число полей. Для `decode` требуется
ровно одно полное сообщение с нулями во всех промежутках.

## Размещение и доступ

`Memory.Placement` задаёт типы для внутренней и внешней оперативной памяти,
флеш-памяти только для чтения и линейной памяти Wasm. Место хранения относится
к диапазону данных. Дескриптор и объекты, на которые ссылаются элементы,
могут находиться в другом месте. Общая функция чтения подходит для любого
размещения. Функция для флеш-памяти может уточнить тип.

```flick
import Buffer exposing (Buffer, Fin)
import Memory.Placement exposing (ReadOnlyFlash)

read_at : Buffer m n a -> Fin n -> Option a
let read_at = (Buffer.read _2 _1)

flash_byte : Buffer ReadOnlyFlash n UInt8 -> Fin n -> Option UInt8
let flash_byte = read_at
```

Вызывающий код уже должен иметь буфер во флеш-памяти. Публичные конструкторы
Flick создают буферы в `Buffer.Managed`. Изменить размещение аннотацией типа
нельзя. У `Aligned boundary range` и `DmaCapable device direction range`
нет публичных конструкторов. При `ToDevice` устройство читает байты,
при `FromDevice` записывает их. Ёмкость, владение и право записи со стороны
процессора не дают устройству права доступа.

### Синхронный обмен на стороне хоста VM

Интерфейс встраивания на Rust в `flick_vm::embed::memory` проверяет реальные
срезы инициализированных байтов. За достоверность `Profile` отвечает хост.
Он проверяет размещение, право записи, допустимые устройства и направления
для всего диапазона. Хост обязан отклонять неизвестные и неоднородные
диапазоны, менять номер поколения при изменении условий и сохранять привязку
памяти до возврата из синхронного вызова. Последующее обращение к устаревшему
диапазону даёт ошибку `StaleProfile`.

```rust
use flick_vm::embed::memory::{self, Error, InternalRam, Profile, ReadOnlyFlash};

fn stage(
    host: &dyn Profile,
    flash: &[u8],
    ram: &mut [u8],
    send: impl FnOnce(&[u8]),
) -> Result<(), Error> {
    let source = memory::read::<ReadOnlyFlash>(host, flash)?;
    let packet = source.slice(0, 16)?;
    let target = packet.copy_into::<InternalRam>(ram)?;
    target.send::<4, _>("display", send)
}
```

Здесь вызывающий код предоставляет ровно 16 доступных для записи байтов
во внутренней памяти. Метод `copy_into` проверяет размер и назначение
до записи и возвращает новый диапазон. Затем `send` проверяет кратность
начального адреса четырём и разрешение передавать этот диапазон устройству
`display`. При отказе функция отправки не вызывается. Явное копирование
к этому моменту уже выполнено. Прямая передача не создаёт скрытую копию.

Методы `slice` и `slice_mut` проверяют границы и новый диапазон. Смещение
может нарушить выравнивание, а меньший диапазон может иметь другие права.
Для `receive` нужен исключительный доступ на запись. Для `ReadOnlyFlash`
интерфейс записи недоступен. За эти проверки отвечает хост VM.
Код Flick не получает адреса или свидетельства о свойствах оборудования.

## Буферы на стеке хоста и ограниченные буферы кадра

`Buffer.Stack` запрашивает физическое размещение на стеке задачи хоста
(`Memory.Placement.HostStack`, возможность `memory.host-stack`) с константным
скалярным типом `Arena.Element`, выравниванием по степени двойки (от ширины
элемента до 4096 байт), статической ёмкостью `Nat`, ограниченным временем жизни
и доказанным бюджетом в байтах с учётом данных, выравнивания, вложенных
локальных вызовов и 4096 байт запаса на очистку (64 КиБ по умолчанию, 16 КиБ
внутри конкурентных файберов). Динамические размеры (`Buffer.with_size`),
рекурсия, утечки через возврат, замыкания, внешние вызовы, `Transfer`,
хвостовые вызовы или точки приостановки, а также неподдерживаемые цели
отклоняются с `FLICK-T150` без скрытого переноса в кучу.

`Buffer.Frame` задаёт отдельный переносимый контракт ограниченного буфера
кадра (`Memory.Placement.VmFrame`), который проверяет тот же бюджет в байтах и
4096 байт запаса на очистку до выделения, независимо от лимита глубины кадров
VM `max_stack_depth`. Он не заявляет физическое размещение на стеке хоста и не
совместим с типом `Buffer.Stack.StackBuffer`.

| Цель | `Buffer.Stack` (`HostStack`) | `Buffer.Frame` (`VmFrame`) и `Buffer` | Примечание |
| - | - | - | - |
| `flick/native` (`linux-x86_64`) | **Допущено** (`alloca [N x T], align A`, проверено в `-O0` и `-O2`) | **Допущено** | Проверены физический адрес стека, выравнивание, переиспользование в цикле и `@no_alloc` |
| `flick/native` (`linux-aarch64`) | **Допущено** (кросс-кодогенерация `alloca [N x T], align A`) | **Допущено** | Проверен LLVM IR; для исполнения на целевой архитектуре нужен `aarch64-linux` |
| `flick/native` (`wasm32*`) | **Отклонено** (`FLICK-T150`) | **Допущено** | Линейный scratch Wasm не доказывает физическое размещение на стеке хоста |
| `flick/wasm` (прямой Wasm) | **Отклонено** (`FLICK-T150`) | **Допущено** | Линейный scratch Wasm не доказывает физическое размещение на стеке хоста |
| `flick/vm` (Reference и Engine) | **Отклонено** (`FLICK-T150`) | **Допущено** | Кадры VM и векторы кадров в куче отделены от `HostStack` |
| `flick/js` | **Отклонено** (`FLICK-T150`) | **Допущено** | Локальные связывания JS не гарантируют физический стек хоста |
| `flick/go` | **Отклонено** (`FLICK-T150`) | **Допущено** | Массивы Go и escape-анализ не гарантируют физический стек хоста |
