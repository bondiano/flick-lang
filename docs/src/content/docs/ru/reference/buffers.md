---
title: "Буферы с заданной ёмкостью"
source_hash: "a0b34d3faa6df614"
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

`Buffer.fin` проверяет `0 <= i < n`, поэтому получить `Fin 0` невозможно.
Даже при импорте из другого модуля `Buffer.read` в профилях debug и release
пропускает проверку знака из `Buffer.get`. Проверка видимой длины остаётся.
Индекс 3 укладывается в ёмкость, но ни в исходном буфере, ни в срезе по нему
нет доступного элемента. Список также сохраняет свои проверки границ.

`Buffer.with_size` отклоняет отрицательное значение и передаёт функции
новый размер. Например, `dynamic 4` даёт `Some (Some 30)`, а `dynamic 2`
даёт `Some None`. Если результат `next` или `double` выходит за пределы
`Int`, то `Buffer.size` и функции создания буфера возвращают `None`.

Внутри `mut` вызов `LocalBuffer.make four 0 0` резервирует четыре места.
Читать пока нечего. Для замены или добавления без пропусков используйте
`write` с индексом `Fin` или `set` с целым числом. Функции `fill` и `copy`
проверяют весь диапазон назначения до записи. При ошибке они возвращают ту же
`RangeError` и ничего не пишут. `copy` переносит только видимую часть
источника. `freeze` возвращает независимую поверхностную копию
инициализированного начала в виде списка. `build` ограничивает запись
регионом и возвращает новый буфер с управляемой памятью. В примере
`built` содержит две семёрки при ёмкости четыре.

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
