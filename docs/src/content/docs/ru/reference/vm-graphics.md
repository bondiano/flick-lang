---
title: "Графика и окна в ВМ"
source_hash: "f80c42ed792bf12e"
---

Нативная ВМ Flick предоставляет GPU-ресурсы, шейдеры WGSL, конвейеры рендеринга, чистую запись команд проходов рендеринга на Flick, нативные окна и ввод через модули [`Vm.Graphics`](../../api/vm.graphics/), [`Vm.Window`](../../api/vm.window/) и [`Vm.Input`](../../api/vm.input/) из `packages/vm-host`. Нативный бэкенд основан на `wgpu` 27 и `winit` 0.30.

## Запуск графических программ

Добавьте `vm-host` рядом со `std` в `[dependencies]` и укажите `target = "vm"` и `environment = "vm/native"` в `flick.toml`. [Пример с треугольником](https://github.com/bondiano/flick-lang/tree/main/examples/vm-triangle) запускается из исходников, как автономный образ `.fvm` или как переносимый исполняемый файл Quickbin (`--exe`).

```sh
# Interactive desktop window (Space toggles background, Escape or close button exits)
flick run --project examples/vm-triangle --runtime client

# Headless offscreen 64x64 render and pixel readback check (needs a GPU or software Vulkan adapter)
flick run --project examples/vm-triangle --runtime client -- --offscreen

# Standalone .fvm image
flick build --project examples/vm-triangle --target vm --runtime client --out-dir out
flick-vm run out/main.fvm -- --offscreen

# Standalone relocated Quickbin executable (client distribution)
cargo build -p flick-vm --bin flick-vm --no-default-features --features dist-client
FLICK_VM_BIN="$PWD/target/debug/flick-vm" \
  flick build --project examples/vm-triangle --target vm --runtime client --exe --out-dir dist
./dist/flick-main --offscreen
```

При локальной разработке можно не задавать `FLICK_VM_BIN` и использовать `--runtime dev`, если рядом с `flick` собран бинарник `flick-vm` с фичами по умолчанию (`dist-dev`).

## Матрица сервисов рантаймов

Рантайм ВМ выбирается флагом `--runtime` или полем `[target.vm] runtime` в `flick.toml`. ВМ проверяет необходимые сервисы до входа в `main` и отклоняет несовместимые программы или образы `.fvm` с ошибкой `FLICK-P012`.

| Рантайм | Фича Cargo | `graphics` | `window` | `input` | `http-listener` | `native-host` / `native-ffi` |
| - | - | - | - | - | - | - |
| `server` | `dist-server` | нет | нет | нет | да | да |
| `client` | `dist-client` | да | да | да | нет | да |
| `mobile` | `dist-mobile` | нет | нет | нет | нет | нет |
| `dev` | `dist-dev` | да | да | да | да | да |

- Графические модули ограничены атрибутом `@when "vm"`. Их импорт на таргетах JS и Go завершается с `FLICK-P064`.
- Запуск графического `.fvm` в `server`, `mobile` или в `dev` с `--runtime server` отклоняется до выполнения `main`.
- `flick-vm-wasm` (браузер и Node `wasm32`) не содержит нативных сервисов графики, окон и ввода.

## Разрешения песочницы

Права песочницы проверяются отдельно от набора сервисов рантайма:

| Возможность | Что разрешает |
| - | - |
| `graphics` | Устройство `Vm.Graphics`, буферы, текстуры, представления, семплеры, шейдеры, группы привязок, конвейеры, отправку команд, чтение буферов и текстур |
| `window` | `Vm.Window`: открытие и закрытие окна, формат поверхности, получение, показ и отказ от кадра |
| `input` | `Vm.Input`: опрос событий и `next` |

Флаг `--allow-capability graphics` не добавит отсутствующий сервис в `server` или `mobile`. Запрет возможности в `client` или `dev` останавливает запуск до входа в `main`:

```sh
flick run --project examples/vm-triangle --runtime client --deny-capability graphics
flick-vm run --deny window out/main.fvm
flick build --project examples/vm-triangle --target vm --runtime client --exe \
  --capabilities pure --allow-capability graphics --allow-capability window \
  --allow-capability input --allow-capability env --out-dir dist
```

(Возможность `env` указана выше, так как `examples/vm-triangle` читает `Platform.args ()` ради флага `--offscreen`.)

## Правила времени жизни ресурсов

Времена жизни графических объектов проверяются статически через `Scope` и строки захвата Flick и дополнительно валидируются хостом:

- **Устройство и GPU-объекты (`Scope`)**: `open_device`, `open_window`, `create_buffer`, `create_texture`, `create_texture_view`, `create_sampler`, `create_shader_module`, `create_bind_group_layout`, `create_pipeline_layout`, `create_bind_group` и `create_render_pipeline` регистрируют освобождение в текущей области `Scope` в порядке LIFO. Утечка ресурса за пределы области отклоняется при компиляции с `FLICK-G002`. Открывайте окно после устройства в той же области, чтобы окно закрывалось раньше освобождения устройства.
- **Заимствованный кадр (`Frame`)**: `Window.with_frame` передаёт в колбэк квантифицированный `Frame^{t}`, который нельзя вернуть или сохранить снаружи (`FLICK-T003` или `FLICK-T007`). Верните `Window.Present` для показа или `Window.Discard` для отмены. Ошибка или прерывание файбера отбрасывает кадр, не меняя отображаемое содержимое. Одновременно может быть открыт только один кадр и не более одного кадра в очереди показа.
- **Запись команд (`CommandEncoder`, `CommandBuffer`)**: `create_command_encoder`, `with_render_pass`, установка состояния, `draw`, `draw_indexed` и `finish` создают только обычные значения в куче Flick без обращений к нативному хосту. `CommandBuffer` несёт строку захвата всех упомянутых ресурсов и `Frame`, не может покинуть их область и принимается к отправке ровно один раз.
- **Атомарная отправка и удержание ресурсов**: `Graphics.submit` полностью проверяет пакет (принадлежность устройству, активность дескрипторов, флаги использования, выравнивание, форматы, размеры, границы viewport/scissor, состояние конвейера/буферов, дубликаты целей и эпоху окна) до любых изменений состояния и вызовов `wgpu`. При отказе частичная работа не отправляется, а `CommandBuffer` остаются неизрасходованными. Принятая отправка удерживает клонированные нативные дескрипторы `wgpu` до `on_submitted_work_done`, поэтому временные буферы из вложенного `scope` можно освобождать сразу после `submit` без ожидания каждого кадра.

## `TextureViewTarget` и `FrameTarget`

Цветовое вложение прохода рендеринга принимает значение `RenderTarget c`:

- `TextureViewTarget view` (или `Graphics.color_attachment`) рисует во внеэкранный `TextureView` непосредственно при вызове `submit`.
- `FrameTarget frame` (или `Graphics.frame_attachment`) нацеливает проход на оконный `Frame` из `Window.with_frame`. Проверенные проходы сохраняются в состоянии окна и кодируются в текстуру свопчейна строго в главном потоке цикла событий при перерисовке, поэтому пауза отладчика или приостановка файбера никогда не удерживает текстуру поверхности.
- `Graphics.target_attachment` принимает любой `RenderTarget t` и расширяет его строку захвата до `c + t`, позволяя одной функции рисования работать одинаково для внеэкранной текстуры и живого окна:

```flick
@when "vm"
module App.TriangleDoc exposing (Scene, draw_triangle, paint_window)

import Vm.Graphics as Graphics exposing (GraphicsError)
import Vm.Window as Window

type alias Scene (c : CaptureRow) = {
  device : Graphics.Device^c
  queue : Graphics.Queue^c
  pipeline : Graphics.RenderPipeline^c
  vertex_buffer : Graphics.Buffer^c
}

draw_triangle : Scene c -> Graphics.RenderTarget t -> Graphics.Color ->{IO; GraphicsError} Unit
let draw_triangle scene target clear_color =
  let encoder = Graphics.create_command_encoder scene.device
  Graphics.with_render_pass encoder {
    color_attachments = [
      Graphics.target_attachment target (Graphics.Clear clear_color) Graphics.Store,
    ]
    depth_stencil = None
  } (fun pass ->
    Graphics.set_pipeline pass scene.pipeline
    Graphics.set_vertex_buffer pass 0 scene.vertex_buffer Graphics.entire_buffer
    Graphics.draw pass (Graphics.draw_vertices 3)
  )
  let _ = Graphics.submit scene.queue [Graphics.finish encoder]
  ()

paint_window : Window.Window^{s} -> Scene c -> Graphics.Color ->{IO, Async; GraphicsError} Unit
let paint_window window scene color =
  Window.with_frame window (fun frame ->
    draw_triangle scene (Graphics.FrameTarget frame) color
    Window.Present
  )
```

### Устройство `examples/vm-triangle`

- `examples/vm-triangle/flick.toml` задаёт `target = "vm"`, `environment = "vm/native"` и зависимости `std` и `vm-host`.
- `examples/vm-triangle/src/App/Scene.fl` определяет вершинный и фрагментный шейдер WGSL (`triangle_wgsl`), упакованный буфер вершин (`triangle_vertices`), `create_scene` с параметром `TextureFormat`, общую функцию `draw_triangle` поверх `RenderTarget t` и `render_offscreen` (рисует в текстуру 64x64 формата `Rgba8Unorm` через `TextureViewTarget`, считывает пиксели и проверяет цвета внутри треугольника и фона).
- `examples/vm-triangle/src/App/Main.fl` вызывает `Scene.render_offscreen` при передаче `--offscreen`; иначе открывает устройство и окно, запрашивает `Window.surface_format`, один раз собирает конвейер под формат свопчейна, рисует через `Window.with_frame` + `FrameTarget` при запуске, на `Resized` (ненулевого размера), `Redraw` и по клавише `Space` (игнорируя автоповтор) и выходит по `Escape` или `CloseRequested`.

## Устранение неполадок

- **`FLICK-P012` (`does not provide service` или несовместимый рантайм)**: выберите `--runtime client` или `--runtime dev`. Для `--exe` укажите в `FLICK_VM_BIN` бинарник `flick-vm`, собранный с соответствующей фичей `dist-*` (проверьте через `flick-vm --runtime-info`).
- **`FLICK-P013` (не найден `flick-vm`)**: соберите `flick-vm` рядом с `flick` (или в `runtimes/<dist>/flick-vm`) либо задайте `FLICK_VM_BIN`.
- **`Graphics.Unavailable`**: не найден подходящий адаптер GPU или оконная система, либо хост работает в детерминированном режиме. На бездисплейном Linux установите `libvulkan1` и `mesa-vulkan-drivers` (Lavapipe) для внеэкранного рендеринга или укажите `lvp_icd.x86_64.json` в `VK_DRIVER_FILES`.
- **`Graphics.Invalid` при компиляции WGSL или отправке прохода**: диагностика шейдера сохраняет `label` и строку/столбец WGSL, не повреждая сессию устройства. Проверка прохода сверяет формат цвета конвейера с `Window.surface_format`, размеры буфера глубины с целью и границы viewport/scissor.
- **`Graphics.Timeout` или `Graphics.Outdated` при отрисовке**: штатная ситуация при сворачивании окна, ожидании показа предыдущего кадра или изменении размера во время записи. Пропустите кадр и перерисуйте по следующему `Resized` или `Redraw`.
- **Переполнение очереди ввода**: `Window.Config.queue_capacity` по умолчанию равен 256 (от 1 до 4096). Во время паузы отладчика сохраняются самые ранние события, `CloseRequested` имеет приоритет, а `Input.Overflow snapshot` восстанавливает список нажатых клавиш и кнопок.

## Переход с единого бинарника `flick-vm`

Раньше один бинарник `flick-vm` использовался и для серверов без дисплея, и для графических клиентов. Теперь наборы сервисов разделяются на этапе сборки:

1. Собирайте каждый вариант отдельной командой Cargo и размещайте в `runtimes/<dist>/flick-vm` рядом с `flick` (или передавайте путь в `FLICK_VM_BIN`):
   - Серверы HTTP без дисплея: `cargo build -p flick-vm --bin flick-vm --no-default-features --features dist-server`
   - Настольные графические приложения: `cargo build -p flick-vm --bin flick-vm --no-default-features --features dist-client`
   - Локальная разработка: `cargo build -p flick-vm --bin flick-vm` (`dist-dev`)
2. Задайте `runtime = "client"` (или `"server"`) в `[target.vm]` файла `flick.toml` либо передавайте `--runtime` командам `flick check`, `flick build` и `flick run`.
3. Проверяйте сборку, сервисы и хеши совместимости любого бинарника командой `flick-vm --runtime-info`. Подробности см. в разделе [Выбор рантайма](../vm/#выбор-рантайма).

## Требования к тестированию

| Набор тестов | Нужен дисплей? | Нужен GPU / программный Vulkan? | Команда |
| - | - | - | - |
| Проверки компилятора, понижения и областей | Нет | Нет | `cargo test -p flick-core --test compiler vm_graphics` |
| Тесты кадров и команд на записывающем хосте | Нет | Нет | `cargo test -p flick-vm --test graphics frame_target` |
| Модульные и живые внеэкранные тесты хоста | Нет | Lavapipe (`FLICK_TEST_GPU=1`) | `FLICK_TEST_GPU=1 cargo test -p flick-vm-host --features window --lib` |
| Живые внеэкранные тесты рендеринга и треугольника | Нет | Lavapipe (`FLICK_TEST_GPU=1`) | `FLICK_TEST_GPU=1 cargo test -p flick-vm --all-features --test graphics` |
| Регрессионный тест батчинга 10 000 спрайтов (симуляция) | Нет | Нет | `cargo test -p flick-vm --features "native-host,graphics,window" --test graphics sprites_bench` |
| Внеэкранный бенчмарк 10 000 спрайтов | Нет | Lavapipe или аппаратный GPU | `just bench-sprites` |
| CLI check/fmt/`.fvm`/Quickbin/отказ `server` | Нет | Опционально (`FLICK_TEST_GPU=1` обязателен для GPU) | `FLICK_TEST_GPU=1 cargo test -p flick --test cli vm_triangle` |
| Интерактивные настольные примеры с окном | Да (X11/Wayland/macOS/Windows) | Да (или Lavapipe) | `flick run --project examples/vm-triangle --runtime client` |
