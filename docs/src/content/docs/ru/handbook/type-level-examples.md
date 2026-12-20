---
title: "Примеры вычислений на уровне типов"
source_hash: 18b903b20e80af50
---

Эти проекты вычисляют типы через `type let` во время проверки программы.
Каждый результат — сигнатура или доказательство в своём проекте, а README
этого проекта его объясняет. Начните с
[`type-level-basics`](https://github.com/bondiano/flick-lang/tree/main/examples/type-level-basics): там таблицы истинности,
частичное применение, доказательство и вектор, длина которого записана в
типе.

## Как запустить

Запускайте команды в клоне репозитория с закреплёнными версиями Rust,
Node.js и pnpm (см. README репозитория):

```sh
pnpm install --frozen-lockfile
cargo build -p flick

./target/debug/flick check --project examples/<project>
./target/debug/flick prove --project examples/<project>
./target/debug/flick test --project examples/<project> --seed 7
./target/debug/flick run --project examples/<project>
```

`prove` нужен проектам с каталогом `proofs`, а `test` — проекту с
каталогом `test`. `run` выводит то же, что записано в `expected.stdout`
проекта. CI запускает те же команды для каждого проекта через рецепт
`just type-level-examples`, а сводка задачи показывает результат каждой из
них.

## Проекты

| Проект | Что показывает | Команды |
| - | - | - |
| [`type-level-basics`](https://github.com/bondiano/flick-lang/tree/main/examples/type-level-basics) | таблицы истинности, `If`, `List.Map (Add 10)`, `Compose`; `SNat`, `Vec` и `replicate`; одно замкнутое доказательство | check, prove, run |
| [`type-literals`](https://github.com/bondiano/flick-lang/tree/main/examples/type-literals) | числа и символы на уровне типов | check, run |
| [`type-recursion`](https://github.com/bondiano/flick-lang/tree/main/examples/type-recursion) | `type let rec` над списками, символами и координатами | check, run |
| [`type-library`](https://github.com/bondiano/flick-lang/tree/main/examples/type-library) | логика, списки, сетки, множества и разбор текста из базовой библиотеки | check, run |
| [`row-policies`](https://github.com/bondiano/flick-lang/tree/main/examples/row-policies) | строки эффектов, вычисленные через `type let` | check, run |
| [`type-level-sonar`](https://github.com/bondiano/flick-lang/tree/main/examples/type-level-sonar) | Sonar Sweep: разбор из символа, оба ответа доказаны | check, prove, run |
| [`type-level-records`](https://github.com/bondiano/flick-lang/tree/main/examples/type-level-records) | строки SQL по `Sql.Nullability`, DTO, патч, вторая версия и `PublicJobs` с обработчиком, который заменяет `Missing` и оставляет `Timeout` | check, prove, test, run |
| [`advent-of-typescript-2023`](https://github.com/bondiano/flick-lang/tree/main/examples/advent-of-typescript-2023) | все 23 дня Advent of TypeScript 2023 | check, prove, run |

## Что что проверяет

- **Проверяемые примеры.** Каждая сигнатура верна только для значения,
  которое вычисляет компилятор. `flick check` падает ровно на изменённой
  строке, клетке, фазе или вердикте. CLI-тесты намеренно меняют часть из
  них и ожидают именно этой ошибки.
- **Доказательства.** `flick prove` заново вычисляет в ядре доказательств
  обе стороны каждого `same_type … = refl`: оба ответа Sonar, типы записей,
  два вердикта судоку и замкнутое доказательство из базового примера.
- **Тесты во время выполнения.** `flick test` проверяет задачи из
  `type-level-records` на всех трёх ветках: успешная загрузка даёт `42`,
  отсутствующая — `0`, а таймаут завершается ошибкой `Timeout`. Команда
  `run` для каждого проекта должна выводить то, что записано в его
  `expected.stdout`, на JavaScript и на Go.
- **Отрицательные фикстуры.** Набор тестов на ошибки компиляции фиксирует
  код, который компилятор должен отвергать:
  - `tests/check/fail/types/type_level_records.fl`: патч без поля и
    тождественный обработчик;
  - `tests/check/fail/types/advent.fl`: ошибки кинда из дней 5 и 19.

## Advent of TypeScript по дням

Каждому дню соответствует модуль, где ожидаемые ответы записаны
сигнатурами, рядом со ссылкой на исходную задачу. В четвёртом столбце
указано, что меняется при переводе, а в последнем — какое правило
добавляет пример там, где задача его не оговаривает.

| День | Модуль | Задача | Перевод | Добавленное правило |
| - | - | - | - | - |
| 1 | [`Advent.Day01`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day01.fl) | [day-1.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-1.ts) | объединение литералов как список | — |
| 2 | [`Advent.Day02`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day02.fl) | [day-2.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-2.ts) | `keyof typeof` как `Row.Labels` | пары «метка — значение» сохраняют порядок записи |
| 3 | [`Advent.Day03`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day03.fl) | [day-3.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-3.ts) | литеральные типы полей как `Named`; `from` становится `sender` | — |
| 4 | [`Advent.Day04`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day04.fl) | [day-4.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-4.ts) | отображённый тип как `Row.MapTypes` | — |
| 5 | [`Advent.Day05`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day05.fl) | [day-5.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-5.ts) | смешанный кортеж как размеченная сумма | `@ts-expect-error` становится ошибкой кинда |
| 6 | [`Advent.Day06`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day06.fl) | [day-6.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-6.ts) | фильтр объединения, каждый элемент один раз; `Function` как тег | — |
| 7 | [`Advent.Day07`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day07.fl) | [day-7.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-7.ts) | переименование ключей как `Row.RenameKeys` | — |
| 8 | [`Advent.Day08`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day08.fl) | [day-8.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-8.ts) | `Omit` с шаблоном как `Row.FilterKeys` | — |
| 9 | [`Advent.Day09`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day09.fl) | [day-9.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-9.ts) | шаблонный литерал читается посимвольно | — |
| 10 | [`Advent.Day10`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day10.fl) | [day-10.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-10.ts) | суффикс после пробела | перед пробелом может ничего не быть |
| 11 | [`Advent.Day11`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day11.fl) | [day-11.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-11.ts) | глубокий `readonly` — это сам тип | — |
| 12 | [`Advent.Day12`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day12.fl) | [day-12.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-12.ts) | `never` как `None` | — |
| 13 | [`Advent.Day13`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day13.fl) | [day-13.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-13.ts) | числовое объединение как список | — |
| 14 | [`Advent.Day14`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day14.fl) | [day-14.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-14.ts) | разбиение строки, в порядке записи | — |
| 15 | [`Advent.Day15`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day15.fl) | [day-15.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-15.ts) | объединение количеств как список коробок | — |
| 16 | [`Advent.Day16`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day16.fl) | [day-16.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-16.ts) | поиск в сетке | лес без Санты даёт `None` |
| 17 | [`Advent.Day17`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day17.fl) | [day-17.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-17.ts) | эмодзи и ответы строчными буквами как кинды | — |
| 18 | [`Advent.Day18`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day18.fl) | [day-18.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-18.ts) | подсчёт в исходном мешке из 90 игрушек | — |
| 19 | [`Advent.Day19`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day19.fl) | [day-19.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-19.ts) | цикл игрушек по количествам | количество 0 пропускает игрушку; список символов — ошибка кинда |
| 20 | [`Advent.Day20`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day20.fl) | [day-20.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-20.ts) | баннер шрифтом, переданным как аргумент | нет глифа — `Err`; последний перевод строки добавляет строку |
| 21 | [`Advent.Day21`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day21.fl) | [day-21.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-21.ts) | один `Step` для крестиков-ноликов | победа раньше ничьей; отклонённые и поздние ходы ничего не меняют |
| 22 | [`Advent.Day22`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day22.fl) | [day-22.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-22.ts) | судоку по 27 группам | все 27 групп двух досок; доказано `Validate LatinSquare ~ No` |
| 23 | [`Advent.Day23`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day23.fl) | [day-23.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-23.ts) | один `Step` для Connect Four | все 69 линий, обе диагонали; победа раньше ничьей |
