---
title: Независимые выпуски клиента и сервера
description: Эволюция типизированного HTTP API на Flick без синхронных выкаток, заявленный порог отката и работа открытых вкладок браузера при обновлениях и откатах.
source_hash: d4626d26c78d67af
---

Вкладка браузера может оставаться открытой часами или днями, переживая несколько
выкаток. Никогда не считайте, что старые вкладки исчезли в момент публикации
нового бандла: при любом обновлении и при любом откате в живом трафике
одновременно работают сборки клиента и сервера из разных версий.

В этой главе описаны контракт независимых выпусков, порядок миграции, заявленный
порог отката, условие снятия старого формата и воспроизводимые доказательства CI
на примере [`examples/conduit`](https://github.com/bondiano/flick-lang/tree/main/examples/conduit)
(сервер `HttpApi` на Go и браузерное SPA, разделяющие один типизированный
контракт Flick). Об объявлении эндпоинтов и строгом экспорте OpenAPI 3.1 см.
[Типизированные HTTP API](../../reference/http-api/) и [Схемы](../../reference/schema/).

## Почему несовместимое переименование нельзя выкатить ни в одном простом порядке

Производные JSON-кодеки Flick по умолчанию закрыты (`additionalProperties: false`
в экспортированном документе OpenAPI 3.1). Закрытый потребитель отклоняет **и**
отсутствующее обязательное поле, **и** неизвестное лишнее поле
(`<field>: an unknown key`).

Переименование ответа `GET /api/tags` из `{ tags : List String }` (`v1`) в
`{ items : List String }` (`v2-breaking`) ломает оба простых порядка выкатки:

| Порядок | Пара | Направление | Сбой |
| - | - | - | - |
| Сначала сервер | `(v1, v2-breaking)` | `old_client -> new_server` | Закрытая вкладка `v1` декодирует `{"items": [...]}` и падает (`items: an unknown key`, `tags: a missing key`). |
| Сначала клиент | `(v2-breaking, v1)` | `new_client -> old_server` | Клиент `v2-breaking` декодирует `{"tags": [...]}` и падает (`tags: an unknown key`, `items: a missing key`). |
| Двойная запись на том же маршруте | `(v1, v1-dual-write)` | `old_client -> new_server` | Закрытая вкладка `v1` декодирует `{"tags": [...], "items": [...]}` и всё равно падает (`items: an unknown key`). |

Двойная запись на `GET /api/tags` работает только если каждый уже развёрнутый
потребитель заранее включил `ignore_extra_fields`. Для закрытых клиентов `v1`
переход обязан идти через ограниченную аддитивную границу — например, отдельный
версионированный маршрут (`GET /api/v2/tags`).

## Ограниченный переходный контракт (`v2-bridge`)

На фазе расширения оставьте `GET /api/tags` (`TagsBody`) без каких-либо
изменений и добавьте рядом `GET /api/v2/tags` (`TagsV2Body`):

```flick
import HttpApi
import Codec

type alias TagsBody = { tags : List String }
  deriving Schema

type alias TagsV2Body = { items : List String }
  deriving Schema

tags : HttpApi.Endpoint "tags" (HttpApi.Request Unit Unit Unit Unit ->{r; none} TagsBody)
let tags =
  HttpApi.endpoint HttpApi.Get "/tags" (Record.label : Record.Label "tags")
    |> HttpApi.with_success 200 (Codec.json TagsBody.schema)

tags_v2 : HttpApi.Endpoint "tags_v2" (HttpApi.Request Unit Unit Unit Unit ->{r; none} TagsV2Body)
let tags_v2 =
  HttpApi.endpoint HttpApi.Get "/v2/tags" (Record.label : Record.Label "tags_v2")
    |> HttpApi.with_success 200 (Codec.json TagsV2Body.schema)
```

В Conduit модуль `Conduit/Api.fl` объединяет оба эндпоинта через
`deriving HttpApi`, а `Conduit/Server/Routes.fl` монтирует их под `/api`
(`HttpApi.Mount.under "/api"`): уже открытые вкладки `v1` продолжают вызывать
`GET /api/tags` и получать `{"tags": [...]}`, а вкладки `v2-client` вызывают
`GET /api/v2/tags` и получают `{"items": [...]}`.

## Матрица поддерживаемых сочетаний клиента и сервера

Каждый артефакт выпуска собирается изолированно из неизменённых исходников,
фиксируется в `manifest.json` по SHA-256 и проверяется перед запуском скриптом
`examples/conduit/compat/verify-manifest.mjs`.

| Сборка клиента | Сборка сервера | Проверяемое направление | Маршрут тегов и формат ответа | Статический вердикт `http-compat` | Результат в живых Chromium + Go | Поддерживается |
| - | - | - | - | - | - | - |
| `v1` | `v1` | базовый | `GET /api/tags` -> `{"tags": [...]}` | `compatible` | `200`, теги отображаются | Да (базовая версия) |
| `v2-breaking` | `v2-breaking` | синхронный | `GET /api/tags` -> `{"items": [...]}` | `compatible` | `200`, теги отображаются | Нет (требует синхронного релиза) |
| `v1` | `v2-breaking` | `old_client -> new_server` | `GET /api/tags` -> `{"items": [...]}` | `breaking` | `200`, ошибка закрытого декодера | Нет (заблокировано) |
| `v2-breaking` | `v1` | `new_client -> old_server` | `GET /api/tags` -> `{"tags": [...]}` | `breaking` | `200`, ошибка закрытого декодера | Нет (заблокировано) |
| `v1` | `v2-bridge` | `old_client -> new_server` | `GET /api/tags` -> `{"tags": [...]}` | `compatible` | `200`, открытая вкладка `v1` работает без перезагрузки | Да (фаза расширения) |
| `v1` | `v2.1-bridge` | `old_client -> new_server` | `GET /api/tags` -> `{"tags": [...]}` | `compatible` | `200`, открытая вкладка `v1` работает без перезагрузки | Да (окно моста) |
| `v2-client` | `v2-bridge` | `new_client -> old_server` | `GET /api/v2/tags` -> `{"items": [...]}` | `compatible` | `200`, `v2-client` работает (порог отката) | Да (заявленный порог отката) |
| `v2-client` | `v2.1-bridge` | прямое обновление | `GET /api/v2/tags` -> `{"items": [...]}` | `compatible` | `200`, `v2-client` отображает `items` | Да (текущий выпуск) |
| `v2-client` | `v1` | откат ниже порога | `GET /api/v2/tags` -> `404` | `breaking` (`api-path-removed-without-deprecation`) | `404`, загрузка тегов падает | Нет (ниже порога отката) |

## Порядок выпуска и заявленный порог отката

Выкатывайте изменение схемы строго в четыре фазы:

1. **Базовая версия (`v1`).** И клиент, и сервер работают по контракту
   `GET /api/tags -> { tags }`.
2. **Расширение сервера (`v2-bridge`).** Сначала выкатите `server-v2-bridge`,
   оставив статические файлы клиента на `v1`. Уже открытые вкладки `v1`
   продолжают обращаться к `server-v2-bridge` без перезагрузки страницы.
3. **Переключение клиента (`v2-client`) и следующие выпуски сервера (`v2.1-bridge`).**
   Выкатите `v2-client`, чтобы новые вкладки вызывали `GET /api/v2/tags -> { items }`.
   Уже открытые вкладки `v1` продолжают вызывать `GET /api/tags -> { tags }` на
   `v2-bridge` и `v2.1-bridge`.
4. **Объявление устаревшим и удаление (`/api/tags`).** Удаляйте `GET /api/tags`
   только после выполнения условий снятия ниже.

### Заявленный порог отката: `v2-bridge`

Как только `v2-client` начал отдаваться пользователям, **`v2-bridge` становится
жёстким порогом отката сервера**:

- Откат сервера с `v2.1-bridge` на `v2-bridge` сохраняет работоспособность **обеих**
  групп клиентов — и вкладок `v2-client` (`GET /api/v2/tags`), и оставшихся
  открытых вкладок `v1` (`GET /api/tags`) — без перезагрузки любой из них.
- Откат сервера ниже `v2-bridge` на `v1` при наличии живых вкладок `v2-client`
  немедленно ломает `v2-client` ответом HTTP `404` на `GET /api/v2/tags`
  (`api-path-removed-without-deprecation`).
- Если авария всё же требует отката до `server-v1`, сначала откатите фронтенд
  на `v1` и дождитесь полного ухода всех вкладок `v2-client`, прежде чем
  переключать API-трафик на `server-v1`.

## Когда допустимо снять старый формат (`GET /api/tags`)

Никогда не снимайте старый маршрут по короткому таймеру и сразу после выкатки
нового фронтенда: закреплённые, фоновые и усыплённые вкладки браузера
продолжают исполнять ранее загруженный JavaScript-бандл до перезагрузки или
закрытия.

Снимать `GET /api/tags` допустимо только при выполнении **всех** условий:

1. Активным фронтендом служит `v2-client`, а статические артефакты `v1` больше
   не отдаются новым загрузкам (включая кэши CDN).
2. Журналы доступа или метрики сервера фиксируют **ноль** запросов к
   `GET /api/tags` непрерывно на интервале, превышающем максимальное время жизни
   вкладки/сессии плюс максимальный TTL кэшей CDN и браузера.
3. Старый эндпоинт сначала помечен устаревшим в контракте OpenAPI через
   `HttpApi.deprecate`, а кандидат на удаление проверен через
   `tools/http-compat` относительно живого клиентского контракта (`v2-client`):

```flick
# import HttpApi
# import Codec
# type alias TagsBody = { tags : List String }
#   deriving Schema
#
legacy_tags : HttpApi.Endpoint "tags" (HttpApi.Request Unit Unit Unit Unit ->{r; none} TagsBody)
let legacy_tags =
  HttpApi.endpoint HttpApi.Get "/tags" (Record.label : Record.Label "tags")
    |> HttpApi.with_success 200 (Codec.json TagsBody.schema)
    |> HttpApi.deprecate
```

## Сигналы немедленной остановки выкатки

Остановите выкатку немедленно, если сработал любой из контролей:

| Сигнал | Код выхода / проверка | Требуемое действие |
| - | - | - |
| `tools/http-compat` возвращает `verdict: "breaking"` в обязательном направлении | код `1` | Остановить выкатку. Проверить поля `direction`, `method`, `route`, `status`, `field`, `rule` и `minimalExchange` и перейти к ограниченной миграции «расширение — переключение — сжатие». |
| `tools/http-compat` возвращает `verdict: "unknown"` (`waived: false`) | код `2` | Остановить выкатку (fail-closed). Строгий экспорт отклонил непрозрачный/пользовательский кодек (`FLICK-D008`), обнаружил пустую схему `{}` либо исключение (`--waiver`) истекло или не совпало. Замените кодек на экспортируемую схему или оформите ограниченный по сроку `--waiver` с владельцем и рантайм-проверкой. |
| `verify-manifest.mjs` сообщает о несовпадении SHA-256, размера или лишнем файле | ненулевой | Остановить выкатку. Пересобрать изолированные неизменяемые артефакты заново; не запускайте проверки совместимости по изменённым или общим каталогам сборки. |
| Падение браузерной матрицы (`run-matrix.mjs`), живых сценариев миграции/отката (`run-migration.mjs`) или расхождение с вердиктом `http-compat` | ненулевой | Остановить выкатку. Разобрать сетевой обмен, ошибки закрытого декодера или трассу прокси до релиза. |
| Сработала проверка утечки секретов (`assertNoSecretLeak`) | ненулевой | Остановить задачу и отредактировать проблемное поле до сохранения или выгрузки артефактов. |

## Воспроизводимый запуск CI и хранимые доказательства

Полный набор проверок — двунаправленный анализ контрактов (`tools/http-compat`),
браузерно-серверная матрица из 4 пар и все четыре живых сценария миграции и
отката через reverse proxy на одном origin и изолированный PostgreSQL в Docker —
запускается одной командой:

```sh
CHROMIUM=$(which chromium) just conduit-compat
```

Если установлен Chromium, управляемый Playwright (`pnpm -C examples/conduit/client exec playwright install chromium`),
переменную `CHROMIUM` можно опустить:

```sh
just conduit-compat
```

Для быстрой проверки только контрактов при разработке (закреплённый
`oasdiff 1.38.0` и тесты реальных JS/Go декодеров Flick, без Docker и браузера):

```sh
just http-compat
```

Чтобы напрямую сравнить два экспортированных документа OpenAPI 3.1 или два
проекта Flick:

```sh
node tools/http-compat/cli.mjs check \
  --base path/to/released-openapi.json \
  --candidate path/to/candidate-openapi.json \
  --out target/http-compat-report.json
```

### Задача CI и хранение очищенных артефактов

Задача `conduit-compat`, подключённая в `.github/workflows/ci.yml`
(`.github/workflows/conduit-compat.yml`), устанавливает закреплённый
`oasdiff 1.38.0` (с проверкой SHA-256), запускает `just conduit-compat` и
загружает артефакт `conduit-compat-evidence` при каждом не отменённом прогоне:

- `examples/conduit/.compat-artifacts/evidence.json` — единый пакет
  доказательств выпуска: SHA-256 дайджесты неизменяемых артефактов, все
  двунаправленные отчёты `tools/http-compat` (включая заблокированные
  `v1 <-> v2-breaking`, двойную запись `{ tags, items }`, фазу расширения
  `v1 -> v2-bridge`, порог отката `v2-bridge <-> v2.1-bridge` и заблокированный
  откат ниже порога `v2-client -> v1`), сводка матрицы из 4 пар и трассы живой
  миграции и отката двух вкладок с подтверждением отсутствия перезагрузки.
- `examples/conduit/.compat-artifacts/matrix-report.json` — полная телеметрия
  браузерно-серверной матрицы для `GET /api/tags`, тел запросов и
  типизированных ошибок (`401`, `422`).
- `examples/conduit/.compat-artifacts/manifest.json` — опись SHA-256 каждого
  неизменяемого бинарного файла сервера, документа OpenAPI и бандла клиента.
- `examples/conduit/.compat-artifacts/http-compat/` — исходные JSON-отчёты
  `tools/http-compat/cli.mjs` с минимальными воспроизводящими обменами как для
  успешных, так и для заблокированных переходов.

Все сохраняемые файлы используют синтетические тестовые данные и проходят
обязательную очистку с отказом при утечке (`redactHeaders`, `redactPayload` и
`assertNoSecretLeak` в `examples/conduit/compat/common.mjs`): заголовки
`Authorization`, поля `token`, `password`, `JWT_SECRET`, cookies и строки вида
JWT заменяются на `[REDACTED]` до записи на диск, поэтому артефакты никогда не
содержат живых учётных данных или пользовательских данных.
