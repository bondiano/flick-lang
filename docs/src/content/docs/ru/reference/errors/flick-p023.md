---
title: "FLICK-P023"
source_hash: "5c796ad643c535e5"
---

`[sql] dialect` в `flick.toml` не является названием диалекта SQL. Названиями являются `postgresql`, `mysql`, `sqlite`, `clickhouse` и `oracle`; в настоящее время поддерживаются `postgresql` и `sqlite`.

```toml
[sql]
dialect = "postgresql"
```
