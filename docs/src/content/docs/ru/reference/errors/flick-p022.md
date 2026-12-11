---
title: "FLICK-P022"
source_hash: "280086c03807d61f"
---

`[sql] dialect` в `flick.toml` обозначает диалект SQL, известный Flick, но пока не проверяемый: `mysql`, `clickhouse` или `oracle`. Поддерживаются `postgresql`, используемый по умолчанию, и `sqlite`.

```toml
[sql]
dialect = "postgresql"
```
