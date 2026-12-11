---
title: "FLICK-P022"
---

`[sql] dialect` in `flick.toml` names a SQL dialect Flick knows but does not
check yet: `mysql`, `clickhouse` or `oracle`. `postgresql`, the default, and
`sqlite` are supported.

```toml
[sql]
dialect = "postgresql"
```
