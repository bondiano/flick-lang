---
title: "FLICK-P032"
source_hash: "6011f1a583f9ffee"
---

Зависимость в `[dependencies]` не указывает ровно один источник, или
`[package]` имеет версию или требование `flick`, которое не соответствует semver.
Зависимость может быть из директории, тега git-репозитория или
архива с контрольной суммой. Официальный пакет, например `std` или `http`,
может назвать только свой выпуск — три числа без ключей источника;
логический ключ `prelude` есть только у `std`:

```toml
[package]
name = "ids"
version = "0.2.0"
flick = ">=0.1, <0.2"

[dependencies]
geo = { path = "../geo" }
std = { version = "0.3.0", prelude = false }
http = "0.3.0"
text = { url = "https://example.com/text-1.0.0.tgz", sha256 = "<64 hexadecimal digits>" }
```
