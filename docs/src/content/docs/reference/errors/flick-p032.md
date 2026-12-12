---
title: "FLICK-P032"
---

A dependency in `[dependencies]` does not name exactly one source, or
`[package]` has a version or a `flick` requirement that is not semver.
A dependency comes from a directory, a tag of a git repository, or a
tarball with its checksum. An official package, such as `std` or `http`, may
name only its release, three numbers without any source key; `prelude`, a
boolean, is a key of `std` alone:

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
