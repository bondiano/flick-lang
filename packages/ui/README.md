# Portable UI

This package distributes the MVU implementation from
[flick-ui](https://github.com/bondiano/flick-ui/tree/9e8339b5e40953a1ebe685c51936822425d6e1ca/packages).
The files marked as vendored in the root `.gitattributes` are byte-for-byte copies
of the corresponding paths under the upstream packages. Keep fixes and portable
tests upstream, then refresh those files together. The browser bridge, plugin
entry points and package metadata are maintained in this repository.

See the [guide](../../docs/src/content/docs/reference/ui.md),
[forms](../../docs/src/content/docs/reference/form.md) and
[routing](../../docs/src/content/docs/reference/route.md).
