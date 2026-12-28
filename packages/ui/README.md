# Portable UI

This package distributes the MVU implementation from
[flick-ui](https://github.com/bondiano/flick-ui/tree/1c3b4d8f4560c84421610f627f853841ab10d043/packages).
The files marked as vendored in the root `.gitattributes` are byte-for-byte copies
of the corresponding paths under the upstream packages. Keep fixes and portable
tests upstream, then refresh those files together. The browser bridge, plugin
entry points and package metadata are maintained in this repository.

See the [guide](../../docs/src/content/docs/reference/ui.md),
[forms](../../docs/src/content/docs/reference/form.md) and
[routing](../../docs/src/content/docs/reference/route.md).
