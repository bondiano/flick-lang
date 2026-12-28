# Portable UI

This package distributes the MVU implementation from
[flick-ui](https://github.com/bondiano/flick-ui/tree/a705a61d10a40c42df81fbd04c3b052f2f69156b/packages).
The files marked as vendored in the root `.gitattributes` are byte-for-byte copies
of the corresponding paths under the upstream packages. Keep fixes and portable
tests upstream, then refresh those files together. The browser bridge, plugin
entry points and package metadata are maintained in this repository.

See the [guide](../../docs/src/content/docs/reference/ui.md),
[forms](../../docs/src/content/docs/reference/form.md) and
[routing](../../docs/src/content/docs/reference/route.md).
