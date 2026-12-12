---
title: "FLICK-F010"
---

`retention owner` says the JS code keeps an argument until the owner of a
region closes, so the compiler holds the declaration to `Fiber.Outlives` and
`Fiber.Provided`. Those classes belong to the language's `Fiber` module, which
every build has. Only a host that checks with a reduced set of built-in
modules, leaving `Fiber` out, lacks them and cannot check the declaration.

Check with the full set of built-in modules. A declaration whose JS code
keeps nothing past the call says `retention call` instead, which needs
neither class.
