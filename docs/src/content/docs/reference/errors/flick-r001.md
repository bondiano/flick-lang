---
title: "FLICK-R001"
---

The module name follows the file path relative to the source or test root.
Drop `.fl` and replace each `/` with `.`. Each directory and the file name
must start with a capital letter.

When an editor sends `workspace/willRenameFiles` before moving a `.fl`
file within the same root, Flick can update the module declaration, imports
and qualified uses. Explicit aliases stay the same. If the destination
conflicts with an existing module or qualifier, choose another name.

```flick ignore
// src/App/Users.fl
module App.Users exposing (load_user)
```
