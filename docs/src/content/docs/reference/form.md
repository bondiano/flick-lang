---
title: "Forms"
---

Use `deriving Schema, Form` on a record to generate the specification and its field keys. The draft keeps partial input as text until validation succeeds.

```flick
module App.Signup exposing (..)

import Form
import Ui.Form as F
import Ui.Core as Core
import Ui.Node as N

type alias Signup = { email : String; age : Int; nick : Option String }
  deriving Schema, Form

initial : F.Model Form.Draft String
let initial = F.init Signup.form

update : F.Model Form.Draft String -> F.Msg String ->
  Core.Next (F.Model Form.Draft String) (F.Submission Signup)
let update = F.update Signup.form

view : F.Model Form.Draft String -> N.Node (F.Msg String)
let view model =
  let fields = List.map (F.input "signup" identity model) Signup.form.fields
  N.element (N.Html "form") [] [N.on_submit F.Submit]
    (fields ++ [F.submit identity model "Sign up"])
```

`Signup.fields.age` identifies the same field in messages and errors. `F.Input` edits a field and touches it. Blur sends `F.Touch`. Each input has a matching label id. The visible error gets a unique id referenced by `aria-describedby` and the input sets `aria-invalid`. Give each mounted form a different prefix.

Empty required fields are errors. An empty optional field produces `None`. Numbers and booleans use JSON notation. Refined values run their schema checks. A successful submit returns an `F.Submission Signup` command with a typed `payload` and an `attempt` number. Return `F.Accepted attempt` or `F.Rejected attempt issues` after the request. Repeated submits while pending are ignored. Editing or resetting revokes the outstanding attempt.

For custom labels, update the field descriptors. For cross-field validation or a different draft type, supply your own `F.Spec` with `initial`, `fields` and `validate`. The same update function and input views work for both.
