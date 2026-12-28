---
title: "Формы"
source_hash: "adb41c4218d16ac7"
---

Добавьте к записи `deriving Schema, Form`, чтобы получить описание формы и ключи полей. До успешной проверки черновик хранит ввод в виде текста.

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

Ключ `Signup.fields.age` обозначает одно и то же поле в сообщениях и ошибках. Сообщение `F.Input` меняет текст и отмечает поле как посещённое. При потере фокуса приходит `F.Touch`. У каждого поля есть связанная подпись. При ошибке атрибут `aria-describedby` указывает на её текст, а `aria-invalid` сообщает о неверном значении. Задайте каждой форме свой префикс.

Пустое обязательное поле вызывает ошибку. Для пустого необязательного поля получается `None`. Числа и логические значения записываются как в JSON. Уточнённые типы проходят проверку своей схемы. При успешной отправке возвращается команда `F.Submission Signup` с типизированным значением `payload` и номером попытки `attempt`. После запроса верните `F.Accepted attempt` или `F.Rejected attempt issues`. Пока запрос выполняется, повторная отправка игнорируется. Правка или сброс отменяет ожидание ответа.

Для собственных подписей измените описания полей. Для проверки связанных полей или другого типа черновика задайте свой `F.Spec` с полями `initial`, `fields` и `validate`. В обоих случаях работают те же функции обновления и представления.
