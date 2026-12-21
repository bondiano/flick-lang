---
title: "FLICK-U002"
source_hash: "32eb72362275f161"
---

Обработчик, созданный из `fun` внутри render `Ui.view`, является новым замыканием при каждом рендере представления. Слушатель, который React хранит, остаётся тем же, но замыкание выделяется заново, и пропсы, содержащие его, никогда не сравниваются как равные. Объявите обработчик один раз как `Action` на верхнем уровне и передавайте различающиеся данные между элементами с помощью `Action.with`.

```flick
# import Atom
# import Action
# import Ui exposing (plugin ui)
#
# type alias Item = { name : String }
# items : Atom.Writable (List Item)
# let items = Atom.make []
remove : Action.Action (Item, Ui.ClickSnapshot)
let remove = Action.exhaust (fun (item, _) -> task { Atom.update items (List.filter (!= item)) })

item_view : Ui.View Item
let item_view = Ui.view (fun item -> ui { button { disabled = false; on_click = Action.with remove item } (text item.name) })
```
