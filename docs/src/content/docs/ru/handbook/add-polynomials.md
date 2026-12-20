---
title: "Алгебра многочленов"
description: "Разреженные многочлены как отсортированные пары (степень, коэффициент): линейное сложение слиянием и объединение через Monoid."
source_hash: "77edc918356e0cdb"
---

Эта короткая глава переносит во Flick заметку с HaskellWiki
[Add polynomials](https://wiki.haskell.org/Add_polynomials). В разделе
[Идиомы, которые взрывают мозг](../blow-your-mind/#многочлены) многочлен
хранится в **плотном** списке коэффициентов `[c0, c1, c2, ...]` (удобном для
малых степеней вроде `(1 + x)^n`), но для многочленов высоких степеней наподобие
`1 + x^1000` гораздо практичнее **разреженное** представление: список пар
`(степень, коэффициент)`, упорядоченный по строгому возрастанию степеней.

## Сложение двух разреженных многочленов

Каждый терм `(e, c)` обозначает `c * x^e`. Если оба списка упорядочены по
возрастанию степеней, сложение двух многочленов сводится к одному линейному
слиянию:

- если один список пуст, вернуть второй;
- если ведущие термы имеют одинаковую степень, сложить коэффициенты (и удалить
  терм, если сумма равна нулю);
- иначе сохранить терм с меньшей степенью и продолжить слияние.

```flick
type alias SparsePoly = List (Int, Int)

// Assumes terms are sorted by strictly ascending exponent.
add_poly : SparsePoly -> SparsePoly -> SparsePoly
let rec add_poly xs ys =
  match (xs, ys) with
  | ([], right) -> right
  | (left, []) -> left
  | ([(e1, c1), ...rest_x], [(e2, c2), ...rest_y]) ->
    if e1 == e2 then
      let sum = c1 + c2
      if sum == 0 then add_poly rest_x rest_y else [(e1, sum)] ++ add_poly rest_x rest_y
    else if e1 < e2 then
      [(e1, c1)] ++ add_poly rest_x ys
    else
      [(e2, c2)] ++ add_poly xs rest_y

// (1 + x^2) + (1 - x^2 + 3x^5) = 2 + 3x^5
example_sum : SparsePoly
let example_sum = add_poly [(0, 1), (2, 1)] [(0, 1), (2, -1), (5, 3)]
```

Ветвь сокращения (`if sum == 0 then add_poly rest_x rest_y`) отбрасывает
нулевые коэффициенты и сохраняет каноническую форму, поэтому равные многочлены
всегда записываются одинаковым списком термов и сравниваются структурно.

## Пустой многочлен и `Monoid`

В оригинальной заметке на HaskellWiki отдельно разобрано, как **пустой
многочлен** `[]` ведёт себя в роли аддитивного нуля `0`:

- при сложении `add_poly [] p == p` и `add_poly p [] == p`;
- при умножении единицей служит `[(0, 1)]` (константа `1 * x^0`), а пустой
  многочлен `[]` обращает любое произведение в `[]`.

Чтобы сложить список многочленов через `add_poly`, в качестве начального
значения берут пустой список `[]`:

```flick
# type alias SparsePoly = List (Int, Int)
# add_poly : SparsePoly -> SparsePoly -> SparsePoly
# let rec add_poly xs ys =
#   match (xs, ys) with
#   | ([], right) -> right
#   | (left, []) -> left
#   | ([(e1, c1), ...rest_x], [(e2, c2), ...rest_y]) ->
#     if e1 == e2 then
#       let sum = c1 + c2
#       if sum == 0 then add_poly rest_x rest_y else [(e1, sum)] ++ add_poly rest_x rest_y
#     else if e1 < e2 then
#       [(e1, c1)] ++ add_poly rest_x ys
#     else
#       [(e2, c2)] ++ add_poly xs rest_y
add_many_polys : List SparsePoly -> SparsePoly
let add_many_polys = List.fold_left add_poly [] _
```

Если обернуть список термов в номинальный тип, для разреженных многочленов
можно определить стандартные экземпляры `Semigroup` и `Monoid`, чтобы напрямую
пользоваться общими функциями из `Foldable` вроде `fold_map`:

```flick
# type alias SparsePoly = List (Int, Int)
# add_poly : SparsePoly -> SparsePoly -> SparsePoly
# let rec add_poly xs ys =
#   match (xs, ys) with
#   | ([], right) -> right
#   | (left, []) -> left
#   | ([(e1, c1), ...rest_x], [(e2, c2), ...rest_y]) ->
#     if e1 == e2 then
#       let sum = c1 + c2
#       if sum == 0 then add_poly rest_x rest_y else [(e1, sum)] ++ add_poly rest_x rest_y
#     else if e1 < e2 then
#       [(e1, c1)] ++ add_poly rest_x ys
#     else
#       [(e2, c2)] ++ add_poly xs rest_y
type Poly = Poly SparsePoly
  deriving Eq, Show

instance Semigroup Poly =
  let combine (Poly a) (Poly b) = Poly (add_poly a b)

instance Monoid Poly =
  let empty = Poly []

sum_polys : List Poly -> Poly
let sum_polys = fold_map identity _
```

## Умножение, вычисление значения и форматирование

Когда `add_poly` уже готов, перемножить два разреженных многочлена просто: мы
умножаем каждый терм первого на второй и складываем сдвинутые произведения
через тот же аддитивный моноид:

```flick
# type alias SparsePoly = List (Int, Int)
# add_poly : SparsePoly -> SparsePoly -> SparsePoly
# let rec add_poly xs ys =
#   match (xs, ys) with
#   | ([], right) -> right
#   | (left, []) -> left
#   | ([(e1, c1), ...rest_x], [(e2, c2), ...rest_y]) ->
#     if e1 == e2 then
#       let sum = c1 + c2
#       if sum == 0 then add_poly rest_x rest_y else [(e1, sum)] ++ add_poly rest_x rest_y
#     else if e1 < e2 then
#       [(e1, c1)] ++ add_poly rest_x ys
#     else
#       [(e2, c2)] ++ add_poly xs rest_y
mul_term : (Int, Int) -> SparsePoly -> SparsePoly
let mul_term (e1, c1) ys =
  if c1 == 0 then
    []
  else
    List.filter_map
      (fun (e2, c2) ->
        let c = c1 * c2
        if c == 0 then None else Some (e1 + e2, c)
      )
      ys

mul_poly : SparsePoly -> SparsePoly -> SparsePoly
let mul_poly xs ys =
  List.fold_left (fun acc term -> add_poly acc (mul_term term ys)) [] xs

int_pow : Int -> Int -> Int
let rec int_pow base exp =
  if exp <= 0 then
    1
  else if exp % 2 == 0 then
    let half = int_pow base (exp / 2)
    half * half
  else
    base * int_pow base (exp - 1)

eval_poly : Int -> SparsePoly -> Int
let eval_poly x terms =
  List.fold_left (fun acc (e, c) -> acc + c * int_pow x e) 0 terms

format_term : (Int, Int) -> String
let format_term (e, c) =
  if e == 0 then
    "\{c}"
  else if e == 1 then
    if c == 1 then "x" else "\{c}x"
  else if c == 1 then
    "x^\{e}"
  else
    "\{c}x^\{e}"

format_poly : SparsePoly -> String
let format_poly terms =
  match terms with
  | [] -> "0"
  | _ -> String.join " + " (List.map format_term terms)

// (1 + x^10) * (1 + x^10) = 1 + 2x^10 + x^20
squared_text : String
let squared_text = format_poly (mul_poly [(0, 1), (10, 1)] [(0, 1), (10, 1)])
```

## Плотное и разреженное представления

| Свойство | Плотное `List a` ([Идиомы](../blow-your-mind/#многочлены)) | Разреженное `List (Int, Int)` (эта страница) |
| - | - | - |
| Хранение | `[c0, c1, c2, ...]` по индексу | Отсортированный список `[(e0, c0), (e1, c1), ...]` |
| `1 + x^1000` | 1001 элемент (999 нулей) | 2 элемента: `[(0, 1), (1000, 1)]` |
| Сложение | Поэлементное `zip` | Линейное слияние по степеням |
| Умножение | Алгебраическая рекурсия без индексов | Сумма сдвинутых произведений термов |
| Где лучше подходит | Малые степени и плотные ряды | Разреженные многочлены высоких степеней |

## Что читать дальше

- [Идиомы, которые взрывают мозг: Многочлены](../blow-your-mind/#многочлены):
  плотная арифметика многочленов через класс типов `Ring`.
- [Классы и экземпляры](../../reference/classes/): `Semigroup`, `Monoid` и
  `Foldable` во Flick.
- [Add polynomials](https://wiki.haskell.org/Add_polynomials): оригинальная
  заметка на HaskellWiki.
