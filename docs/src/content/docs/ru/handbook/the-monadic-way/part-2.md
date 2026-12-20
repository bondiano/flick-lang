---
title: "Монадический путь, часть II: трансформеры монад"
description: "Упрощаем объединённый вычислитель из части I с помощью StateT и MonadTrans, а затем сравниваем стек трансформеров со встроенными алгебраическими эффектами Flick."
source_hash: "6a7c3d364f4a91fb"
---

В [части I](../part-1/) пошаговое добавление вывода, исключений и счётчика
сделало `flat_map` громоздким двухуровневым `match`, завязанным на один
конкретный тип. Во второй части, адаптирующей
[The Monadic Way/Part II](https://wiki.haskell.org/The_Monadic_Way/Part_II) для
Flick, мы пойдём в обратную сторону: напишем переиспользуемый трансформер
**`StateT`**, шаг за шагом вынесем состояние и вывод из собственной монады, а
затем посмотрим, как встроенные алгебраические эффекты Flick решают ту же задачу
композиции вообще без стека трансформеров.

## Трансформер монад `StateT`

Трансформер оборачивает произвольную внутреннюю монаду `m : Type -> Type` и
добавляет поверх неё одну возможность. `StateT s m a` хранит функцию перехода
`s -> m (a, s)`: получив начальное состояние `s`, она строит вычисление в `m`,
возвращающее пару из результата `a` и нового состояния `s`.

Обратите внимание на класс `MonadTrans`: квантифицированное ограничение
`(forall m. Monad m => Monad (t m))` во Flick гарантирует, что применение `t` к
любой монаде `m` снова даёт `Monad`:

```flick
class (forall m. Monad m => Monad (t m)) =>
  MonadTrans (t : (Type -> Type) -> Type -> Type) =
  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c

type StateT s (m : Type -> Type) a = StateT (s -> m (a, s))

run_state_t : (StateT s m a)^c -> s^d -> (m (a, s))^(c + d)
let run_state_t (StateT step) initial = step initial

eval_state_t : Functor m => s^d -> (StateT s m a)^c -> (m a)^(c + d)
let eval_state_t initial action = map (fun (value, _) -> value) (run_state_t action initial)

exec_state_t : Functor m => s^d -> (StateT s m a)^c -> (m s)^(c + d)
let exec_state_t initial action = map (fun (_, next) -> next) (run_state_t action initial)

instance Functor m => Functor (StateT s m) =
  let map f (StateT step) =
    StateT (fun s -> map (fun (a, s1) -> (f a, s1)) (step s))

instance Monad m => Applicative (StateT s m) =
  let pure value = StateT (fun s -> pure (value, s))
  let map2 f left right =
    StateT (fun s -> do {
      (a, s1) <- run_state_t left s
      (b, s2) <- run_state_t right s1
      pure (f a b, s2)
    })

instance Monad m => Monad (StateT s m) =
  let flat_map f action =
    StateT (fun s -> do {
      (a, s1) <- run_state_t action s
      run_state_t (f a) s1
    })

instance MonadTrans (StateT s) =
  let lift action =
    StateT (fun s -> do {
      value <- action
      pure (value, s)
    })

get_state : Applicative m => StateT s m s
let get_state = StateT (fun s -> pure (s, s))

put_state : Applicative m => s^c -> (StateT s m Unit)^c
let put_state next = StateT (fun _ -> pure ((), next))

modify_state : Applicative m => (s^v -> s^(c + v))^c -> (StateT s m Unit)^c
let modify_state update = StateT (fun s -> pure ((), update s))
```

Функция `lift` переносит любое действие `m a` в `StateT s m a`: запускает
внутреннее действие и пропускает состояние `s` без изменений.

## Шаг 1: выносим счётчик в `StateT`

Сначала уберём счётчик из трёхкомпонентной монады части I. Внутренняя монада
`MTa` отвечает только за вывод и исключения, а счётчиком итераций управляет
`StateT Int MTa`:

```flick
# class (forall m. Monad m => Monad (t m)) =>
#   MonadTrans (t : (Type -> Type) -> Type -> Type) =
#   lift : forall c m a. Monad m => (m a)^c -> (t m a)^c
# type StateT s (m : Type -> Type) a = StateT (s -> m (a, s))
# run_state_t : (StateT s m a)^c -> s^d -> (m (a, s))^(c + d)
# let run_state_t (StateT step) initial = step initial
# instance Functor m => Functor (StateT s m) =
#   let map f (StateT step) =
#     StateT (fun s -> map (fun (a, s1) -> (f a, s1)) (step s))
# instance Monad m => Applicative (StateT s m) =
#   let pure value = StateT (fun s -> pure (value, s))
#   let map2 f left right =
#     StateT (fun s -> do {
#       (a, s1) <- run_state_t left s
#       (b, s2) <- run_state_t right s1
#       pure (f a b, s2)
#     })
# instance Monad m => Monad (StateT s m) =
#   let flat_map f action =
#     StateT (fun s -> do {
#       (a, s1) <- run_state_t action s
#       run_state_t (f a) s1
#     })
# instance MonadTrans (StateT s) =
#   let lift action =
#     StateT (fun s -> do {
#       value <- action
#       pure (value, s)
#     })
# modify_state : Applicative m => (s^v -> s^(c + v))^c -> (StateT s m Unit)^c
# let modify_state update = StateT (fun s -> pure ((), update s))
type Term =
  | Con Int
  | Add Term Term
  deriving Show

type alias Output = String
type alias Exception = String

format_line : Term -> Int -> Output
let format_line term value = "eval (\{show term}) <= \{value} - "

type MTa a =
  | FailTa Exception
  | DoneTa (a, Output)
  deriving Show

instance Functor MTa =
  let map f = fun
    | FailTa e -> FailTa e
    | DoneTa (a, out) -> DoneTa (f a, out)

instance Applicative MTa =
  let pure a = DoneTa (a, "")
  let map2 f left right =
    match (left, right) with
    | (FailTa e, _) -> FailTa e
    | (_, FailTa e) -> FailTa e
    | (DoneTa (a, o1), DoneTa (b, o2)) -> DoneTa (f a b, o1 ++ o2)

instance Monad MTa =
  let flat_map f = fun
    | FailTa e -> FailTa e
    | DoneTa (a, o1) ->
      match f a with
      | FailTa e -> FailTa e
      | DoneTa (b, o2) -> DoneTa (b, o1 ++ o2)

raise_ta : Exception -> StateT Int MTa a
let raise_ta err = lift (FailTa err)

print_ta : Output -> StateT Int MTa Unit
let print_ta text = lift (DoneTa ((), text))

eval_ta : Term -> StateT Int MTa Int
let rec eval_ta = fun
  | Con a -> do {
    modify_state (+ 1)
    print_ta (format_line (Con a) a)
    pure a
  }
  | Add t u -> do {
    a <- eval_ta t
    b <- eval_ta u
    modify_state (+ 1)
    let out = format_line (Add t u) (a + b)
    print_ta out
    if a + b == 42 then
      raise_ta (out ++ "The Ultimate Answer has been computed! Now I'm tired.")
    else
      pure (a + b)
  }

run_eval_ta : Term -> String
let run_eval_ta expr =
  match run_state_t (eval_ta expr) 0 with
  | FailTa err -> err
  | DoneTa ((value, count), out) ->
    "Result = \{value}; Iteration = \{count}; Output = \{out}"
```

## Шаг 2: переносим вывод в `StateT`

Зачем вообще держать собственный тип `MTa`? Если `StateT` хранит пару
`(Output, Int)`, внутренней монаде остаётся только моделировать ошибки, а для
этого во Flick уже есть встроенный `Result Exception`:

```flick
# class (forall m. Monad m => Monad (t m)) =>
#   MonadTrans (t : (Type -> Type) -> Type -> Type) =
#   lift : forall c m a. Monad m => (m a)^c -> (t m a)^c
# type StateT s (m : Type -> Type) a = StateT (s -> m (a, s))
# run_state_t : (StateT s m a)^c -> s^d -> (m (a, s))^(c + d)
# let run_state_t (StateT step) initial = step initial
# instance Functor m => Functor (StateT s m) =
#   let map f (StateT step) =
#     StateT (fun s -> map (fun (a, s1) -> (f a, s1)) (step s))
# instance Monad m => Applicative (StateT s m) =
#   let pure value = StateT (fun s -> pure (value, s))
#   let map2 f left right =
#     StateT (fun s -> do {
#       (a, s1) <- run_state_t left s
#       (b, s2) <- run_state_t right s1
#       pure (f a b, s2)
#     })
# instance Monad m => Monad (StateT s m) =
#   let flat_map f action =
#     StateT (fun s -> do {
#       (a, s1) <- run_state_t action s
#       run_state_t (f a) s1
#     })
# instance MonadTrans (StateT s) =
#   let lift action =
#     StateT (fun s -> do {
#       value <- action
#       pure (value, s)
#     })
# modify_state : Applicative m => (s^v -> s^(c + v))^c -> (StateT s m Unit)^c
# let modify_state update = StateT (fun s -> pure ((), update s))
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
# type alias Output = String
# type alias Exception = String
# format_line : Term -> Int -> Output
# let format_line term value = "eval (\{show term}) <= \{value} - "
type alias EvalB a = StateT (Output, Int) (Result Exception) a

raise_tb : Exception -> EvalB a
let raise_tb err = lift (Err err)

print_tb : Output -> EvalB Unit
let print_tb text = modify_state (fun (out, count) -> (out ++ text, count))

inc_tb : EvalB Unit
let inc_tb = modify_state (fun (out, count) -> (out, count + 1))

eval_tb : Term -> EvalB Int
let rec eval_tb = fun
  | Con a -> do {
    inc_tb
    print_tb (format_line (Con a) a)
    pure a
  }
  | Add t u -> do {
    a <- eval_tb t
    b <- eval_tb u
    inc_tb
    let out = format_line (Add t u) (a + b)
    print_tb out
    if a + b == 42 then
      raise_tb (out ++ "The Ultimate Answer has been computed! Now I'm tired.")
    else
      pure (a + b)
  }
```

Для вычислителя больше не понадобилось ни одного рукописного экземпляра `Monad`:
вся связующая логика ушла в `StateT` и `Result`.

## Шаг 3: финальная версия со структурированным состоянием, отладкой и фатальными ошибками

Теперь соберём состояние в запись из трёх полей: стек строк вывода
(`List String`), нефатальные отладочные заметки (`List String`) и счётчик
итераций (`Int`). Внутренний `Result Exception` немедленно прерывает вычисление
на фатальной ошибке (на числе `11`, которое не нравится оригинальному учебнику),
а появление `42` лишь добавляет заметку в отладочный журнал:

```flick
# class (forall m. Monad m => Monad (t m)) =>
#   MonadTrans (t : (Type -> Type) -> Type -> Type) =
#   lift : forall c m a. Monad m => (m a)^c -> (t m a)^c
# type StateT s (m : Type -> Type) a = StateT (s -> m (a, s))
# run_state_t : (StateT s m a)^c -> s^d -> (m (a, s))^(c + d)
# let run_state_t (StateT step) initial = step initial
# eval_state_t : Functor m => s^d -> (StateT s m a)^c -> (m a)^(c + d)
# let eval_state_t initial action = map (fun (value, _) -> value) (run_state_t action initial)
# exec_state_t : Functor m => s^d -> (StateT s m a)^c -> (m s)^(c + d)
# let exec_state_t initial action = map (fun (_, next) -> next) (run_state_t action initial)
# instance Functor m => Functor (StateT s m) =
#   let map f (StateT step) =
#     StateT (fun s -> map (fun (a, s1) -> (f a, s1)) (step s))
# instance Monad m => Applicative (StateT s m) =
#   let pure value = StateT (fun s -> pure (value, s))
#   let map2 f left right =
#     StateT (fun s -> do {
#       (a, s1) <- run_state_t left s
#       (b, s2) <- run_state_t right s1
#       pure (f a b, s2)
#     })
# instance Monad m => Monad (StateT s m) =
#   let flat_map f action =
#     StateT (fun s -> do {
#       (a, s1) <- run_state_t action s
#       run_state_t (f a) s1
#     })
# instance MonadTrans (StateT s) =
#   let lift action =
#     StateT (fun s -> do {
#       value <- action
#       pure (value, s)
#     })
# get_state : Applicative m => StateT s m s
# let get_state = StateT (fun s -> pure (s, s))
# put_state : Applicative m => s^c -> (StateT s m Unit)^c
# let put_state next = StateT (fun _ -> pure ((), next))
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
# type alias Exception = String
type alias EvalST = {
  outputs : List String;
  debug : List String;
  count : Int;
}

empty_state : EvalST
let empty_state = { outputs = []; debug = []; count = 0 }

type alias Eval a = StateT EvalST (Result Exception) a

format_entry : Term -> Int -> String
let format_entry term value = "eval (\{show term}) <= \{value}"

stop_eval : Exception -> Eval a
let stop_eval err = lift (Err err)

record_debug : String -> Eval Unit
let record_debug msg = do {
  st <- get_state
  let note = "Debug msg at iteration \{st.count}: \{msg}"
  put_state { ...st; debug = [note] ++ st.debug }
}

record_output : String -> Eval Unit
let record_output line = do {
  st <- get_state
  let entry = "\{st.count} - \{line}"
  put_state { ...st; outputs = [entry] ++ st.outputs }
}

inc_counter : Eval Unit
let inc_counter = do {
  st <- get_state
  put_state { ...st; count = st.count + 1 }
}

eval_t : Term -> Eval Int
let rec eval_t = fun
  | Con a -> do {
    inc_counter
    record_output (format_entry (Con a) a)
    pure a
  }
  | Add t u -> do {
    a <- eval_t t
    b <- eval_t u
    inc_counter
    record_output (format_entry (Add t u) (a + b))
    match a + b with
    | 42 -> do {
      record_debug "The Ultimate Answer has been computed! Now I'm tired."
      pure 42
    }
    | 11 -> stop_eval "11.... I do not like this number!"
    | total -> pure total
  }

report : Term -> String
let report expr =
  match run_state_t (eval_t expr) empty_state with
  | Err err -> err
  | Ok (value, st) ->
    let trace = String.join "\n" (List.reverse st.outputs)
    let notes = String.join "\n" (List.reverse st.debug)
    "\{trace}\nResult: \{value}\n\{notes}\nIterations: \{st.count}"
```

Обратите внимание на семантику `StateT EvalST (Result Exception)` при сбое:
когда сумма `11` вызывает `stop_eval`, внешний `StateT` возвращает `Err "..."`
без промежуточного состояния. Если накопленный вывод и счётчик должны
сохраняться даже при ошибке, стек нужно перевернуть в
`ExceptT Exception (StateT EvalST Identity)`. Этот выбор подробно разобран в
главе [Всё о монадах](../../all-about-monads/#выбор-порядка-трансформеров) и в
примере [`examples/mtl`](https://github.com/bondiano/flick-lang/tree/main/examples/mtl).

## Альтернатива во Flick: встроенные эффекты без стека трансформеров

Понимать `StateT` и `MonadTrans` полезно для чистых интерпретаторов и
недетерминированного поиска. Но в прикладном коде во Flick **тот же самый
вычислитель** пишется напрямую через алгебраические эффекты и типизированные
ошибки: без `StateT`, без `lift` и без жёсткого порядка слоёв в `eval_fx`:

```flick
import Ref

type Term =
  | Con Int
  | Add Term Term
  deriving Show

type error DislikedNumber = DislikedNumber String

effect Counter =
  tick : Unit ->{} Int

effect Trace =
  log_line : String ->{} Unit
  log_debug : String ->{} Unit

eval_fx : Term ->{Counter, Trace; DislikedNumber} Int
let rec eval_fx = fun
  | Con a ->
    let n = Counter.tick ()
    Trace.log_line "\{n} - eval (\{show (Con a)}) <= \{a}"
    a
  | Add t u ->
    let a = eval_fx t
    let b = eval_fx u
    let n = Counter.tick ()
    let total = a + b
    Trace.log_line "\{n} - eval (\{show (Add t u)}) <= \{total}"
    match total with
    | 42 ->
      Trace.log_debug "Debug msg at iteration \{n}: The Ultimate Answer has been computed!"
      42
    | 11 -> Fail.fail (DislikedNumber "11.... I do not like this number!")
    | other -> other

run_eval_fx : Term ->{State} (Result String Int, Int, List String, List String)
let run_eval_fx expr =
  let count = Ref.make 0
  let lines = Ref.make []
  let debug = Ref.make []
  let outcome =
    try
      Ok (eval_fx expr)
    with
    | Counter.tick () ->
      let next = Ref.get count + 1
      Ref.set count next
      next
    | Trace.log_line line -> Ref.update lines (List.append _ [line])
    | Trace.log_debug msg -> Ref.update debug (List.append _ [msg])
    | DislikedNumber msg -> Err msg
  (outcome, Ref.get count, Ref.get lines, Ref.get debug)
```

Сравните `eval_fx` и `eval_t`:

- `eval_fx` читается как обычный прямой код (`let a = eval_fx t`,
  `Counter.tick ()`, `Trace.log_line ...`, `Fail.fail ...`);
- сигнатура `{Counter, Trace; DislikedNumber}` перечисляет все эффекты и
  типизированные ошибки в **любом** порядке и без вызовов `lift`;
- поскольку `count`, `lines` и `debug` живут в обработчике снаружи `try`, сам
  обработчик решает, возвращать ли частичную трассу при `DislikedNumber`.

## Что читать дальше

- [Монадический путь (обзор)](../)
- [Часть I: строим монадический вычислитель](../part-1/)
- [Всё о монадах](../../all-about-monads/): полный каталог стандартных монад и
  трансформеров.
- [Проектирование программы на эффектах](../../designing-with-effects/): сервисы,
  слои и тестирование во Flick.
- [Эффекты и ошибки](../../../reference/effects/#эффекты-и-handlers):
  алгебраические эффекты и обработчики `try ... with`.
- [The Monadic Way/Part II](https://wiki.haskell.org/The_Monadic_Way/Part_II):
  оригинал на HaskellWiki.
