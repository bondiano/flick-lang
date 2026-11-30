-- The Lua primitive kernel: `flick:rt` list operations, `flick:Array`, and
-- `flick:Iterable` bindings. Uses only portable Lua 5.1 globals present in
-- every host API snapshot (`math.floor`, `table.concat`, `type`).
local _, ns = ...
local K = ns.k

local type = type
local floor = math.floor
local tconcat = table.concat

local function is_none(opt)
  return opt == K.none or (type(opt) == "table" and K.none ~= nil and opt._tag == K.none._tag)
end

local ok_tag = nil
local function is_ok(res)
  if ok_tag == nil then
    ok_tag = K.ok(true)._tag
  end
  return type(res) == "table" and res._tag == ok_tag
end

local function slice_1(xs, from, to)
  local out = {}
  local k = 0
  for i = from, to do
    k = k + 1
    out[k] = xs[i]
  end
  return out
end

local function clamp_len(n, len)
  if n < 0 then
    return 0
  end
  if n > len then
    return len
  end
  return floor(n)
end

-- `flick:rt` list bindings.

function K.listFoldRight(f, init, xs)
  local acc = init
  for i = #xs, 1, -1 do
    acc = f(xs[i])(acc)
  end
  return acc
end

function K.listFilter(p, xs)
  local out = {}
  local k = 0
  for i = 1, #xs do
    local x = xs[i]
    if p(x) then
      k = k + 1
      out[k] = x
    end
  end
  return out
end

function K.listFilterMap(f, xs)
  local out = {}
  local k = 0
  for i = 1, #xs do
    local o = f(xs[i])
    if not is_none(o) then
      k = k + 1
      out[k] = o[1]
    end
  end
  return out
end

function K.listFlatMap(f, xs)
  local out = {}
  local k = 0
  for i = 1, #xs do
    local ys = f(xs[i])
    for j = 1, #ys do
      k = k + 1
      out[k] = ys[j]
    end
  end
  return out
end

function K.listPartition(p, xs)
  local yes, no = {}, {}
  local ky, kn = 0, 0
  for i = 1, #xs do
    local x = xs[i]
    if p(x) then
      ky = ky + 1
      yes[ky] = x
    else
      kn = kn + 1
      no[kn] = x
    end
  end
  return { yes, no }
end

function K.listRepeat(n, x)
  local out = {}
  for i = 1, n do
    out[i] = x
  end
  return out
end

function K.listConcat(xss)
  local out = {}
  local k = 0
  for i = 1, #xss do
    local xs = xss[i]
    for j = 1, #xs do
      k = k + 1
      out[k] = xs[j]
    end
  end
  return out
end

function K.listZip(xs, ys)
  local n = #xs
  if #ys < n then
    n = #ys
  end
  local out = {}
  for i = 1, n do
    out[i] = { xs[i], ys[i] }
  end
  return out
end

function K.listUnzip(pairs)
  local a, b = {}, {}
  for i = 1, #pairs do
    local p = pairs[i]
    a[i] = p[1]
    b[i] = p[2]
  end
  return { a, b }
end

-- `flick:Array` bindings.
local Array = {}
K.Array = Array

function Array.findLast(p, xs)
  for i = #xs, 1, -1 do
    local x = xs[i]
    if p(x) then
      return K.some(x)
    end
  end
  return K.none
end

function Array.countBy(p, xs)
  local c = 0
  for i = 1, #xs do
    if p(xs[i]) then
      c = c + 1
    end
  end
  return c
end

function Array.containsWith(same, x, xs)
  for i = 1, #xs do
    if same(x)(xs[i]) then
      return true
    end
  end
  return false
end

function Array.dedupeWith(same, xs)
  local out = {}
  local k = 0
  for i = 1, #xs do
    local x = xs[i]
    local seen = false
    for j = 1, k do
      if same(x)(out[j]) then
        seen = true
        break
      end
    end
    if not seen then
      k = k + 1
      out[k] = x
    end
  end
  return out
end

function Array.dedupeAdjacentWith(same, xs)
  local out = {}
  local k = 0
  for i = 1, #xs do
    local x = xs[i]
    if k == 0 or not same(x)(out[k]) then
      k = k + 1
      out[k] = x
    end
  end
  return out
end

function Array.differenceWith(same, ys, xs)
  local out = {}
  local k = 0
  for i = 1, #xs do
    local x = xs[i]
    if not Array.containsWith(same, x, ys) then
      k = k + 1
      out[k] = x
    end
  end
  return out
end

function Array.intersectionWith(same, ys, xs)
  local out = {}
  local k = 0
  for i = 1, #xs do
    local x = xs[i]
    if Array.containsWith(same, x, ys) then
      k = k + 1
      out[k] = x
    end
  end
  return out
end

function Array.unionWith(ys, same, xs)
  local nx, ny = #xs, #ys
  if nx == 0 then
    return ys
  end
  if ny == 0 then
    return xs
  end
  local out = {}
  for i = 1, nx do
    out[i] = xs[i]
  end
  local k = nx
  for j = 1, ny do
    local y = ys[j]
    local found = false
    for i = 1, nx do
      if same(xs[i])(y) then
        found = true
        break
      end
    end
    if not found then
      k = k + 1
      out[k] = y
    end
  end
  return out
end

function Array.groupBy(f, xs)
  local out = {}
  for i = 1, #xs do
    local x = xs[i]
    local key = f(x)
    local bucket = out[key]
    if bucket == nil then
      out[key] = { x }
    else
      bucket[#bucket + 1] = x
    end
  end
  return out
end

function Array.join(sep, xs)
  return tconcat(xs, sep)
end

function Array.takeWhile(p, xs)
  local out = {}
  local k = 0
  for i = 1, #xs do
    local x = xs[i]
    if not p(x) then
      break
    end
    k = k + 1
    out[k] = x
  end
  return out
end

function Array.dropWhile(p, xs)
  local n = #xs
  local start = n + 1
  for i = 1, n do
    if not p(xs[i]) then
      start = i
      break
    end
  end
  return slice_1(xs, start, n)
end

function Array.takeWhileFilter(f, xs)
  local out = {}
  local k = 0
  for i = 1, #xs do
    local r = f(xs[i])
    if not is_ok(r) then
      break
    end
    k = k + 1
    out[k] = r[1]
  end
  return out
end

function Array.dropWhileFilter(f, xs)
  local n = #xs
  local start = n + 1
  for i = 1, n do
    if not is_ok(f(xs[i])) then
      start = i
      break
    end
  end
  return slice_1(xs, start, n)
end

function Array.span(p, xs)
  local n = #xs
  local cut = n + 1
  for i = 1, n do
    if not p(xs[i]) then
      cut = i
      break
    end
  end
  return { slice_1(xs, 1, cut - 1), slice_1(xs, cut, n) }
end

function Array.splitAt(n, xs)
  local len = #xs
  local k = clamp_len(n, len)
  return { slice_1(xs, 1, k), slice_1(xs, k + 1, len) }
end

function Array.split(n, xs)
  local total = #xs
  if total == 0 then
    return {}
  end
  local parts = n > 1 and floor(n) or 1
  local size = floor((total + parts - 1) / parts)
  local out = {}
  local k = 0
  local i = 1
  while i <= total do
    local to = i + size - 1
    if to > total then
      to = total
    end
    k = k + 1
    out[k] = slice_1(xs, i, to)
    i = to + 1
  end
  return out
end

function Array.splitWhere(p, xs)
  local n = #xs
  local cut = n + 1
  for i = 1, n do
    if p(xs[i]) then
      cut = i
      break
    end
  end
  return { slice_1(xs, 1, cut - 1), slice_1(xs, cut, n) }
end

function Array.chunksOf(n, xs)
  local total = #xs
  if total == 0 then
    return {}
  end
  local size = n > 1 and floor(n) or 1
  local out = {}
  local k = 0
  local i = 1
  while i <= total do
    local to = i + size - 1
    if to > total then
      to = total
    end
    k = k + 1
    out[k] = slice_1(xs, i, to)
    i = to + 1
  end
  return out
end

function Array.window(n, xs)
  local total = #xs
  if n <= 0 or n > total then
    return {}
  end
  local w = floor(n)
  local out = {}
  for i = 1, total - w + 1 do
    out[i] = slice_1(xs, i, i + w - 1)
  end
  return out
end

function Array.chop(f, xs)
  local out = {}
  local k = 0
  local rest = xs
  while #rest > 0 do
    local pair = f(rest)
    k = k + 1
    out[k] = pair[1]
    rest = pair[2]
  end
  return out
end

function Array.tail(xs)
  if #xs == 0 then
    return K.none
  end
  return K.some(slice_1(xs, 2, #xs))
end

function Array.init(xs)
  local n = #xs
  if n == 0 then
    return K.none
  end
  return K.some(slice_1(xs, 1, n - 1))
end

function Array.pad(n, fill, xs)
  local size = n > 0 and floor(n) or 0
  local len = #xs
  if len >= size then
    return slice_1(xs, 1, size)
  end
  local out = {}
  for i = 1, len do
    out[i] = xs[i]
  end
  for i = len + 1, size do
    out[i] = fill
  end
  return out
end

function Array.rotate(n, xs)
  local len = #xs
  if len == 0 then
    return {}
  end
  local r = floor(n) % len
  local pos = (len - r) % len
  local out = {}
  for i = 0, len - 1 do
    out[i + 1] = xs[((pos + i) % len) + 1]
  end
  return out
end

function Array.insertAt(i, x, xs)
  local len = #xs
  if i < 0 or i > len or floor(i) ~= i then
    return K.none
  end
  local out = {}
  for k = 1, i do
    out[k] = xs[k]
  end
  out[i + 1] = x
  for k = i + 1, len do
    out[k + 1] = xs[k]
  end
  return K.some(out)
end

function Array.remove(i, xs)
  local len = #xs
  if i < 0 or i >= len or floor(i) ~= i then
    return xs
  end
  local out = {}
  local k = 0
  for j = 1, len do
    if j ~= i + 1 then
      k = k + 1
      out[k] = xs[j]
    end
  end
  return out
end

function Array.modify(i, f, xs)
  local len = #xs
  if i < 0 or i >= len or floor(i) ~= i then
    return K.none
  end
  local out = {}
  for j = 1, len do
    out[j] = xs[j]
  end
  out[i + 1] = f(xs[i + 1])
  return K.some(out)
end

function Array.replace(i, x, xs)
  local len = #xs
  if i < 0 or i >= len or floor(i) ~= i then
    return K.none
  end
  local out = {}
  for j = 1, len do
    out[j] = xs[j]
  end
  out[i + 1] = x
  return K.some(out)
end

function Array.intersperse(middle, xs)
  local len = #xs
  if len <= 1 then
    return xs
  end
  local out = {}
  local k = 0
  for i = 1, len do
    if i > 1 then
      k = k + 1
      out[k] = middle
    end
    k = k + 1
    out[k] = xs[i]
  end
  return out
end

function Array.appendAll(ys, xs)
  return K.list_concat(xs, ys)
end

function Array.cartesian(ys, xs)
  local out = {}
  local k = 0
  for i = 1, #xs do
    local x = xs[i]
    for j = 1, #ys do
      k = k + 1
      out[k] = { x, ys[j] }
    end
  end
  return out
end

function Array.cartesianWith(ys, f, xs)
  local out = {}
  local k = 0
  for i = 1, #xs do
    local fx = f(xs[i])
    for j = 1, #ys do
      k = k + 1
      out[k] = fx(ys[j])
    end
  end
  return out
end

function Array.mapAccum(init, f, xs)
  local s = init
  local out = {}
  for i = 1, #xs do
    local p = f(s)(xs[i])
    s = p[1]
    out[i] = p[2]
  end
  return { s, out }
end

function Array.scan(init, f, xs)
  local out = { init }
  local s = init
  for i = 1, #xs do
    s = f(s)(xs[i])
    out[i + 1] = s
  end
  return out
end

function Array.scanRight(init, f, xs)
  local n = #xs
  local out = {}
  local s = init
  out[n + 1] = s
  for i = n, 1, -1 do
    s = f(s)(xs[i])
    out[i] = s
  end
  return out
end

function Array.extend(f, xs)
  local n = #xs
  local out = {}
  for i = 1, n do
    out[i] = f(slice_1(xs, i, n))
  end
  return out
end

function Array.getSomes(xs)
  local out = {}
  local k = 0
  for i = 1, #xs do
    local o = xs[i]
    if not is_none(o) then
      k = k + 1
      out[k] = o[1]
    end
  end
  return out
end

function Array.getFailures(xs)
  local out = {}
  local k = 0
  for i = 1, #xs do
    local r = xs[i]
    if not is_ok(r) then
      k = k + 1
      out[k] = r[1]
    end
  end
  return out
end

function Array.getSuccesses(xs)
  local out = {}
  local k = 0
  for i = 1, #xs do
    local r = xs[i]
    if is_ok(r) then
      k = k + 1
      out[k] = r[1]
    end
  end
  return out
end

function Array.separate(xs)
  local oks, errs = {}, {}
  local ko, ke = 0, 0
  for i = 1, #xs do
    local r = xs[i]
    if is_ok(r) then
      ko = ko + 1
      oks[ko] = r[1]
    else
      ke = ke + 1
      errs[ke] = r[1]
    end
  end
  return { oks, errs }
end

function Array.partition(f, xs)
  local oks, errs = {}, {}
  local ko, ke = 0, 0
  for i = 1, #xs do
    local r = f(xs[i])
    if is_ok(r) then
      ko = ko + 1
      oks[ko] = r[1]
    else
      ke = ke + 1
      errs[ke] = r[1]
    end
  end
  return { oks, errs }
end

function Array.unfold(seed, f)
  local out = {}
  local k = 0
  local s = seed
  while true do
    local o = f(s)
    if is_none(o) then
      break
    end
    local p = o[1]
    k = k + 1
    out[k] = p[1]
    s = p[2]
  end
  return out
end

function Array.liftOption(f, a)
  local o = f(a)
  if is_none(o) then
    return {}
  end
  return { o[1] }
end

function Array.liftPredicate(p, a)
  if p(a) then
    return { a }
  end
  return {}
end

function Array.liftResult(f, a)
  local r = f(a)
  if is_ok(r) then
    return { r[1] }
  end
  return {}
end

function Array.match(cases, xs)
  if #xs == 0 then
    return cases.onEmpty(true)
  end
  return cases.onNonEmpty(xs)
end

function Array.flickMatchLeft(cases, xs)
  local n = #xs
  if n == 0 then
    return cases.onEmpty(true)
  end
  return cases.onNonEmpty(xs[1])(slice_1(xs, 2, n))
end

function Array.flickMatchRight(cases, xs)
  local n = #xs
  if n == 0 then
    return cases.onEmpty(true)
  end
  return cases.onNonEmpty(slice_1(xs, 1, n - 1))(xs[n])
end

-- `flick:Iterable` bindings.
local Iterable = {}
K.Iterable = Iterable

function Iterable.flickFilterMapWhile(f, xs)
  return Array.takeWhileFilter(f, xs)
end

function Iterable.flickRepeat(n, xs)
  local len = #xs
  if len == 0 then
    return {}
  end
  local times = n > 1 and floor(n) or 1
  local out = {}
  local k = 0
  for _ = 1, times do
    for i = 1, len do
      k = k + 1
      out[k] = xs[i]
    end
  end
  return out
end
