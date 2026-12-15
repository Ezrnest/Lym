# Result 数据与分支规格

`Result<A,E>` 是真实的 universe 多态归纳数据，分别携带成功值 A 与错误值 E。成功和错误参数有独立层级，返回类型位于相应最大层级。

日常接口提供 `map`、`mapError`、`flatMap`、`getOrElse` 和 `fold`。每个操作都有描述对应载荷的分支规律。`result.isOk()` 在 `Result.ok` 上为 `true`，在 `Result.err` 上为 `false`。

LymStdlib 的 `lym.collections.result` 提供 `result.flatMap(transform)`、`result.mapError(transform)` 和 `result.fold(onOk, onErr)`。`flatMap` 在 `Result.ok` 上调用回调，`mapError` 在 `Result.err` 上转换错误值。`fold` 把实际载荷传给选中的回调。

`result.getOrElse(fallback)` 接收 `E -> A`。遇到 `Result.ok(value)` 时直接返回 `value`。遇到 `Result.err(error)` 时用实际错误值调用一次 `fallback(error)`。`resultGetOrElseOk` 和 `resultGetOrElseErr` 证明这两条返回值等式。 [源码定义](../../prelude/lym/collections/Result.lymx)

普通函数显式返回的 `Result.err` 是数据。Option / Result 的组合、显示和实际运行结果通过相同 checked 定义与结果认证，见 [日常集合](daily-collections.md) 和 [解析程序](../../tests/fixtures/language/packages/examples/dailyParseResults/daily-parse-results.lym)。

异常降低复用相同的 `Result`。公开的 `resultSuccess(value, safe)` 接收关于该结果的 `value.isOk() == true` 证书，并投影成功载荷。`resultOnSuccess(value, property)` 描述成功路径的载荷性质。关于整个显式结果的数学规格可以直接用普通定理表达。 [异常与认证](../implementation/checked-exceptions.md) · [源码](../../prelude/lym/collections/Result.lymx)
