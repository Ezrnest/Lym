# 可执行的 checked 循环核心

`prelude/lym/program/loop/Basic.lymx` 提供同一定义的循环执行与退出证明。这些构造性定义和引理依赖 `Nat` 的结构递归、`Lt`、`Subtype` 和逻辑库，由内核按普通规则核验。

## 接口与状态

```lym
import lym.program.loop.*
import lym.math.nat.order.Lt

universe u

public fun runCheckedWhile<S: Sort u>(
    guard: S -> Bool,
    measure: S -> Nat,
    step: (state: S, guard(state) == true) ->
        Subtype<S, { next: S -> Lt<measure(next), measure(state)> }>,
    initial: S
): Subtype<S, { finalState: S -> guard(finalState) == false }>
```

`step` 只在 guard 为真时可用，必须返回下一状态和该步的严格下降证明。调用者用 `Subtype.value` 取得最终状态，用 `Subtype.property` 取得该状态的退出证明。`runCheckedWhileExit` 是同一性质的公开 checked 定理。

循环不变式由状态本身携带：对于裸状态 `A` 和性质 `I: A -> Prop`，选择 `S = Subtype<A, I>`。guard、measure 和 step 都收到这份有性质的状态，因而可以使用 `Subtype.property(state)`。输出有两层 Subtype：外层证明退出，内层证明最终不变式。没有将 `context` 参数整体擦除的假设，也没有从任意命题中提取数据。

`prelude/lym/core/Pair.lymx` 提供打包多个局部状态所需的普通归纳数据：

```lym
public inductive class Pair<A: Sort u, B: Sort v>(
    first: A, second: B
): Sort max(1, max(u, v))
```

构造表达式是 `Pair<A, B>(a, b)`，生成的构造器名称是 `Pair.intro`。`Pair.first`、`Pair.second` 是可计算投影。两项拥有独立的 Sort 层级，可包含证明或高层类型。LymStdlib 的 `lym.core.pair` 提供 `pairFirstMk`、`pairSecondMk` 与 `pairEta` 的证明。

## 终止与执行边界

内部函数 `checkedLoopBoundWorker` 对 Nat 上界结构递归，并携带 `natLe(measure(state), fuel)`。公开入口把上界固定为初始状态的 measure，调用者不能传入不足的 fuel。

- guard 为假时，返回当前状态和实际分支等式。
- guard 为真且上界为后继时，执行 step，再用严格下降与原上界证明递归调用的较小上界足够。
- 上界为零但 guard 为真时，回边的严格下降证明与上界推出 `False`，主动退出则返回其已检查的载荷。

`runCheckedWhileControl`、[`runTraversal`](../../prelude/lym/program/iteration/FiniteTraversal.lymx) 和 [`runTraversalWithLaws`](../../prelude/lym/program/iteration/TraversalLaws.lymx) 共用数据归纳族 `LoopStep<Next, Exit>`。回边变体携带下一状态，退出变体携带调用者定义的结果。有限遍历以迭代器后继关系上的可访问性证据递归。带规格的遍历耗尽时把完成证据传给独立回调。 [有限遍历](checked-for.md)

guard 分支使用 `Bool` 的数据消去，并传入各自的等式证据。不能用命题层 `Or` 选择一个数据结果。严格下降 `Lt<lower, upper>` 展开为 `natLe(Succ(lower), upper)`。循环直接使用这个下降证据。将矛盾消去到任意 Sort 使用 `False` 空消去。

同一 checked core 定义执行所有状态转换。这是纯程序求值路径，不是新的 JVM 后端、整体证明擦除或通用递归入口。必须提供 Nat 值的严格下降 measure；一般良基关系及循环语法的 elaboration 不属于这个库本身。

## 示例与验收

[循环夹具](../../tests/fixtures/language/verified-loop-core.lym) 中的 `loopCountDownZero(initial)` 证明任意初始计数的倒计时都停在零。带布尔标记的状态还分别用 `loopTaggedZero` 和 `loopTaggedInvariant` 证明最终计数为零且标记保持不变。示例也包含初始 guard 为假的零次循环、证明状态与高层类型状态。
