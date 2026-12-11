# 可执行的 checked 循环核心

`prelude/lym/program/loop/Basic.lymx` 提供同一定义的循环执行与退出证明。所有函数与引理都是普通 checked 源码，依赖既有 `Nat` 结构递归、`Lt`、`Subtype` 和逻辑库；没有新增公理、trusted 声明或 kernel 规则。

## 接口与状态

```lym
import lym.program.loop.*
import lym.math.nat.order.Lt

universe u

public fun <S: Sort u> runCheckedWhile(
    guard: S -> Bool,
    measure: S -> Nat,
    step: (state: S) -> guard(state) == true ->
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

构造表达式是 `Pair<A, B>(a, b)`，生成的构造器名称是 `Pair.intro`。`Pair.first`、`Pair.second` 是可计算投影；`pairFirstMk`、`pairSecondMk` 与 `pairEta` 均有 checked 证明。两项拥有独立的 Sort 层级，可包含证明或高层类型。循环包显式导入产品和 Subtype 包，供状态组合使用。

## 终止与执行边界

内部函数 `checkedLoopBound` 对 Nat 上界结构递归，并携带 `natLe(measure(state), fuel)`。公开入口把上界固定为初始状态的 measure，调用者不能传入不足的 fuel。

- guard 为假时，返回当前状态和实际分支等式。
- guard 为真且上界为后继时，执行 step，再用严格下降与原上界证明递归调用的较小上界足够。
- 上界为零但 guard 为真时，回边的严格下降证明与上界推出 `False`，主动退出则返回其已检查的载荷。

`runCheckedWhileControl`、`runTraversal` 和 `runSpecifiedTraversal` 共用数据归纳族 `LoopStep<Next, Exit>`。回边变体携带下一状态，退出变体携带调用者定义的结果。有限遍历以迭代器后继关系上的可访问性证据递归。带规格的遍历耗尽时把完成证据传给独立回调。 [有限遍历](checked-for.md)

guard 分支使用 `Bool` 的数据消去，并传入各自的等式证据。不能用命题层 `Or` 选择一个数据结果。严格下降 `Lt<lower, upper>` 展开为 `natLe(Succ(lower), upper)`。循环直接使用这个下降证据。将矛盾消去到任意 Sort 使用 `False` 空消去。

同一 checked core 定义执行所有状态转换。这是纯程序求值路径，不是新的 JVM 后端、整体证明擦除或通用递归入口。必须提供 Nat 值的严格下降 measure；一般良基关系及循环语法的 elaboration 不属于这个库本身。

## 示例与验收

`tests/fixtures/language/verified-loop-core.lym` 包含一般倒计时结论 `loopCountDownZero(initial)`，以及携带布尔 payload 不变式的产品状态。后者同时证明任意初始计数的最终计数为零、payload 保持不变。示例还包含初始 guard 为假的零次循环、证明状态与高层类型状态。

`CheckedLoopCoreTest` 对库声明、一般性质、实际执行、独立层级和拒绝路径进行验收；拒绝路径覆盖状态不下降、不变式被破坏、伪造退出证明、错误上界及非法 Prop 到数据消去。
