# 12. 程序中的证明

程序中的证明可以使用当前路径已经建立的事实。事实对应特定程序点的值和状态。变量被重新赋值、对象经别名写入或控制流汇合后，要核对这些事实是否仍适用。

## 12.1 局部 check

`check { P }` 是一个表达式。它在当前程序点证明命题 `P`，结果是类型为 `P` 的证据。若写入布尔条件 `b`，目标为 `b == true`。检查在编译期完成，没有运行时断言。无法构造证明时，编译器在此处报告未完成的义务。 [证明的擦除](18-erasure-semantics.md#181-ghost-边界)

省略证明块时，检查器尝试从已有事实、值绑定和定义相等关系推导证据。写出 `by proof { … }` 时，证明块须完成同一个目标。两种写法都需要内核核验证据。 [自动推导](10-contracts.md#103-局部证明与控制流) · [证明动作](11-proof-language.md#111-目标与局部事实)

证据可以直接作为实参，例如 `use(x, check { P(x) })`，也可以作为[块的结果](07-expressions-statements.md#72-块表达式)。要多次引用同一份证据，用 `val` 绑定。若写出 `val h: P = check { Q }`，`Q` 须与 `P` 定义相等。新名字 `h` 在初始化完成后才可用，不能参与自身的证明。

以下片段在函数体内为 `value` 的自反等式绑定证据，随后在另一个证明中引用它。

```lym
val same = check { value == value }
check { value == value } by proof { @exact(same) }
```

| 写法 | 证据的使用范围 |
| --- | --- |
| 单独写 `check { P }` | 在当前路径上留下匿名事实，后续证明可使用它。 |
| `val h = check { P }` | 在当前作用域内用 `h` 引用该程序点的证据。 |
| `@have(h, P) { … }` | 在证明块中引入中间结论，`h` 只供该证明块后续步骤使用。 |
| `#requires { h: P }` | 给调用前提的证据命名，调用者可用 `using` 提供它。 |
| `f(x) gives (h: P)` | 在调用正常返回后用 `h` 引用该次调用的后置条件证据。见[调用证据](10-contracts.md#传入和取得证据)。 |

例如，[欧几里得算法](../../examples/math/loop-gcd/euclidtarget/Euclid.lym)在循环中计算 `remainder = left % right`，另用 `ghost val division = divRem(left, right)` 保存证明所需的商和余数。以下片段复用了两种写法得到同一余数的证据。

```lym source=../../examples/math/loop-gcd/euclidtarget/Euclid.lym
        val sameRemainder = check { remainder == division.remainder } by proof {
            @exact(refl)
        }
        check { Lt<remainder, right> } by proof {
            @rewrite(sameRemainder)
            @exact(divRemRemainderBound(left, right, nonzero))
        }
```

`val` 将第一个 `check` 的结果绑定为 `sameRemainder`。第二个 `check` 用它把目标改写为 `Lt<division.remainder, right>`，再把本轮除数非零的证据 `nonzero` 传给[余数上界定理](../../examples/math/loop-gcd/division/DivRemLaws.lymx)。随后执行 `right = remainder` 时，已证的不等式正好说明 `#decreases { right }` 所要求的严格下降。

## 12.2 条件路径

`if (b)` 以 `Bool` 为条件时，两个分支分别得到 `b == true` 和 `b == false`。若条件是可判定命题 `P`，两个分支分别得到 `P` 的证据和对 `P` 的反证。把布尔比较的结果转成数学关系需要相应的反射定理。 [条件与判定](07-expressions-statements.md#73-if-表达式)

一个分支提前返回时，只有另一个分支的路径到达后续语句。多条路径汇合时，后续使用的事实须在每条到达路径上成立。分支内部引入的名字只在各自作用域内可见。

证据还须对应本次使用的值。例如，`listInBounds(xs, i)` 可以用于读取 `xs` 的第 `i` 项。改变 `i` 后，再次读取需要针对新下标建立前提。 [调用前提](10-contracts.md#101-requires) · [安全下标](../../examples/safe-indexing/verified/access/Index.lym)

## 12.3 循环与不可变快照

`val before = cell.value` 保存本次读取的值。`val saved = cell` 保存对象引用，后续的 `saved.value` 仍会读到对同一对象的更新。只供证明使用的快照可用 `ghost val` 保存。 [对象字段与引用](09-state-heap-snapshots.md#对象字段与引用)

`ghost val` 的类型标注与初值使用绑定处的同一份堆观察。即使只有标注引用了堆，后续证明也使用标注当时观察到的值。内核核验标注，编译时擦除这些观察和证明。 [快照与重放复验](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectTerminationTest.kt)

在更新循环变量以前，`check` 可以同时使用当前局部值、入口快照和刚读到的堆状态。例如在[带界下标的循环](../../src/toolchain/src/test/kotlin/lymc/toolchain/MeasuredLoopHeapPostTest.kt)中，先证明 `here.value == 0` 且数组内容不变，再执行 `index = here`。退出时的结论针对实际赋给 `index` 的值。若改为赋给它另一个下标，前面关于 `here` 的证明仍成立，但不能再保证结果为零。

循环的 `#invariant` 要在初始化和每条回边上成立。带 `#decreases` 的 `while` 还须在每条回边证明下降。例如，`sumMapped` 用快照保存本轮开始时的剩余项数和累加前已处理的项数，分别证明剩余项数下降和总项数不变。有限 `for` 的完整遍历证据只在自然耗尽时可用。 [循环契约](10-contracts.md#105-循环) · [数组循环示例](../../tests/fixtures/program-contracts/surface/SumMapped.lym)

## 12.4 证明与不可达路径

局部 `ghost val` 还可以绑定数学对象、类型或证明。这些值可用于静态命题和证据。实际返回值、控制流和堆操作所需的数据须有运行时来源。 [阶段与擦除](18-erasure-semantics.md#181-ghost-边界)

若一条路径的条件互相矛盾，可以在证明块中用空的 `when`、`@contradiction()`、`@exfalso(evidence)` 或 `@unreachable() { … }` 排除该路径。例如，[倒计数循环](../../tests/fixtures/language/verified-loop-countdown.lym)在循环条件为真的路径上匹配到 `Zero` 时，由分支事实得到 `false == true`，再用空的 `when` 消去这个不可能的等式。 [分支与不可达性](11-proof-language.md#分支与不可达性)
