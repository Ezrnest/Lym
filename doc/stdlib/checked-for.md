# 受检遍历

导入 `lym.program.iteration.*` 后，可以用 `for` 消费 `Iterator`、带有限性证据的遍历或效果遍历视图。编译器按普通接收者调用规则解析 `source.traversal()`。每次进入循环时求值一次，并在各轮使用本次得到的视图。重载、选择导入和方法别名使用普通调用的作用域规则。

## 取项与有限性

`Iterator<A,C>` 保存初始游标值和已检查的 `next(cursor)`。收到 `PullResult.item(item, next)` 时执行循环体，之后从后继游标取项。收到 `PullResult.end` 时自然退出。普通函数可直接消费迭代器，循环体可以调用可继续执行的函数。`Iterator.{u,w}<A,C>` 中的层级由元素 `A` 和游标 `C` 决定。 [源码接口](../../prelude/lym/program/iteration/Iterator.lymx)

普通函数也可以从 `traversal()` 取得用户定义的视图。只需要运行取项时，视图可提供数据游标 `initial`，以及返回 `PullResult<Item, Cursor>` 的 `next(cursor)` 方法。需要在运行时读取规格位置，并用同一模型检查取项证据时，使用下文的 `EffectTraversalView`。两种视图的取项都可以调用普通函数或在内部持续搜索。要保证循环终止，需要保证每次可达的取项能结束，并证明从初始游标出发可交付的项数有限。

`Traversal<A,C>` 携带同一迭代器与 `Finite` 证据。证据绑定其初始游标与实际交付项所确定的后继。全函数可以遍历这种视图，也可以对每次取项可终止的迭代器使用 `it.take(limit)` 限制交付数。到达交付上限时直接返回 `PullResult.end`。 [有限性](../../prelude/lym/program/iteration/Finite.lymx) · [有界遍历](../../prelude/lym/program/iteration/Bounded.lymx)

## 带度量的下标遍历

已取得逻辑长度 `n: Size` 时，`for (i in n.indices)` 依次交付从零到 `n` 之前的下标。一般半开区间 `r: SizeRange` 可选 `r.ascending()` 或 `r.descending()`。两者在起点不小于终点时都不执行循环体。数组自身的 `.indices` 仍返回表示物理范围的 `SizeRange`。列表的逻辑长度可以小于这个上界。

| 遍历 | 循环头的 `p` | 进入循环体的条件 | 后继 `q` | 交付项 | 下降量 |
| --- | --- | --- | --- | --- | --- |
| 正向 | 初值为起点 | `p < end` | `p + 1` | `p` | `minus(end.toNat,p.toNat)` |
| 反向 | 初值为终点 | `start < p` | `p - 1` | `q` | `p.toNat` |

`progress (_, p) yield (q, live)` 中两个位置都具有类型 `Size`。正向的 `live` 证明 `sizeLess(p,end) == true`，反向则证明 `sizeLess(start,p) == true`。游标在交付前已推进，`continue` 经过清理后仍从真实后继开始。只有在守卫为真时才计算后继，所以倒序到零即停。自然耗尽时可以在 `#exits` 的证明里使用守卫为假的等式。要从正向耗尽推出 `p == end`，还须证明当前位置没有越过终点。

[库实现](../../prelude/lym/program/iteration/RankedTraversal.lymx)用 `RankedTraversal<V>` 保存一次选定的视图。检查器读取 `view.initial`，每轮调用 `view.more(p)`，成功时调用 `view.advance(p)` 和 `view.item(p,q)`。证明使用 `view.rank(p)` 和 `view.descends(p,live)`。与带度量的 [while](../language-reference/07-expressions-statements.md#78-while) 共用回边、堆不变式及出口检查。用户实现也须为实际后继证明严格下降。区间实现使用直接方法调用，每轮无需构造取项结果或函数值。

[下标及堆证明用例](../../src/toolchain/src/test/kotlin/lymc/toolchain/RankedTraversalTest.kt) · [JVM 方向与清理用例](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/RankedTraversalJvmTest.kt)

## 逐项规格

`StepLaws` 把纯迭代器的运行游标映到公开的规格状态，以实际取项的分支等式证明交付和完成规律。证明针对从该迭代器起点可达的游标。库可用 `IteratorWithLaws` 提供迭代器和逐项规格，也可用 `TraversalWithLaws` 同时提供有限性证据。 [逐项证据](../../prelude/lym/program/iteration/StepLaws.lymx)

`NatRange` 使用 `TraversalWithLaws` 将逐项规格绑定到 `Nat` 游标。`SizeRange` 使用 `Size` 游标和 `Size` 元素，规格位置由游标的 `.toNat` 给出。列表遍历的游标持有当前位置和剩余列表。文本把 `.units` 交给同一列表遍历。`progress (count, position)` 绑定交付数及循环头游标的规格状态。`yield (next, proof)` 取得后继规格状态及本次交付的证明。`#invariant` 在初始状态及实际回边分别检查。`done (finished)` 的证据以自然耗尽时的规格位置为索引。每条 `#exits` 都可以描述循环所携局部槽，由自然耗尽和各条 `break` 在实际退出时证明。 [遍历语义](../language-reference/07-expressions-statements.md#按元素取值与回调遍历)

```lym
import lym.collections.*
import lym.program.iteration.*

fun sizeByLoop(xs: List<Bool>): Nat #ensures { result == xs.size.toNat } {
    var count: Nat = Nat.Zero
    for (_ in xs) progress (_, index) #invariant { count == index } {
        count = Nat.Succ(index)
    }
    return count
}
```

`progress (count, position)` 绑定循环头的交付项数和公开规格状态。循环体看到的 `count` 从零开始，表示本次交付之前的项数。可用 `_` 省略任意字段。元素模式绑定进入本次交付的循环体，支持构造器和嵌套二元组。规格状态由遍历提供。正常落尾和 `continue` 沿实际回边提交递增后的计数，并在实际下一状态检查不变式。穿过 `finally` 时，循环体和清理仍可读取本次的 `count`，回边使用清理完成后实际传递的状态。自然耗尽的出口证明可以读取最终计数。

仅被规格或证明读取的计数留在 Core 状态。共用的控制流分析会裁剪该计数的初始化、递增以及在回边、退出边和 `finally` 之间的转发。循环体或清理读取计数来计算运行值时，生成代码保留计算所需的计数。遍历沿用实际游标执行取项。 [局部状态裁剪](../implementation/checked-while.md#执行)

| 可选子句 | 作用域和证据 |
| --- | --- |
| `yield (next, step)` | 在元素循环体中绑定实际下一规格状态与 `spec.yielded(position, item, next)`。只需要证明时可写 `yield (_, step)`。 |
| `done (finished)` | 在自然完成的 `#exits` 证明中绑定 `spec.completed(position)`。该证明也可使用最终的 `progress` 绑定。 |

自然耗尽的路径可以使用该次遍历的完成证据和最终不变式。若循环可能 `break`，循环后使用每个可达出口都证明了的 `#exits` 性质。`break` 停在当前步，`return` 与异常沿所在函数的控制路径传播。内层循环各有独立的接收者和状态快照。 [循环退出](../implementation/checked-while.md)

### 带规格的接口与可见性

效果遍历可用 `EffectTraversalView<R, A, spec, C, successor>` 显式保存接收者和 `TraversalPositions<A, spec, C, successor>`。`C` 是实际运行游标的类型。位置记录保存 `initial : C`、纯全函数 `model : C -> spec.state`，以及证明 `model(initial) == spec.initial` 的 `initialModel`。库可以让源对象的 `traversal()` 返回视图，也可以直接公开构造视图的函数。取得视图后可写 `for (item in view)`，该视图的 `traversal()` 返回原视图。

例如按块读取字节时，交付计数每步加一，规格位置可以从 `0` 跳到 `4` 再到 `7`。`next` 把本次实际读取后的偏移保存在后继游标，`model` 从游标取出偏移。取项写入原接收者后抛出异常时，处理器收到该次异常及当时的堆。普通执行读取下一规格位置时，循环在 `next` 正常交付后对实际后继游标应用模型。仅在不变式、规格及证明中使用的位置观察在编译时处理。

具体视图的 `next(current)` 扩展方法返回 `SpecifiedPull<A, spec, C, this.positions.model, successor, current>`。`item` 携带实际元素 `item`、后继游标 `next` 和证明 `successor(next, current)`、`spec.yielded(model(current), item, model(next))`。`end` 携带 `spec.completed(model(current))` 的证明。模型应用都引用本次视图的函数值，回复中的 `current` 须对应本次实际取项的游标。循环体可以直接使用逐项规格事实，也可用 `yield` 为它命名。取项方法可以调用实际接收者，也可以通过签发的普通函数接口调用库内工作体。游标、元素及可执行模型按普通运行表示传递，`Prop` 证明按普通规则擦除。 [Prelude 位置与视图](../../prelude/lym/program/iteration/EffectTraversalView.lymx) · [带规格的取项结果](../../prelude/lym/program/iteration/SpecifiedPull.lymx) · [取项语义](../language-reference/07-expressions-statements.md#按元素取值与回调遍历)

终止保证来自两份独立证据。取项使用实际 `next` 的终止保证。遍历使用 `ghost val` 提供的 `AccessibilityTree<C, successor, view.positions.initial>`，每次回边用实际交付的 `edge` 延续可访问性。例如，游标为 `Nat` 且后继关系为 `Lt` 时，可以绑定 `ghost val finite = natAccessibility(view.positions.initial)`。这份值只参与静态检查。 [自然数可访问性](../../prelude/lym/math/nat/recursion/Accessibility.lymx)

需要在单次取项内导航或过滤时，库可自行定义小步操作。需要限制访问节点数或返回续点时，库可用普通类型和函数公开相应的扫描接口。容器主动遍历并调用用户提供的函数，使用显式的库函数调用。

### 遍历字典

随附 Prelude 的 `Iterable<S,A,C>` 为输入提供类型化迭代器。`FiniteFor` 和 `SpecFor` 的证据绑定选中的字典、本次迭代器和实际起点。`finiteTraversal`、`iteratorWithLaws` 和 `traversalWithLaws` 可以显式接收这些字典，也可以从词法作用域补齐。`FiniteFor` 参数由 `context ghost` 擦除。 [遍历字典](../../prelude/lym/program/iteration/Iterable.lymx)

`stepWithLaws` 读取本次实际取项，并把交付或完成证明交给相应回调。`runTraversalWithLaws` 让回调交回满足不变式的下一状态或提前退出。不变式以交付计数和模型位置索引。自然耗尽调用完成回调，继续时用实际后继的下降证据执行良基递归。两项均由 Prelude 提供。实例具有已知运行布局时，按普通调用规则编译。 [遍历辅助函数](../../prelude/lym/program/iteration/TraversalLaws.lymx)

### 封装游标的遍历接口

`SpecifiedIterable<Source, Item>` 的取迭代器方法返回 `SpecifiedIterator<Item, spec>`。迭代器打包游标类型、初始游标、`model`、后继关系和取项操作。提供方可隐藏游标的构造器，使用方持有 `it.cursor` 类型的句柄。 [打包迭代器](../../prelude/lym/program/iteration/Traversal.lymx)

`SpecifiedFinite<Item, spec, it, start>` 见证从该起点沿指定迭代器推进的可访问性。`SpecifiedTraversal<Item, spec>` 保存迭代器及适用于 `it.initial` 的 `ghost` 终止见证。使用打包游标的泛型代码可以显式传入 `SpecifiedIterable` 和有限性提供函数，也可以在词法 `context` 中提供它们。有限性提供函数接收原输入、本次取得的迭代器及其选择等式。`specifiedFiniteByAccess` 使用该等式将可访问性见证用于实际初始游标。`accessibilityPullback` 通过保持后继关系的映射复用已检查的良基关系。 [源码接口](../../prelude/lym/program/iteration/Traversal.lymx) · [良基递归](../../prelude/lym/logic/wellfounded/Accessibility.lymx)

`SpecifiedIterator` 的 `take(limit)` 另带完成规格，区分底层自然结束和交付上限。`withIndex()` 给每个交付项附加访问序号。带 `SpecifiedFinite` 的 `SpecifiedTraversal` 也可调用 `withIndex()`，组合后的遍历沿用原来的终止证据。

二叉树遍历示例的两种遍历顺序共用任务栈。每种顺序分别提供有限性和逐项规律，跨模块调用可以使用本次交付的成员证据。 [二叉树用例](../../tests/fixtures/language/checked-tree-iteration/app/Main.lymx)

### prelude 的带规格遍历

| 输入 | 逐项与完成证据 |
| --- | --- |
| `List<A>` | 每次交付提供 `listAtValue(xs, position, item)` 和下一索引等式。耗尽时规格状态等于列表长度。 |
| `List<A>.withIndex()` | 沿同一个列表游标步进，交付 `Pair<Size, A>`，另有 `index.toNat == position`。 |
| `String` | 遍历 UTF-16 码元，位置和长度沿用 `value.units` 的列表规格。 |
| `NatRange` | 逐项提供 `start ≤ item < end`、当前项与位置的等式和下一位置。起点不小于终点时为空。耗尽时有 `end ≤ position`。 |
| `SizeRange` | 交付 `Size`，通过 `.toNat` 提供同样的自然数范围和步进证据。 |

自定义视图可以引用 Prelude 的 `listTraversalSpec`、`indexedListTraversalSpec` 和 `sizeRangeTraversalSpec`。`List.traversal()`、`List.withIndex()` 和 `String.traversal()` 返回 `TraversalWithLaws`。列表的有限性证据使用实际剩余列表的长度。String 在建立游标时取得 UTF-16 码元列表，此后逐次读取尾部。 [集合遍历规格](../../prelude/lym/program/iteration/CollectionSpecs.lymx) · [列表与文本实现](../../prelude/lym/program/iteration/ListTraversal.lymx) · [类型化 SizeRange](../../prelude/lym/program/iteration/SizeRange.lymx)

### SizeRange 的下标与精确终点

在 `for (i in r) progress (_, p) yield (q, edge)` 的循环体里，以下定理从同一次交付的 `edge` 推出各项事实。区间、位置和元素都可从证据推断。

| 调用 | 结论 |
| --- | --- |
| `sizeRangeLower(edge)` | `natLe(r.start.toNat, i.toNat)` |
| `sizeRangeUpper(edge)` | `Lt<i.toNat, r.end.toNat>` |
| `sizeRangeItem(edge)` | `i.toNat == p` |
| `sizeRangeNext(edge)` | `q == Nat.Succ(p)` |

`.indices` 返回 `SizeRange`。逐项上界与 `listBoundsOfSize` 一起证明列表索引调用的前提。文本索引可用 LymStdlib 的 `lym.text.laws.textBoundsOfLength`。选择导入 `.indices` 为 `.validIndices` 也使用同一规格。

列表按下标读取需要沿链表前进。需要顺序读取元素和编号时，用 `for ((index, item) in xs.withIndex())` 单趟前进，`break` 停止消费后续元素。LymStdlib 的 `lym.collections.list` 提供 `xs.toIndexedList()`，一次构造完整的编号列表。

```lym
import lym.collections.List.get
import lym.collections.List.indices as validIndices
import lym.collections.listBoundsOfSize
import lym.core.*
import lym.math.nat.order.*
import lym.program.iteration.*

fun lastOrZero(xs: List<Nat>): Nat #nothrow {
    var answer: Nat = Nat.Zero
    for (i in xs.validIndices) yield (_, edge) {
        answer = xs[i] using (valid = listBoundsOfSize(xs, i.toNat, sizeRangeUpper(edge)))
    }
    return answer
}
```

自然耗尽时，`done (finished)` 仍然只提供 `natLe(r.end.toNat, p)`。若要确定精确位置，可以维护 `#invariant { SizeRangePosition(r, p) }`。初始证明是 `sizeRangeStart(r)`，每次交付用 `sizeRangeAdvance(edge)` 证明下一位置满足不变式。它允许位置等于起点，或在起点和终点之间（含两端）。

在自然耗尽的 `#exits` 证明中，设 `bounds` 为这个不变式的证据。`sizeRangeFinished(bounds, finished)` 给出 `p == plus(r.start.toNat, minus(r.end.toNat, r.start.toNat))`。自然数减法在零处截断，所以 `[2, 5)` 结束于 5，`[3, 3)` 和 `[5, 2)` 均为空，分别停在起点 3 和 5。已有 `ordered: natLe(r.start.toNat, r.end.toNat)` 时，`sizeRangeEnd(bounds, finished, ordered)` 直接给出 `p == r.end.toNat`。`break` 没有自然耗尽的证据，须另证退出性质。 [区间定理](../../prelude/lym/program/iteration/SizeRange.lymx) · [完整正反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/SizeRangeTraversalTest.kt)
