# ArrayList 的循环、保持性和 Size 运算

[版本计划](README.md) · [列表的功能与证明](array-list.md) · [版本验收记录](acceptance.md)

本轮属于 v0.1.2。目标是让受检程序直接表达算法，在 JVM 上按实际需要保留下标、元素读写和回调。已通过的列表行为、证明、拒绝例和独立发布检查继续作为验收条件。设计阶段的目标写法和实际交付的接口分开记录。现行语义见[语言参考](../../language-reference/README.md)。

## 列表优化与只读计算属性

统计范围是同一份 [ArrayList.lym](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/ArrayList.lym)，包含私有辅助函数和视图。保持条款仅统计形如 `#ensures { x == old(x) }` 和相应异常后件的独立等式。

| 指标 | 优化前 | 首轮复核 | 早期候选 `803a9a24d` |
| --- | ---: | ---: | ---: |
| 源码行数 | 2,246 | 2,214 | 1,992 |
| `for` | 0 | 0 | 23 |
| `while (true)` | 16 | 14 | 0 |
| 条件 `while` | 9 | 11 | 2 |
| 显式声明为 `Nat` 的可变局部量 | 27 | 23 | 0 |
| 单独声明保持的后件 | 109 | 93 | 27 |
| 全部后件 | 269 | 253 | 193 |

接入[只读计算属性](../../language-reference/09-state-heap-snapshots.md#只读计算属性)后，`size` 和 `capacity` 改为取值器，`isEmpty` 和 `indices` 各新增一条结果保证。此时文件共 1,996 行、195 条后件，循环及保持条款的数量未变。

- **遍历。** `for (i in count.indices)` 用进入循环时取得的逻辑长度。复制、清空、构造快照和有序插入使用逆序半开区间。追加、收集、短路、原地更新及左移使用正向区间。右移的条件循环返回实际停下的有界下标。开放比较器的内层排序循环在无需交换时退出。
- **证明。** [带度量的下标遍历](../../stdlib/checked-for.md#带度量的下标遍历)把实际游标、后继、下降证明交给已有的度量循环检查器，复用堆不变式、访问范围和出口检查。循环出口等式可将前缀性质搬到完整序列，转移证据由内核检查。`copyPrefix` 保留实际步数，`mapInPlaceWith` 保留失败前成功提交的精确前缀、回调写入和原异常。
- **保持性。** 在首轮基础上，`get`、视图的 `length`、`get` 和工厂 `view` 省去 13 条等式，带状态回调和 `sortTotal` 又省去 37 条。新私有读取函数增加 3 条有关实际值和失败条件的后件。只写回调状态时可推导列表内容、长度和位置观察保持。只改写槽位时可推导长度和分配保持。
- **保留的后件。** 写后恢复、某个出口的保证以及其他位置不变仍须显式证明。视图工厂的入口内容等式提供数组位置证据。`clear` 同时写长度和槽位，保留分配等式供独立客户 `reset` 使用。移除 `set` 的长度等式会使视图的复合写入保证失去所需证据，也予以保留。本轮没有增加 `#preserves` 语法。
- **执行。** 长度、读写位置和反向上界用 `Size`，合法物理下标用 `Index`。数学序列长度、证明中的进度与摊销费用仍用 `Nat`。`forEach`、`foldTotal` 复用已取出的存储和长度，直接用私有 `readSlot` 检查物理界与槽状态。公开 `get` 仍检查逻辑前提。
- **范围。** 普通取项协议仍用于一般迭代器。带度量的视图提供 `progress (_, p) yield (q, live)`，不提供单独的已交付项数、`done` 绑定或二元组解构。列表内部使用局部长度的 `count.indices`。客户可以直接用 `xs.indices`，由取值器读取本次的逻辑长度。参考执行不在本轮范围内。

### 公开读写范围

前一轮完成遍历迁移时有 1,933 行、206 条后件，其中 43 条单独声明保持。补齐访问范围后，三种全函数收集操作用空的入口写范围替代 15 条保持等式。新旧辅助函数合计再少一条。原地写入和扩容后写入分别证明，保留了各自的读写位置、容量证据和内容证明。

| 操作 | 可以写入的入口位置 | 客户检验 |
| --- | --- | --- |
| `reserve` | 仅存储记录 | `reserveAlias` 验证正常出口的内容和异常出口的原存储 |
| `add`、`insert`、`addAll` | 长度、存储记录及由入口记录选中的数组 | `appendKeeping` 在两个出口保留无关计数器，增加源表的写权限无法替代目标数组的写权限 |
| `collectTotal`、`mapTotal`、`filterTotal` | 空 | `nonThrees`、`mapped` 和 `threes` 分别依赖读写范围证明输入内容保持 |

分配出来的数组可先写入再装入存储记录，访问证明核对实际构造调用和入口时已有的对象。JVM 上，源数组由紧邻的装箱制表操作产生且只使用一次时，直接转交给可变存储。保留源别名时仍复制。[后端回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt)和[执行探针](../../../tests/installed-toolchain/collections/array-list/Costs.java)分别检查这个条件和真实追加路径。

### 实际写法

`forEach` 读取一次逻辑长度和存储。循环体无需维护剩余次数。回调可以抛出异常，访问范围保证没有写入。

```lym source=../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/ArrayList.lym
    public fun forEach(visit: fun(item: A): Unit #throws Exception #terminating #reads {} #modifies {}): Unit
        #throws Exception #terminating #reads {this.contents,this.length} #modifies {} {
        val count = this.count
        val store = this.backing
        val slots = store.slots
        for (i in count.indices) {
            visit(readSlot<A,store.capacity,count>(slots,i))
        }
    }
```

在 `foldTotal` 中，同一循环写成 `for (i in count.indices) progress (_, p) yield (q, live)`。循环头的 `p` 决定已折叠的前缀，`q` 决定更新后的前缀。精确终点与堆不变式共同给出完整输入的结果。

### 早期本地候选的复核

补齐公开读写范围后的冷发布、独立客户、反例和指令计数见[版本验收记录](acceptance.md)。本次接入访问证明后，[三方发布测试](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/ArrayListCallbackJvmTest.kt)在全量回归中用时 125.27 秒。测试从另一库导入回调，给 `advance` 使用别名以区别下标遍历的同名扩展。客户对照实际别名和原异常，核对失败前成功提交的两项与三次实际计数。

### 历史复核（完成遍历迁移后）

用 JDK 28 预览版运行 `python3 tools/check_collections.py array-list`，整组用时 116.02 秒。三份发布物各自使用独立缓存，冷发布并行进行。该次运行与全量回归有重叠，计时用于说明检查范围和成本。

| 检查 | 结果 |
| --- | --- |
| 冷发布 | 原实现 47.49 秒，反向改为正向复制的兼容变体 47.83 秒，弱契约变体 46.87 秒 |
| 独立客户 | 移走库源码，客户编译 17.13 秒，28 组运行用例 0.13 秒 |
| 兼容替换 | 公开接口相同，重新链接 0.21 秒，126 个客户类文件的字节保持不变，28 组重跑 0.14 秒 |
| 弱契约与缓存 | JVM 描述符相同，旧客户链接被拒绝。已有缓存的项目在 3.80 秒内拒绝弱契约，更换兼容版本后 8.95 秒通过 |
| 反例 | 破坏增长规律或复制值的两个库端变体均被拒绝。33 个客户反例均命中各自预期的诊断 |
| [指令探针](../../../tests/installed-toolchain/collections/array-list/Costs.java) | 编译 0.53 秒，插桩 0.08 秒，运行 0.14 秒 |

长度为 0、1、257、4097 时，`forEach` 和 `foldTotal` 各读一次底层存储引用，执行 `n` 次数组读取、零次写入。每次完整遍历执行一次 `NEW`，`Integer.valueOf`、`intValue` 及 `BigInteger` 方法调用均为零。此前每种遍历的 `BigInteger` 调用为 `4n`。计数只覆盖发布物中实际执行的指令，宿主回调内部不计，无法据此推断 JIT 优化后的分配量或整体加速比。连续尾插 4,097 项仍有 14 次扩容、8,191 次搬移和 16,383 个初始化槽位。

减少保持条款后，公开接口发生变化。[独立客户](../../../examples/verified-collections/array-list-client/src/app/Main.lym)重新证明带状态回调、排序与异常出口的保持性。兼容替换只比较使用同一份新契约的两种复制方向。新旧契约之间没有二进制直接替换的承诺。

安装版复核之后修复了进度名遮蔽外层可变局部量时的赋值和清理作用域。列表自身没有这类同名绑定。该阶段运行 `./gradlew releaseCheck --rerun-tasks --continue` 用时 229.03 秒，1,717 项测试全部通过，包含 274 项 JVM 集成测试。三次全量构建合计 722.46 秒，计入首次旧夹具失败和修复后复验，未超过 900 秒预算。

- [独立回调发布](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/ArrayListCallbackJvmTest.kt)用时 103.78 秒，覆盖列表、更新回调和客户分开发布及失败前缀。
- [遍历检查](../../../src/toolchain/src/test/kotlin/lymc/toolchain/RankedTraversalTest.kt)拒绝未推进的游标、伪造下标、给进度名赋值、遗漏堆写入和提前退出冒充耗尽。[JVM 用例](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/RankedTraversalJvmTest.kt)覆盖非零起点、空区间、逆序、穿过清理的跳转和同名变量。

## 起点

优化前，[实现文件](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/ArrayList.lym)包含辅助函数和视图，共 2,246 行。25 处循环中有 16 处 `while (true)`，其中 10 处同时维护下标和剩余次数。27 个可变局部量显式标为 `Nat`。269 条后件中有 109 条单独声明某个观察等于入口值。统计用于定位重复工作，验收仍以语义和生成物为准。

优化前的发布物中，长度字段和长度查询使用 JVM `int`。`forEach` 仍在每轮用 `BigInteger` 递增下标和递减剩余次数。`forEachGuarded` 的游标已用 `Size`，但其比较和加法内部仍会转回大整数。两条路径还会为 `get` 判定逻辑下标。须分别检查源码、证明和实际字节码。

## 首轮进展

| 项目 | 首轮已核验 | 首轮时尚未解决 |
| --- | --- | --- |
| [区间遍历](../../stdlib/checked-for.md#sizerange-的下标与精确终点) | `SizeRange` 每次交付给出上下界、当前位置和后继。自然耗尽配合位置不变式可证明精确终点，起点大于终点时停在起点 | 有限 `for` 的终止证据尚不能直接用于带堆不变式、读写范围和公开后件的整段程序证明 |
| [只读接口](../../../examples/verified-collections/README.md#现场遍历) | `gather`、`size`、`capacity`、`snapshot`、`forEach`、`foldTotal` 保留写范围与结果保证，删去 16 条保持后件。独立客户在正常和异常出口重新证明长度、容量与内容保持 | 前一次写入产生的复合观察经过 `get` 后，以及视图经 `owner` 观察原列表时，仍需显式保持后件 |
| [整数运算](../../implementation/native-execution.md) | 已物化的 `Size` 投影和可表示常数之间的比较、构造 `Size` 的后继、加法和截断减法使用整数。最大值比较与物化越界分别测试 | 一般自然数仍走精确运算。`get` 的逻辑前提判定仍需要大整数 |
| [列表循环](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/ArrayList.lym) | `forEach` 和 `foldTotal` 均用 `while (i < count)` 和单个 `Size` 游标，剩余量只出现在证明中。`foldTotal` 复用 `sizeRangeEnd`，保留前缀折叠与入口序列折叠两条结果保证 | 两处仍显式维护堆不变式和下降证明。`copyPrefix` 与 `mapInPlaceWith` 的实际循环待迁移 |

首轮复核时实现文件共 2,214 行，25 处循环中剩下 14 处 `while (true)`。显式 `Nat` 可变局部量降到 23 个。253 条后件中有 93 条单独保持入口观察。

首轮提出的后续方向是让调用方在循环头使用已经核验的当前字段观察。只有当它对应同一接收者、同一字段和本次实际入口堆时，才能把 `i < count` 的证明交给 `get`。还要让有限遍历的回边、出口和访问范围共用同一组堆证据。优先复用已有的度量循环证明，保留没有自然数度量的有限遍历。

### 首轮复核

在 JDK 28 预览版上用本轮安装版运行 `python3 tools/check_collections.py array-list`，整组用时 122.59 秒。原实现、兼容实现和弱契约变体分别用时 48.88、48.86 和 48.29 秒并行冷发布。以下记录只覆盖这轮定向验收，不能由此推断整体提速或版本发布状态。

- 独立客户编译 18.85 秒，28 组运行用例用时 0.15 秒。兼容替换重新链接 0.20 秒，126 个客户类字节不变，重跑用时 0.14 秒。弱契约保持 JVM 描述符，链接和原缓存客户的检查均拒绝，恢复兼容版本后通过。两个库端错误变体及 33 个客户反例按预期失败。
- [运行探针](../../../tests/installed-toolchain/collections/array-list/Costs.java)编译 0.52 秒，变换 0.08 秒，运行 0.16 秒。长度为 0、1、257、4097 时，`forEach` 和 `foldTotal` 各读数组恰好 `n` 次、写入 0 次。两者各调用 `BigInteger` 方法 `4n` 次。核对发布物字节码，游标用 `if_icmpge` 和 `iadd`，剩余调用来自 `get` 的逻辑前提判定。这些回调由宿主探针提供，只有发布物中的指令计入统计。
- [独立回调发布](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/ArrayListCallbackJvmTest.kt)用时 73.46 秒，核对列表、更新回调和客户分开发布时，只提交异常发生前成功更新的前缀。[整数后端回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/NativeSizeJvmTest.kt)另查截断减法的 `isub`、有界算术、精确大数、容量错误及参数求值顺序。

## 设计目标和取舍

以下为实施前的设计目标。候选写法仅用于说明需求，已实现的形式见本页开头。

### 有限遍历与堆不变式

复用[有限遍历](../../stdlib/checked-for.md)的实际游标、交付规律和有限性证明。把带度量循环已有的堆观察、局部辅助状态、回边和退出核验应用到带有限性证据的 `for`。同时核验取项的终止和每次交付的后继。定型、生成证据、独立核验与发布重放要使用同一份遍历和同一次取项。普通的无限迭代器仍须另给终止依据。

```lym
for (i in this.indices) {
    visit(this.get(i))
}

for (i in this.indices) progress (k, _)
    #invariant { acc == visits(at,initial,step,k) } {
    acc = step(acc,this.get(i))
}
```

列表在进入循环时只读取一次当前逻辑长度，后续读取元素使用各次实际的堆。数组的 `.indices` 上界是物理容量，不能直接用来枚举列表。先用 `SizeRange(0, count)` 或只读方法 `indices()`，属性写法须遵守[扩展属性](../../language-reference/05-declarations.md#扩展属性)的纯性约束。若回调可能缩短列表或替换存储，必须证明观察仍有效，或使用现有重入保护。

- 正向半开区间提供逐项上下界、下一位置及自然耗尽的精确位置。覆盖空区间和起点大于终点的情况。反向区间按同一个半开范围逆序交付，不在零处下溢。
- 只有耗尽时可以使用完成证据。`break` 使用已完成的前缀，`continue` 取实际后继。先写后抛、清理后继续及提前返回均按真实控制流核验。
- 只供证明的进度和剩余量须可擦除。检查简单区间遍历中是否还构造逐项的取项对象、游标包装或闭包。

### 从写范围推出保持性

先在调用点使用公开的写范围和分离证据，对正常、异常两种实际出口分别推导不受影响的观察。复合模型要核对选择路径以及所选字段、数组或区间。把不受影响的观察带过循环和回调，保留必要的分配证据。可从 `size`、`capacity`、`snapshot` 及只读遍历开始，目标示例为

```lym
public fun snapshot(): List<A> #terminating
    #reads {this.contents,this.length} #modifies {}
    #ensures { result == old(this.contents) }
```

逐条删除重复后件前，要让移走实现源码的客户证明原结论。削弱写范围保证、扩大可写区间或引入可能别名时，相应依赖必须失效。`result == old(this.limit)` 等结果保证仍由实现方明确提供。

写后恢复、换存储但保持内容、异常时维持旧分配等性质须独立证明。考虑扩展[状态契约片段](custom-contracts.md)，让多个观察的保持性按出口组合。候选写法 `#preserves {this.length, this.contents}` 表示正常和异常都保持，`#preserves throws {this.allocation}` 仅约束异常。优先尝试普通库定义，若需要语法糖再说明对入口观察的绑定。保持观察值允许中途写入，不能替代禁止写入的约束。单向蕴含 `old(this.dense) -> this.dense` 仍按原命题检查。

### Size 的执行与证明

实际长度、容量、数组游标、输出位置优先使用 `Size`，已知合法的物理位置可用 `Index<n>`。数学序列长度、累计搬移量及证明用的剩余量保留 `Nat`。证明中的 `.toNat` 不应迫使程序保存第二个计数器。

后端根据已核验的运算、操作数和表示生成整数比较、加法、截断减法及必要的容量检查。相同规则适用于普通客户程序。保持求值次数和顺序、精确自然数语义，以及 JVM 物化超过 `Int.MAX_VALUE` 的 `Size` 时的资源错误。比较最大值时不能额外物化它的后继。仅当已建立范围证据时才去掉可能失败的检查。

### 证明简化与迁移

利用 v0.1.1 的跨文件策略、带 `context` 的定理与受检父投影，复用[比较定理](../../../prelude/lym/core/SizeOperations.lymx)和[遍历规律](../../../prelude/lym/program/iteration/CollectionSpecs.lymx)。先支持从比较成功取得上下界、传递不等式、证明偏移与剩余长度，再考虑更一般的算术。生成的证据仍须通过内核核验。判定失败、未知回调或别名写入后不能沿用过期事实。区分列表逻辑下标和数组物理下标。

| 首轮程序 | 保留的算法保证 | 要消除的重复工作 |
| --- | --- | --- |
| `forEach` | 按顺序逐项调用，抛出即停止，两个出口均保持列表 | 双计数器、手写下降、可推导的保持条款 |
| `foldTotal` | 累积值等于已遍历前缀的折叠，完整结果符合公开定义 | 手写游标推进和终点换算 |
| `copyPrefix` | 两个容量可以不同，只复制有效区间，源保持，实际步数准确 | 反向游标拆分和重复的边界证明 |
| `mapInPlaceWith` | 回调失败时恰好提交成功前缀，保留本次回调的写入及原异常 | 与前缀无关的计数、存储和长度保持证明 |

随后按依赖迁移收集、追加、短路、清空、搬移与排序。重叠搬移须保持右移倒序、左移正序。由比较结果决定停止的内层循环可以保留条件 `while`。

## 验收要求

1. 保留[独立客户与变体](../../../tools/check_collections.py)的正反例，覆盖移走源码、兼容替换、摘要错配、弱契约、缓存依赖失效及恢复。区分可推导结论和实际发布的条款，记录接口变化。
2. 核对源码证明、擦除与转换、JVM 运行和字节码。覆盖零、单项、非零起点、倒序、提前退出、别名、容量边界、截断减法和资源错误。记录整数指令、大整数调用、分配与判定次数，分别说明实测结果和已证明的界限。
3. 按[性能与资源验收](../../implementation/performance-validation.md)记录完整输入的检查、编译、链接和运行成本。沿用已有基线，保留搬移、初始化及访问探针。不把参考执行列为交付条件。
