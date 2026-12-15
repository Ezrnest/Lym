# v0.1.2 验收记录

[版本计划](README.md) · [语言参考](../../language-reference/README.md) · [安装版验证](../../../tools/README.md)

以下记录对应列表优化前的验收。[列表优化及复核](array-list-optimization.md)单独记录源码、契约与生成物的变化。两个容器均由独立客户通过公开接口使用，源码在[独立发布示例](../../../examples/verified-collections/README.md)中。测试将它们安装到隔离的扩展目录。工具链的[版本清单](../../../lym-toolchain.properties)仍为 0.1.0，本文不代表已经发布了新版工具链或外部标准库。

## 七个阶段的核验范围

| 阶段 | 已核验的性质 | 证据入口 |
| --- | --- | --- |
| 1．函数签名与契约 | 按组保留实参、绑定接收者和每次实际调用的入口。两次调用之间的别名写入会改变后一次判定。分别核对前提失败和工作体抛出的异常，部分捕获后继续传播其余异常 | [分组调用](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt) · [异常转发](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/CallbackExceptionBoundJvmTest.kt) |
| 2．自定义契约与精化 | 检查命名片段、完整协议及两种出口。两次调用可复用第一次的正常后件。插入排序和选择排序分别证明有序和排列，第三方只凭公开规格推出重数保持 | [自定义协议](../../../src/toolchain/src/test/kotlin/lymc/toolchain/CustomContractTest.kt) · [两次应用](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/TotalCallbackContractJvmTest.kt) · [排序](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/SortingContractJvmTest.kt) |
| 3．对象状态 | 同类同实例化的多个可写对象分别承担恢复义务。回调按不变式所依赖的实际字段检查隔离。篡改已签发材料、漏掉一个对象的证明点或经别名发布受保护引用都被拒绝 | [不变式回放](../../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalInvariantTest.kt) · [非逃逸](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ReferencePublicationTest.kt) |
| 4．依赖状态与控制流 | 一次赋值替换容量和等长数组。循环同时维护辅助量与实际堆字段对同一个循环变量的约束。漏改任何一项都不能完成证明 | [依赖记录](dependent-state.md#索引与存储一起更新) · [循环源码](../../../tests/fixtures/program-contracts/surface/GhostLoopHeap.lym) · [回边反例](../../../src/toolchain/src/test/kotlin/lymc/toolchain/MeasuredLoopHeapPostTest.kt) |
| 5．效果和契约多态 | 组合实际回调的读写和终止要求。按本次实参、入口和退出状态核对调用。先前成功的写入和最后一次失败的写入分别可见 | [逐次访问](callable-contracts.md#遍历与回调) · [三方发布](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/ArrayListCallbackJvmTest.kt) |
| 6．容器 | 列表验证序列更新、自身追加、窗口、短路、首个中断和原地转换前缀。树验证严格键序、等价键覆盖、黑高、更新修复及有序遍历 | [列表客户](../../../examples/verified-collections/array-list-client/src/app/Main.lym) · [树客户](../../../examples/verified-collections/tree-map-client/src/app/Main.lym) |
| 7．独立发布和执行 | 删除提供方源码，编译并链接客户。替换兼容实现时客户类文件不变。削弱保证时，即使 JVM 描述符相同，旧客户链接与缓存复查都失败。还原兼容接口后复查通过 | [安装版脚本](../../../tools/check_collections.py) · [指令计数](../../../tests/installed-toolchain/collections/Meter.java) |

## 两项核心验收

**列表。** 客户用 `appendTwice` 及一次尾插得到 `[10,20,30]`，证明逐项加一再求和为 63。输入 `[10,20,30,40]` 的原地转换在第三次调用失败时，计数已为 3，原列表和别名均读到 `[11,21,30,40]`，处理器取得原异常。独立发布的回调提供方改变停止次数、异常、状态对象或额外写入时，无法建立同一协议。

[增长定理](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/Growth.lymx)从空表成功尾插的实际增长步骤推出累计搬移量至多为 `2n`，累计初始化量至多为 `4n`。显式预留另计。客户在申请扩容前核对请求和可能的倍增，证明成功后的容量不超过业务限额。当前容量 2、请求 3、限额 3 会拒绝，旧内容和存储保持。JVM 上容量从数组长度取得，列表直接保存数组。逻辑容量不另占一个记录。泛型槽仍用 `Option` 区分空位与合法空值。

**树。** [主实现](../../../examples/verified-collections/tree-map/stdlib/lym/collections/treemap/TreeMap.lym)更新一个可变根状态。黑节点与可选的左红孩子合存，沿搜索路径重建并共享未变子树。[节点与游标证明](../../../examples/verified-collections/tree-map/stdlib/lym/collections/treemap/Ranked.lymx)给出黑高 `h`、入口绑定数 `n` 和实际栈操作间的关系。任一前缀累计入栈至多 `n` 次，当前待访问帧数至多 `2h`，且 `2^h ≤ n+1`。完整遍历恰好入栈 `n` 次。删去右子树的入栈计费会使证明失败。回调自身的时间和空间另计。

[双向节点对照实现](../../../examples/verified-collections/tree-map/stdlib/lym/collections/treemap/Linked.lym)原地旋转，具有局部链接及计数后件。五个键的插入排列和删除排列交叉组成 14,400 组有限运行检查。该实现尚无与主实现同等的任意规模整树证明。

## 本轮复核

在 JDK 28 预览版环境中运行以下命令。全量回归包含安装版发行资源、依赖边界和 JVM 集成测试。两个集合的独立验收及下列证书复核单独运行。此后修正的示例和新增的 JVM 清理用例另行验证。

```sh
timeout 900 ./gradlew releaseCheck --rerun-tasks --continue
./gradlew :measureColdPrelude
python3 tools/check_collections.py array-list tree-map
python3 tools/check_proof_audit.py src/toolchain/build/install/lymc-checker/bin/lymc \
  build/reports/installed-toolchain/worker-audit.json --jobs 3 \
  --case members --case measured --case exceptions --case peers \
  --case mutualMatch --case indexedMatch --case relay
python3 tools/check_docs.py
```

- 全量回归用时 213.62 秒，1,617 项通过，失败、错误、跳过均为零。安装版核对 350 个 Prelude 源文件、4,438 项声明及对应的 4,438 份 Core 证据，信任公理列表为空。
- 独立冷查的 JVM 堆上限为 512 MiB。带 JFR 的检查进程用时 7.06 秒，进程峰值驻留量约 872 MiB。该数值含堆外内存。两次核对的发行清单摘要相同。
- 七组安装版证明附件审计合计 44.24 秒，覆盖成员、带度量递归、异常、同级调用、互递归匹配、索引匹配和转发。每组分别检查缺失实现与完整证据。

| 独立验收 | 原库冷发布 | 客户编译与链接 | 运行 | 兼容重链时未改写的客户类 | 拒绝客户 | 整组 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [ArrayList](array-list.md) | 52.17 秒 | 19.81 秒 | 28 组，0.14 秒 | 126 | 31 | 125.41 秒 |
| [TreeMap](tree-map.md) | 30.71 秒 | 7.33 秒 | 10 组，0.14 秒 | 91 | 14 | 91.49 秒 |

时长取各自通过的执行记录。每个集合的三种实现并行冷发布，整组另含重链、缓存、变体及成本核对。列表新增限额证明后，弱接口首先在 `reserveExtra` 使用旧容量时被拒绝。[单独的容量客户](../../../tests/installed-toolchain/collections/array-list/Capacity.lym)继续核验遗漏返回保证导致的后件失败。

[列表探针](../../../tests/installed-toolchain/collections/array-list/Costs.java)测得从零尾插 65,537 项时扩容 18 次，搬移 131,071 项，初始化 262,143 个槽。[树探针](../../../tests/installed-toolchain/collections/tree-map/Costs.java)在 16,384 个键上测得主实现按升序和固定乱序插入后，单次查询最多分别读取 14 和 11 个不同的页。这些计数只描述给定输入和实际执行的指令。

## 独立客户与 JVM 控制流

[契约程序的独立验收](../../../tests/installed-toolchain/program-contracts/README.md)还通过了转账、泛型容器、双向环形链表、绑定方法和独立证明包五项检查。环形链表的客户重放了插入规律和无关位置保持两项证明。删去反向链接、提前观察或调换邻居等九个错误版本均被拒绝。

[清理用例](../../../tests/fixtures/program-contracts/surface/TransactionCleanup.lym)保留两个公开后件，分别记录清理次数和内层条件判定次数。内层循环用带契约的函数封装，区分启用和禁用两种情况。内外两层在 `break` 和 `continue` 时都要执行 `finally`，清理后的值用于证明出口和回边。

[JVM 回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/MeasuredLoopHeapPostJvmTest.kt)从受检入口生成并核验 MIR，编译后直接调用生成的方法。内外两个计数各取 0 至 3，分别启用和禁用内层循环，32 组结果全部符合独立计算的次数。例如，两个计数都为 1 时，启用得到 `(6, 4)`，禁用得到 `(2, 2)`。另有四组出口检查，正常完成、提前返回和抛出原异常时，清理后的字段均从 17 变为 18。删去最后一次内层清理或禁用时的判定，均无法证明后件。

全量回归后单独运行 `./gradlew :backend-jvm:integrationTest --tests '*MeasuredLoopHeapPostJvmTest'`，含上述新增的两项测试和原有扫描测试，共三项通过，用时 15.24 秒。新增测试未计入前述 1,617 项。

## 保证边界

- 受检的 `mapTotal`、`filterTotal`、`foldTotal`、`sortTotal` 以及带指定状态协议的遍历有各自的静态保证。允许任意效果的便利入口保留重入检查，不能直接套用这些后件。
- 具名不变式按封闭类及已声明的实际依赖检查。先后修改两个同类对象须分别恢复。共享可变表示仍需显式维护协议。非逃逸检查只在同一直线执行片段内跟踪新分配的局部宿主。
- 辅助状态和堆断言可以通过共同的循环变量联系。当前堆断言不能直接依赖随回边变化的辅助见证。分组调用与运行判定的具体限制以[语言参考](../../language-reference/10-contracts.md)为准。
- 使用 Lym 工厂的客户通过了数组布局切换前后的重链检查。底层 JVM 构造入口 `ArrayList.$construct` 的存储参数描述符有变，直接依赖该入口的宿主代码不能据此假定二进制兼容。
