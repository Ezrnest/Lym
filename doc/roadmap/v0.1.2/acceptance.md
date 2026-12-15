# v0.1.2 验收记录

[版本计划](README.md) · [语言参考](../../language-reference/README.md) · [安装版验证](../../../tools/README.md)

[工具链清单](../../../lym-toolchain.properties)和配套 LymStdlib 使用 0.1.2。本页记录本地 alpha 候选的实测结果，未创建发行标签或对外发布。工具链随附 Prelude，安装冒烟测试使用 `0.1.0-fixture`，两个容器的[独立验收](../../../examples/verified-collections/README.md)各有隔离的库。与数学库共同使用时，项目只选择一份 LymStdlib 0.1.2。

## 运算符与计算属性合入后的候选

工具链源码为 `22dee8860`，独立的 LymStdlib 为 `d93314b`。以下结果覆盖本地构建及安装版，未生成新的联合发行压缩包。下文[解压后的运行检查](#解压后的运行检查)仍对应早期候选。各组检查有并行运行的时段，耗时用于说明本轮成本。

### 源码检查和 JVM 行为

- [字面量回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/OperatorApplicationTest.kt)核对 `c.size == 0`、`0 < select(c).size` 和前缀、中缀、后缀运算中的程序调用。试探另一侧的类型时，调用与局部绑定留在试探分支。实际生成的程序只按源码次序调用一次。把 `Size` 与类型不匹配的操作数比较仍会失败。
- [属性回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ComputedPropertyTest.kt)区分 `super.size`、`super.size()` 和显式传接收者的 `Base.size(c)`。函数值属性先读取，再调用。程序回调须持有[本次返回的证据](../../language-reference/09-state-heap-snapshots.md#只读计算属性)。[JVM 客户](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/SuperMethodJvmTest.kt)先从子类读取，再经父类引用写入同一对象，第二次读取走到回调，得到 `(0, 7)`。
- 使用 Valhalla JDK 28 预览版，运行 `timeout 900 ./gradlew releaseCheck --rerun-tasks --continue -x :assemble`，仅省去发行归档。51 个任务重新执行，用时 314.68 秒。1,766 项测试全部通过，含 286 项 JVM 集成测试和 805 项工具链测试，零失败、零错误、零跳过。
- 安装版检查器在 10.90 秒内复核 355 份随附源码，4,505 项声明各有一份 Core 证据，构造性 Prelude 的受信公理清单为空。重编译后在 512 MiB 堆上限下用[独立冷查](../../../tools/measure_cold_prelude.py)复核，用时 11.04 秒，峰值驻留量约 704 MiB。两份完整报告逐项一致，源码清单 SHA-256 为 `4e5906df943ddaa0b7b09105ecd50909da1f9625677c1d2f0cd37d954d8b7a70`。
- [增量字段检查](../../../tests/installed-toolchain/program-contracts/incremental-fields/check.py)用时 48.60 秒。替换提供方实现后，客户复用证明，执行结果由 `[9, 5]` 变成 `[8, 5]`。放宽写权限或改接别名时，缓存恢复与冷查均拒绝。
- [程序契约的十个发布项目](../../../tests/installed-toolchain/program-contracts/README.md)启用 `--maintenance` 和 `--rejections`，分三批并行运行，各用时 334.41、354.24 和 352.32 秒。13 次证明重放和 13 次 JVM 执行通过，38 个源码反例命中预期诊断。缺少第三方证明包的客户也被拒绝。

### 跨库证明与资源复核

在重编译后的安装版检查器上运行[独立审计](../../../tools/check_proof_audit.py)。下列六组覆盖[三组数学项目](../v0.1.1/acceptance.md#三组数学项目)和[用户定义的搜索策略](../v0.1.1/acceptance.md#用户自定义启发式求解器)。逐组核对客户单独交付及补齐提供方证据后的依赖与信任清单，并在同一会话中重查、新进程中恢复。共记录 39 份附件、107 个进程的资源，整组用时 248.90 秒。

```sh
checker=src/toolchain/build/install/lymc-checker/bin/lymc
python3 tools/check_proof_audit.py "$checker" build/reports/installed-toolchain/math.json \
  --jobs 2 --profile --case polynomial --case subgroup --case multiset \
  --case finiteSets --case category --case heuristic
```

会话时间包含首次检查与同进程复查。恢复时间单列。峰值驻留量取各组测得的单个子进程最大值，含堆外内存。

| 项目 | 客户源码字节 | 会话（秒） | 恢复（秒） | 峰值（MiB） |
| --- | ---: | ---: | ---: | ---: |
| 多项式 | 4,799 | 2.37 | 2.13 | 495.0 |
| 子群 | 1,887 | 2.72 | 2.43 | 455.9 |
| 多重集 | 323 | 2.62 | 2.32 | 472.3 |
| 有限集 | 5,566 | 2.07 | 1.75 | 469.9 |
| 范畴与函子 | 5,921 | 2.71 | 2.24 | 451.7 |
| 搜索策略 | 682 | 2.66 | 2.49 | 313.4 |

另用同一检查器核对 16 组工作体与契约附件和 10 组[依赖替换](../v0.1.1/acceptance.md#依赖变化与增量复验)。26 组全部通过，用时 460.24 秒。为控制多个短进程并行时的编译开销，这组使用 JVM 第一层编译，仅用于核验结果。

```sh
JAVA_OPTS="-Xmx512m -XX:TieredStopAtLevel=1" python3 tools/check_proof_audit.py "$checker" \
  build/reports/installed-toolchain/contracts-and-changes.json --jobs 3 \
  --case worker --case externalWorker --case linkedWorker --case specializedDeployment \
  --case layouts --case totalCalls --case contract --case members --case groups \
  --case measured --case mutualMatch --case indexedMatch --case relay --case exceptions \
  --case peers --case helpers --case changes --case familyReads --case branchReads \
  --case ringReads --case planReads --case solve --case rewrite --case equations \
  --case parents --case premises
```

### 容器独立客户

[列表验收](../../../tools/check_collections.py)整组用时 242.73 秒。主库冷发布 84.46 秒，独立客户编译与链接 29.67 秒，29 组运行用时 0.13 秒。兼容替换时客户的 143 个类文件保持不变。弱化后件会使旧客户重链失败，缓存复查同样拒绝。37 个错误客户及两个库端改动全部命中预期诊断，包括经别名读取列表大小时缺少读权限的[反例](../../../tests/installed-toolchain/collections/array-list/RejectedVisitRead.lym)。尾插 65,537 次时扩容 18 次，搬移 131,071 项，初始化 262,143 个槽。

[红黑树验收](../../../tools/check_collections.py)分次完成了下列检查。前两次与多个编译进程并行时，[双向链接树的内部检查](../../../tests/installed-toolchain/collections/tree-map/Audit.lym)均超过 30 秒。脚本现先检查内部表示，再启动三个独立发布进程。保持原时限和断言，内部检查编译用时 21.06 秒，运行用时 0.14 秒，结果为 `[14400, 2, 4, 1]`。

- 主库、兼容实现和弱契约实现分别用时 28.19、27.56 和 28.25 秒。前两份逻辑接口摘要相同。客户编译与链接用时 7.88 秒，10 组运行用时 0.14 秒。缓存复查拒绝弱契约，换回兼容实现后通过。
- 前两次运行均拒绝了全部 8 个库端改动。另行复核的 14 个错误客户均被拒绝。[成本探针](../../../tests/installed-toolchain/collections/tree-map/Costs.java)编译、插桩和执行分别用时 0.41、0.17 和 3.36 秒。16,384 个键按升序和固定乱序插入后，主实现单次查询最多分别读 14 和 11 个不同的页，双向链接树最多分别读 26 和 17 个不同的节点。

### 本次配套标准库

LymStdlib 按[全库冷查命令](#配套标准库)发布 280 份源码，其中 27 份容器源码与工具链示例逐字节一致。发布用时 84.43 秒，整组用时 776.41 秒。7 个隔离客户项目、33 次编译运行和 105 个反例均通过。输出目录在全部检查通过后才由同一文件系统内的临时目录改名生成，已有目录不会被覆盖。

本次全库检查使用工具链重编译前保存的增量构建。重编译前后使用同一份源码，`toolchain-0.1.2.jar` 字节有差异。重编译后的检查器和编译器均安装了上述已验收的库，逐文件核对安装结果。逻辑接口 SHA-256 为 `dbe7896fe1cbad29a7e4fd05be39aea43734211e104588f181be944c8dc922ac`，JVM 库 SHA-256 为 `92c1f6dfd2a5fb2bf4961490c6dfc934712c95924a7178367dc0e75209e279de`。

在隔离的用户目录用重编译后的工具重新检查、编译链接并执行 `examples/collections`，分别用时 1.64、3.74 和 0.11 秒。客户只选中上述接口，受信公理清单为空。删除树中绑定后，`index.size == 0 && numbers.size == 2` 成立。原列表和取回的别名都可见扩容后的内容，先前快照保持不变，结果为 `[[6], [6, 24], [6, 24], [2, 0]]`。

### 本轮未完成的复核

全量回归共用的 900 秒预算到期时，调整顺序后的树验收仍在复查库端改动。本轮没有完成 TreeMap 的旧客户 JVM 重链检查，包括字节摘要不匹配、兼容替换时客户类文件不变和拒绝弱契约。也未重跑[独立跨库快排](../../../tests/installed-toolchain/program-contracts/quicksort/check.py)。下文两项的历史结果只适用于当时的构建。新发行包的生成和解压检查留到打包时进行。

## 早期本地候选

工具链取自 `803a9a24d`，含 v0.1.1 的 `9fcfc102c`。配套 LymStdlib 取自独立仓库的 `f5cdfeb`，含该库 v0.1.1 的 `b46de67`。采用 Valhalla JDK 28 预览版。运行记录区分证明重放、执行、指令计数和阶段耗时。本版不运行参考执行器。

下列耗时、工件摘要和压缩包检查只覆盖上述两份提交及文中注明的中间构建。此后又合入了[跨库判定、运算符和集合取值器](README.md#源码与库的变化)。这些构建共用版本号 0.1.2，复核时须同时确认两仓提交和实际工件摘要。

### 工具链与 Prelude

本轮先核对 `e924d5326`，再合入 JVM 边界的修复。重建后的轻量检查器 13 个安装文件逐一相同，轻量检查器与运行器的完整 ZIP 也分别保持原摘要。因此沿用同一检查器的独立冷查和 16 组证明附件审计。JVM 编译、发布和链接使用合入修复后的构建复验。

```sh
timeout 900 ./gradlew releaseCheck --rerun-tasks --continue
./gradlew :measureColdPrelude
```

- 早期候选 `803a9a24d` 的全量回归用时 255.81 秒。57 个 Gradle 任务重新执行，1,742 项全部通过，零失败、零错误、零跳过。包含 284 项 JVM 集成测试和 783 项工具链测试。列表回调和树比较器的三方发布用例分别用时 125.27 和 31.04 秒。
- 首次全量运行 224.80 秒，有两项集成测试失败。泛型积类型已统一存储，跨库快照测试还预期专用自然数对。现核对 `Pair$OO` 的两个实际引用字段、数组描述符及调用次数。列表回调与下标遍历扩展的短名冲突用显式导入别名解决。两项单独复验 70.03 秒。修正后 1,741 项全量回归通过，用时 230.45 秒。
- 随后合入[泛型记录与变体的共享布局](../../implementation/kotlin-library.md)。当 `Batch<A>` 包含 `List<Event<A>>` 时，`Event<A>` 的共享类也进入接口核对。独立客户在两个方向上传递记录，实际链接时已移走源码和逻辑接口。[新增的回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmGenericDataTest.kt)和其他 11 项定向测试在 14.88 秒内通过。三次全量回归合计 711.06 秒，计入中间两次定向复验共 795.97 秒。
- 安装版检查器从 355 个随附源文件核对全部 4,505 项声明和相应的 4,505 份 Core 证据，构造性 Prelude 的受信公理列表为空。独立冷查限制 JVM 堆为 512 MiB，带 JFR 的进程用时 6.20 秒，峰值驻留量约 743 MiB，含堆外内存。两次的完整证据报告逐项相同，清单 SHA-256 为 `4e5906df943ddaa0b7b09105ecd50909da1f9625677c1d2f0cd37d954d8b7a70`。显式选择的公理分别检查。

### 访问权限与独立客户

- [入口位置](../../../prelude/lym/program/semantics/callable/EntryPlaces.lymx)用调用开始时的已分配对象解释读写范围。[新分配证明](../../../prelude/lym/program/semantics/callable/LinkedAllocationAccess.lymx)核对实际构造调用和返回地址。列表扩容可以初始化新数组，不能用这条规则改写入口已有的其他数组。[七项公开访问范围](array-list-optimization.md#公开读写范围)同时覆盖原地更新和扩容。
- [存储替换](../../../examples/program-contracts/replacement/use/Main.lym)在替换前抛出、替换后抛出和正常返回时分别取得容量 0、2、2。外层清理再替换时三条路径都取得容量 3，原异常的身份和最后数组的身份分别核对。客户若在异常后件改用中间数组或省略存储的写权限，检查失败。
- [单次回调](../../../examples/program-contracts/composition/consumer/Once.lym)从计数 5 起步，正常返回 6，抛出时保留同一次写入和原异常。后续无异常回调经局部别名调用，计数到 7。忽略异常前的写入或始终传入 `false` 都被拒绝。调用次数由[这两个工作体的受检控制流](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt)核对。`#noescape(f)` 约束句柄的发布，单凭它不能推出调用次数。
- [安装版独立验收](../../../tests/installed-toolchain/program-contracts/README.md)的 `replacement` 和 `once` 删除了提供方源码。各重放一份访问证书、一份终止证书和三份堆后件证书，使用的公理列表为空。四个错误客户均在预期的声明和条款处被拒绝。

运行[安装版程序契约脚本](../../../tests/installed-toolchain/program-contracts/README.md)中列出的全部十组发布客户，启用 `--maintenance` 和 `--rejections`。共 13 次证明重放和 13 次独立运行。38 个源码反例命中预期的文件、声明和诊断，缺失第三方证明包的客户也被拒绝。十组串行合计 526.68 秒，各组最长约 87 秒。以下两项的时间单位为秒。标准库的客户验收同时运行，时间仅记录本轮成本。

| 客户 | 提供方冷发布 | 客户冷查 | 证书重放 | 编译 | 链接 | 执行 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `replacement` | 8.18 | 6.41 | 2.41 | 9.38 | 0.17 | 0.10 |
| `once` | 7.87 | 6.39 | 2.42 | 8.80 | 0.17 | 0.10 |

### 增量重查与跨库快排

[增量重查](../../../tests/installed-toolchain/program-contracts/incremental-fields/check.py)用时 34.26 秒。未编辑时，提供方和客户均未重新精化或生成验证条件。在原权限内把写入的 9 改成 8，客户仍复用原证明，新程序的结果从 `[9, 5]` 变为 `[8, 5]`。放宽提供方的写范围或让客户改接引用时，使用本地恢复和从空缓存冷查都拒绝原调用。

[跨库快排](../../../tests/installed-toolchain/program-contracts/quicksort/check.py)在 512 MiB 堆上限下用时 65.74 秒。交换、分区、递归排序三个库分别用时 7.49、12.63、8.96 秒冷查并发布。客户冷编译和链接用时 9.34 秒，在共享数组上运行八组输入用时 0.11 秒。核对了原生数组写入、分区调用和证明擦除。左右递归区间分别不缩小、右递归误用左递归前的堆、分区循环回边度量不减，四个改动均被拒绝。

### 程序契约与证明附件

[泛型入口](../../../tests/fixtures/proofs/worker-evidence/contract/nested/Choice.lym)以静态证据连接值参数与索引。假设本次字段写请求可以推进，`EntryWpAt` 同时约束访问、终止和两个出口。返回传入的值或抛出传入的原异常时，写入均已发生。[客户](../../../tests/fixtures/proofs/worker-evidence/contract/used/Choice.lymx)对具体应用使用这条定理。公开证明和相应工作体的附件分别核对。

[连续调用](../../../tests/fixtures/proofs/total-calls/twice/Compose.lymx)用同一实际句柄。`composeTerminatingCalls` 要求从第一次返回的值和后态得到第二次的入口与终止条件。第一次抛出时跳过第二次调用，保留当时的堆和异常。调换工作体或实参、漏掉入口或终止条件、改变异常后件均不能完成证明。

安装版证明附件审计选取本版相关的 16 组，共用时 122.66 秒。工作体、外部证明包、嵌套调用、具体部署、数据布局、递归、异常、转发及辅助证明均通过。泛型入口在只有客户、只有提供方定理或只有工作体时分别报告缺项，要求完整证据时必须两者齐备。该组九个源码改动和连续调用的五个改动都因类型不匹配被拒绝。

```sh
python3 tools/check_proof_audit.py src/toolchain/build/install/lymc-checker/bin/lymc \
  build/reports/installed-toolchain/worker-audit.json --jobs 3 \
  --case worker --case externalWorker --case linkedWorker --case specializedDeployment \
  --case layouts --case totalCalls --case contract --case members \
  --case groups --case measured --case mutualMatch --case indexedMatch \
  --case relay --case exceptions --case peers --case helpers
```

### 两个容器的独立验收

用 `python3 tools/check_collections.py array-list` 和 `python3 tools/check_collections.py tree-map` 分别复现。每种容器的三个版本并行冷发布，各用独立的源码和缓存。先移走提供方源码，再用安装版编译、链接和执行客户。两组运行有重叠，表中记录各自通过时的耗时，单位为秒。

| 容器 | 原库冷发布 | 客户编译与链接 | 运行 | 兼容重链 | 客户类文件未改变 | 拒绝客户 | 拒绝库端改动 | 整组 |
| --- | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| [ArrayList](array-list-optimization.md) | 51.78 | 18.12 | 29 组，0.13 | 0.20 | 142 | 37 | 2 | 137.94 |
| [TreeMap](tree-map.md) | 31.58 | 9.00 | 10 组，0.19 | 0.22 | 91 | 14 | 8 | 97.59 |

[兼容变体](../../../tools/check_collections.py)将列表扩容的复制方向改成正向。树的主实现改用 `get` 判断成员，双向链接的对照实现改变查找的比较次序和右旋中两次独立写入的顺序。每对接口逐字节相同，实现摘要不同。重链后分别用 0.13 和 0.16 秒重跑原客户。在这一版的方法接口中，仅削弱 `capacity()` 或 `size()` 后件时，即使保留 JVM 描述符，两种客户仍拒绝链接。缓存中的客户分别用 3.85 和 2.14 秒拒绝弱接口，恢复兼容接口后分别用 10.73 和 2.51 秒重新检查通过。

[列表探针](../../../tests/installed-toolchain/collections/array-list/Costs.java)编译、插桩和执行分别用时 0.51、0.08、0.15 秒。尾插 65,537 次时扩容 18 次，搬移 131,071 项，初始化 262,143 个槽。长度为 0、1、257、4,097 时，`forEach` 和 `foldTotal` 各读一次底层存储，元素读取次数等于长度，`BigInteger` 调用和整数装拆箱计数均为零。每次完整遍历仍有一条 `NEW` 指令。这些计数不包含宿主回调内部，也不反映即时编译后的物理分配量。

[树探针](../../../tests/installed-toolchain/collections/tree-map/Costs.java)编译、插桩和执行分别用时 0.53、0.18、3.52 秒。16,384 个键按升序和固定乱序插入后，主实现单次查询最多分别读 14 和 11 个不同的页。[双向链接树](../../../tests/installed-toolchain/collections/tree-map/Audit.lym)另有 14,400 组五键交叉穷举，检查结果与主实现的整树证明分别记录。

本轮首次复核树时，[计数探针](../../../tests/installed-toolchain/collections/Meter.java)在 69.09 秒处报错。共享泛型节点的三个链接字段已擦除为 `Object`，原探针按 `Option` 描述符查找节点，漏计了第一次分配。`3ac7b5e2f` 改为先识别节点类并严格核对六个实例字段，找不到节点时直接报告。保留原分配及访问上限，复验升序和乱序插入 16,384 个键都恰好新建 16,384 个节点。

### 配套标准库

在配套的 LymStdlib 工作树运行以下命令。`lymc` 和 `lym` 取自本次构建，`LYM` 指向工具链仓库，`out` 是尚不存在的输出目录。

```sh
python3 tools/stdlib.py --compiler "$lymc" --launcher "$lym" \
  --compare-collections "$LYM" --cold --output "$out"
```

标准库直接收集 `stdlib/lym` 下的全部 282 份源码，选取 296 个不同的 JVM 入口。比对的 27 份容器源码与工具链独立验收的同名文件逐字节相同。对照用的双向树留在工具链示例。原选取部分模块的 189 文件构建已由这份全库构建取代。全库冷发布使用 1,536 MiB 堆上限，用时 71.19 秒。

- 七个隔离项目各自只选中同一份公开接口。数学和容器客户均没有受信公理。有限集、函子、经典逻辑、选择和外延性客户分别核对所选公理。
- `examples/collections` 在 `TreeMap<Nat,ArrayList<Nat>>` 中保存零容量的列表。客户凭公开定理证明刚写入的键可以取回原值，证明尾插成功时长度增加一，异常时长度不变。通过原引用和查得的别名依次追加最大公约数 6 和阶乘 24。检查、编译和运行分别用时 1.86、4.22、0.12 秒。实际结果为 `[[6], [6, 24], [6, 24], [2, 0]]`。旧快照保持，原引用和删除绑定时取回的列表都读到扩容后的内容。
- 完整脚本用时 442.79 秒。31 组常规示例和一组含 1,001 位系数的示例均编译、运行并核对了结果。缓冲区异常示例得到 `[3, 7, 9]`。97 个反例均按预期被拒绝。
- 逻辑接口 SHA-256 为 `5c714b0688dd5a12c5b3c067d82a682b33ed1c0db360c6d2b6883ea7c888083e`，JVM 库 SHA-256 为 `b77ce5d5cc3bc33014ae90aceb8355d22b7075c99fa3ed97c6bed9e315fea21c`。

### 解压后的运行检查

早期候选的本地压缩包 `Lym-0.1.2-alpha.zip` 收入三个工具的发行文件、标准库工件、示例项目和许可。逐一比对安装目录中的文件，在新临时目录解压后核对包内校验清单。隔离用户目录，不提供标准库源码。轻量检查器只选中上面一份接口，受信公理列表为空。检查、编译和执行分别用时 2.40、5.34 和 0.39 秒，执行结果与标准库项目一致。在解压目录中可用 Valhalla JDK 28 预览版复现。更新工具链或标准库后，须重新打包并在新目录核验。

```sh
shasum -a 256 -c SHA256SUMS
./lymc-checker/bin/lymc check --project examples/collections --json
./lymc/bin/lymc containers --project examples/collections --jar containers.jar
./lym/bin/lym containers.jar
```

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

## 列表优化前的复核

以下数据属于列表优化前的历史构建，工具链当时标记为 0.1.0。在 JDK 28 预览版环境中运行以下命令。全量回归包含安装版发行资源、依赖边界和 JVM 集成测试。两个集合的独立验收及下列证书复核单独运行。此后修正的示例和新增的 JVM 清理用例另行验证。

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

## 早期独立客户与 JVM 控制流

[契约程序的独立验收](../../../tests/installed-toolchain/program-contracts/README.md)还通过了转账、泛型容器、双向环形链表、绑定方法和独立证明包五项检查。环形链表的客户重放了插入规律和无关位置保持两项证明。删去反向链接、提前观察或调换邻居等九个错误版本均被拒绝。

[清理用例](../../../tests/fixtures/program-contracts/surface/TransactionCleanup.lym)保留两个公开后件，分别记录清理次数和内层条件判定次数。内层循环用带契约的函数封装，区分启用和禁用两种情况。内外两层在 `break` 和 `continue` 时都要执行 `finally`，清理后的值用于证明出口和回边。

[JVM 回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/MeasuredLoopHeapPostJvmTest.kt)从受检入口生成并核验 MIR，编译后直接调用生成的方法。内外两个计数各取 0 至 3，分别启用和禁用内层循环，32 组结果全部符合独立计算的次数。例如，两个计数都为 1 时，启用得到 `(6, 4)`，禁用得到 `(2, 2)`。另有四组出口检查，正常完成、提前返回和抛出原异常时，清理后的字段均从 17 变为 18。删去最后一次内层清理或禁用时的判定，均无法证明后件。

全量回归后单独运行 `./gradlew :backend-jvm:integrationTest --tests '*MeasuredLoopHeapPostJvmTest'`，含上述新增的两项测试和原有扫描测试，共三项通过，用时 15.24 秒。新增测试未计入前述 1,617 项。

## 保证边界

- 受检的 `mapTotal`、`filterTotal`、`foldTotal`、`sortTotal` 以及带指定状态协议的遍历有各自的静态保证。允许任意效果的便利入口保留重入检查，不能直接套用这些后件。
- 具名不变式按封闭类及已声明的实际依赖检查。先后修改两个同类对象须分别恢复。共享可变表示仍需显式维护协议。非逃逸检查只在同一直线执行片段内跟踪新分配的局部宿主。
- 辅助状态和堆断言可以通过共同的循环变量联系。当前堆断言不能直接依赖随回边变化的辅助见证。分组调用与运行判定的具体限制以[语言参考](../../language-reference/10-contracts.md)为准。
- [跨库布局](../../implementation/kotlin-library.md)变更时，隐藏元素的共享类也参与 ABI 核对。依赖模块私有元素类的旧包需要和中间依赖一同重新发布。
- 使用 Lym 工厂的客户通过了数组布局切换前后的重链检查。底层 JVM 构造入口 `ArrayList.$construct` 的存储参数描述符有变，直接依赖该入口的宿主代码不能据此假定二进制兼容。
