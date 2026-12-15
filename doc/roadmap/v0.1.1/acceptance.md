# v0.1.1 发布验收

每组用例至少有定义方和独立客户。用实际的项目入口检查源码，再用安装版发布和导入接口。涉及计算语义时单独检验定义相等和代表性执行路径，涉及定理时单独核验证书。示例记录它所检验的语言机制、实际导入、预期信任依赖和失败条件。

## 安装版首次导入 Prelude

取[商类型客户](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ModuleReplayCacheTest.kt)的 `restoresTheBundledQuotientAndReducesItsPublicLift` 中的 `Quotient.lymx`，对同一源码运行 `lymc check --work --timings --source-root sources sources/client/Quotient.lymx`。每次使用独立 JVM 和空用户缓存，保留随包发布物。环境为 Linux x86-64、4 核配额、JDK 28-ea+28、`-Xmx512m` 和默认分层编译。各取三次中位数，耗时含进程启动和客户检查。

| 安装版 | 墙钟时间及范围 | 峰值 RSS | `source-check` 线程累计分配 |
| --- | --- | --- | --- |
| `1b647e0` | 27.72 秒（26.84–27.76） | 548 MiB | 1,810 MiB |
| `8cf2c44` | 21.94 秒（13.54–22.30） | 405 MiB | 565 MiB |

两版均完成客户定理检查，公理摘要为空。新版直接读取文件作用域，计时中省去 `prelude-read-parse` 和 `prelude-scope`。另一次方法计数显示，Prelude 安装期间导入 1,690 个定理签名，未调用内核定理证明检查。该次计数不参与计时。样本较少，单次耗时波动较大。完整源码核验另用 [Prelude 冷查](../../implementation/performance-validation.md#冷热会话)。

### 发布物解码与声明安装

沿用上面的客户和配置，每轮各启动两个新进程，按旧版先行、新版先行、旧版先行的顺序交错运行。两版各三次，均恢复随包 Prelude，通过客户定理检查，显式公理为空。

| 安装版 | 墙钟时间及范围 | 峰值 RSS | `source-check` 线程累计分配 |
| --- | --- | --- | --- |
| `a4b8600` | 16.89 秒（13.74–18.26） | 339.1 MiB | 576.9 MiB |
| `28e9998` | 14.95 秒（14.48–16.66） | 270.6 MiB | 447.9 MiB |

| 阶段 | `a4b8600` 耗时 | 线程分配 | `28e9998` 耗时 | 线程分配 |
| --- | --- | --- | --- | --- |
| `prelude-decode` | 2.219 秒 | 92.6 MiB | 2.002 秒 | 66.8 MiB |
| `prelude-install` | 12.568 秒 | 464.2 MiB | 11.086 秒 | 360.8 MiB |

各列分别取中位数。分段后，普通导入核对完整载荷摘要，只为声明图构造核心项。两个图之间不再共享子项，JAR 中压缩后的 Prelude 载荷由 2,621,914 字节增至 2,835,204 字节。安装时只合并一次文件可见名，减少引用遍历、类型推断及层级比较的临时分配。线程分配是累计量，峰值 RSS 包括 JVM 占用。

另一轮同配置交错测量中，`a4b8600` 与中间版本 `99b797c` 的墙钟中位数分别为 10.55 秒和 12.26 秒，`source-check` 线程累计分配分别为 567.7 MiB 和 455.0 MiB。两轮的分配量均有下降，计时波动较大，样本不足以确定稳定的提速比例。

### 声明安装的临时分配

在同一商类型客户上比较 `6558d5f` 和 `9b312d4`。沿用上述 JVM 配置，另用 `-Xlog:gc` 记录垃圾回收。两版各运行八次，每组交换先后顺序，每次使用新进程和空用户缓存。下表各列独立取中位数。

| 安装版 | `prelude-install` 耗时 | 该阶段线程累计分配 | `source-check` 线程累计分配 | 墙钟时间及范围 | 峰值 RSS |
| --- | --- | --- | --- | --- | --- |
| `6558d5f` | 4.539 秒 | 365.7 MiB | 452.4 MiB | 6.37 秒（5.89–12.36） | 290.7 MiB |
| `9b312d4` | 4.557 秒 | 289.3 MiB | 376.3 MiB | 6.54 秒（5.62–10.71） | 312.8 MiB |

安装时复用闭包比较的临时表和当前作用域内已推断的类型，按声明记录哪些层级实参影响证明位置，并合并作用域引用扫描。八组的安装分配量均下降，中位数下降 20.9%。仅收集依赖名时省去叶节点登记，生成快照时仍按对象身份统计所有节点。两版的 `prelude-decode` 分配中位数分别为 66.9 MiB 和 67.0 MiB。

安装耗时有五组缩短、三组增加，整体冷启动未见稳定提速。新版峰值 RSS 中位数增加 22.0 MiB。GC 日志中记录的最大堆容量中位数由 168.0 MiB 增至 193.5 MiB，最后一次 GC 后的堆占用中位数从 47.5 MiB 变为 47.0 MiB。累计分配下降不能直接推出进程峰值下降。

十六次均恢复随包 Prelude，通过客户定理检查，公理摘要为空。另用新版在同一缓存上新开进程，Prelude 和客户均从缓存恢复，源码检查尝试数均为零。

### 声明安装的 CPU 时间与进程峰值

用上述商类型客户和相同的 JVM 设置交错运行八组，比较 `89ab248` 与 `b84efec`。两版 JAR 内的 Prelude 发布物逐字节相同。每次使用空缓存和新进程，关闭 JFR。在收到 `prelude-install` 起止日志时读取 Linux 的进程及线程 CPU 计数，分别统计主线程和仍在运行的 C1、C2 编译线程。整次检查的 CPU 时间和峰值 RSS 来自 `wait4`。各列独立取中位数，多线程累计 CPU 时间可以超过墙钟时间。

| 安装版 | 安装阶段 CPU | 其中主线程 | 其中即时编译 | 安装墙钟时间 | 安装线程累计分配 |
| --- | --- | --- | --- | --- | --- |
| `89ab248` | 12.58 秒 | 3.78 秒 | 8.55 秒 | 3.95 秒 | 291.3 MiB |
| `b84efec` | 11.91 秒 | 3.64 秒 | 8.10 秒 | 3.75 秒 | 259.7 MiB |

| 安装版 | 整次 CPU | 整次墙钟时间 | 截至安装结束的峰值 RSS | 整次峰值 RSS 及范围 |
| --- | --- | --- | --- | --- |
| `89ab248` | 17.21 秒 | 5.59 秒 | 260.6 MiB | 265.6 MiB（262.0–374.2） |
| `b84efec` | 16.54 秒 | 5.57 秒 | 257.7 MiB | 275.7 MiB（271.8–353.2） |

替换规则共用按绑定深度遍历核心项的循环，闭包按下标读取已检查的实参，文件共享包内可见名。八组中即时编译线程的 CPU 时间都下降，安装阶段总 CPU 时间有六组下降、一组持平、一组增加。整次墙钟时间只有两组缩短，尚未观察到稳定的启动提速。

逐次计算安装结束后峰值 RSS 继续增加的量，中位数从 4.9 MiB 变为 23.5 MiB。另取三组，在安装结束和 `source-check` 结束时读取 `/proc/<pid>/smaps`，按 `-Xlog:gc+heap+coops=debug` 给出的 Java 堆地址范围区分驻留页。新版三次堆外驻留量均增加约 11–15 MiB，其中两次堆内驻留量不变。这些快照不能确定堆外增长来自哪个 JVM 子系统。

## 编译会话、证明与 JVM 全流程

沿用上述 Linux、JDK 和堆上限。会话内记录主线程 CPU 和累计分配，独立命令用 Linux `wait4` 记录进程用户与系统 CPU 之和及峰值 RSS。各命令串行执行，CPU 和墙钟时间逐项相加，RSS 取最大值。各阶段的 `--timings` 计数可用于定位开销，不能代替进程总量。

### 连续编辑与恢复

沿用商类型客户，在安装版同一 `CompilationSession` 内检查后原样复查一次，随后将定理中两处 `7` 同步改为 `8` 至 `15`，每次改动后再原样复查。还原源码后，重新启动 JVM 并沿用同一用户缓存，确认 Prelude 与客户均恢复。原样复查九次、编辑八次，分别取中位数。

| 请求 | 主线程 CPU 中位数（毫秒） | 主线程累计分配中位数（MiB） |
| --- | ---: | ---: |
| 原样复查 | 16.75 → 6.37 | 2.03 → 0.63 |
| 改动一条定理 | 47.81 → 36.17 | 4.49 → 3.37 |

比较 `167ad44` 与 `ac801ef`。包含首次安装和上述全部复查的进程，CPU 为 22.01 → 14.53 秒，峰值 RSS 为 324 → 266 MiB。下一进程从磁盘恢复时，CPU 为 16.18 → 12.75 秒，峰值 RSS 为 241 → 218 MiB。每版各启动一组进程，进程数据只反映该组观测。此前单独比较 `167ad44` 与 `c2f5c3a` 时，首次请求 CPU 从 14.45 增至 16.59 秒，全量源码重建的墙钟时间为 28.99 → 29.17 秒。连续编辑的收益不能外推到冷查。

在同一安装版上运行[可变字段跨包回归](../../../tests/installed-toolchain/program-contracts/incremental-fields/check.py)，为检查和应用构建追加 `--timings`。首次执行、客户交换结果顺序、提供方增加一次读取和提供方更换写入值，依次得到 `[9, 5]`、`[5, 9]`、`[9, 5]`、`[8, 5]`。两次提供方改动都保留了客户的检查结果，客户定型、契约条件生成和缓存发布次数均为零。扩大写入范围、客户重定向字段两种情况，在使用缓存和 `--cold` 时均拒绝同一调用。

四次应用构建的进程 CPU 为 38.5–44.3 秒，峰值 RSS 为 507–547 MiB。其中 `host-compilation` 每次消耗 19.7–23.8 秒进程 CPU。无编辑的独立检查仍用了 16.6 秒 CPU 和 287 MiB 峰值 RSS。两次显式冷查拒绝用例各用了约 78–79 秒 CPU，峰值 RSS 约为 649 MiB。

### 发布、补证和应用构建

以 `167ad44` 为基线，分别测量逻辑发布与复核改动 `b87ba95`、JVM 后端改动 `424e9b8`。每条命令使用独立 JVM，不使用本机持久工件，保留随包 Prelude。两组均包含真实的生成和消费步骤。

- [Tree](../../../tests/installed-toolchain/formalization/provider/trees/Tree.lymx) 先发布，按发布摘要导出提供方证明，再移走提供方源码，检查[客户](../../../tests/installed-toolchain/formalization/client/customer/TreeProofs.lymx)并导出客户证明。在只含附件的目录依次验证部分证明、补证完成和缺少补证时的拒绝。
- 取[安装版用例](../../../tools/check_installed_toolchain.py)的 `IDENTITY`、`CLIENT` 和 `PRELUDE_ARITHMETIC`。用 `publish-jvm` 生成库，移走源码，检查 `client.same` 转换证明并输出 `--link-input`，用 `link-jvm` 链接并执行。另将 `arithmetic.calculate` 编译成独立应用并执行。接口、库 JAR、客户链接输入和两个应用 JAR 均与基线逐字节相同。

| 流程 | 基线 CPU / 墙钟秒 | 改后 CPU / 墙钟秒 | 基线 → 改后峰值 RSS |
| --- | ---: | ---: | ---: |
| Tree 七条命令 | 137.2 / 45.2 | 204.5 / 71.5 | 404 → 398 MiB |
| JVM 六条命令 | 108.0 / 40.6 | 130.1 / 51.5 | 553 → 540 MiB |

两条完整流程各测一轮，改后 CPU 用时增加。另在同一路径按旧、新、新、旧交错运行，提供方导出平均 CPU 为 15.8 → 14.8 秒，峰值 RSS 均值为 295 → 253 MiB。对完全相同的两份附件执行 `verify-proof NAME FILE SHA256 --with-proof FILE SHA256 --complete`，平均 CPU 为 30.4 → 25.0 秒，峰值 RSS 均值为 388 → 393 MiB。结果随批次波动，尚无稳定的全流程提速证据。

在同一源码路径下，基线和 `b87ba95` 各运行两次 `export-proof` 都遇到两种附件摘要。私有引理的依赖集合没有确定的迭代顺序。`ac801ef` 对并列依赖按名称遍历，依赖的证据仍先于使用它的证据。三个新进程导出的 `trees.mapSize` 附件摘要一致。当时私有声明名包含源码路径，跨目录导出仍可能得到不同附件摘要。该例的逻辑发布摘要保持相同。后续见[跨目录重新签发](#跨目录重新签发)。

在 `424e9b8` 上另做一轮临时实验。仅对编译器和维护命令追加 `-XX:TieredStopAtLevel=1`，应用仍使用默认 JVM。JVM 六条命令共用 57.1 秒 CPU、40.4 秒墙钟，峰值 RSS 为 473 MiB。Tree 七条命令另开启 `--timings` 后共用 58.4 秒 CPU、44.8 秒墙钟，峰值 RSS 为 342 MiB。完整补证时，独立环境的 `prelude-install` 消耗 6.76 秒主线程 CPU，两次 `proof-evidence` 合计 0.054 秒。该实验未覆盖长时间运行的编译会话，保留默认分层编译。

### 分层编译与计时开销

在 `12a9de4` 上沿用前面的安装版、4 核、JDK 28-ea 和 `-Xmx512m`，关闭 `--timings`。比较默认分层编译、仅 C1（`-XX:TieredStopAtLevel=1`）和限制编译线程（`-XX:CICompilerCount=2`）。每格依次为墙钟秒、进程 CPU 秒、峰值 RSS（MiB），均含 JVM 启动。短查的默认和 C1 各取两次均值，其余各一次。

| 工作负载 | 默认 | 仅 C1 | 两个编译线程 |
| --- | ---: | ---: | ---: |
| 商类型客户，随包 Prelude | 5.61 / 16.75 / 318 | 4.16 / 5.80 / 278 | 5.52 / 12.32 / 270 |
| 同一客户，`--cold` 从源码重建 | 23.84 / 73.79 / 657 | 29.90 / 40.61 / 567 | 27.85 / 67.76 / 616 |
| 同一会话交替编辑和原样复查各 2,000 次 | 39.92 / 82.76 / 444 | 33.23 / 37.35 / 275 | 44.84 / 85.83 / 418 |
| 构建 `arithmetic.calculate` 应用 | 14.75 / 38.70 / 555 | 11.34 / 16.75 / 472 | 12.98 / 27.75 / 523 |

连续编辑同步替换定理两处数字，每次确认只重建客户，原样复查时复用客户。每批 80 对请求，末五批墙钟中位数依次为 1.125、1.140、1.595 秒。三份应用 JAR 逐字节相同。仅 C1 节约了短命令的 CPU，但源码重建接近[安装版用例](../../../tests/installed-toolchain/program-contracts/incremental-fields/check.py)的 30 秒上限，保留项目默认设置。

在 `3415b7d` 上按关、开、开、关的顺序执行商类型客户短查，每次新建空用户缓存。关闭和开启 `--timings` 时，墙钟均值分别为 5.29 和 5.33 秒，进程 CPU 均值为 15.58 和 15.86 秒。样本不足以断言固定开销。用 `javap -c -p` 核对 `CompilationSession.compile`，`ModuleSources` 构造调用点从四处降为一处。对同一客户与 Tree 两份附件做完整复核，读取和证据核验各输出一对起止记录，标准输出逐字节相同。

### 大型证明中的闭包比较

[局部绑定回归](../../../src/kernel/src/test/kotlin/lymc/core/ClosureConversionTest.kt)中的两个 `Pi` 在一个参数上需要代入外部实参。另一个参数是共享的 `F` 应用链，只使用当前变量。以比较器已有的步数计数，对比 `12a9de4` 和 `77471a6` 的内核，保持外部实参、层级和深度限制相同。

| 共享链深度 | 原比较器 | 识别子项依赖后 |
| --- | ---: | ---: |
| 1 | 30 步 | 19 步 |
| 64 | 408 步 | 19 步 |
| 1,000 | 776 步后转交通用转换 | 19 步 |

单次比较上限为 32,768 步，深度上限为 128。回归另用 24 步检验共享链，并拒绝错误的外部实参、取值不同的局部绑定。这里的步数只衡量闭包比较，整条命令还包括证书构造和内核检查。

### 完整契约快排的检查上限

在 `77471a6` 的安装版上，先取[局部定义回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/StableMutableStateTest.kt)中的 `bounds` 源码，增加 `public fun main(): Nat #nothrow { return caller(7) }`。用 `lymc --main bounds.main --jar bounded.jar Bound.lym --timings` 编译，`lym bounded.jar` 返回 `7`。该例覆盖通过静态前提构造下标、在有下降量的循环中引用其字段及执行生成的代码。

使用同一 JVM 设置和空用户缓存，运行[完整契约快排](../../../examples/program-contracts/README.md#完整契约快排)的 `lymc sort --project examples/program-contracts/quicksort --jar quicksort.jar --timings`。单次构建达到 180 秒上限时仍在 `source-check`。含终止清理的墙钟为 180.26 秒，进程 CPU 为 283.08 秒，峰值 RSS 为 709 MiB。未进入宿主编译，未验证排序输出。随包 Prelude 解码和安装分别耗时 0.85 和 3.86 秒。

构建期间用 JDK 在进程外读取三次主线程栈。前两次在 `completionPointSaver` 保存分支证书时进入 `checkTheorem`，栈中出现了应用项的依赖类型比较和记录的逐字段比较。第三次在 `certifyCompletion` 安装根证书时进入同一核验入口。这些采样只能定位后续排查位置。另用[分区回边反例](../../../tests/installed-toolchain/program-contracts/quicksort/check.py)将一次递增改为原地赋值，`--cold` 在 33.44 秒后按预期拒绝该处的下降义务。

### 大型循环证书的核验与执行

同一个[完整契约快排](../../../examples/program-contracts/README.md#完整契约快排)项目沿用上面的构建命令。每次启动独立安装版 JVM，用户缓存为空，保留随包 Prelude。使用 Linux x86-64、4 核配额、JDK 28-ea+28、默认分层编译和 `-Xmx512m`。每个版本测量一次，另用进程外采样定位核验路径。

| 版本 | 源码检查墙钟 | 检查主线程累计分配 | 宿主编译墙钟 | 完整构建墙钟 | 构建进程 CPU | 构建峰值 RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `77471a6` | 180 秒内未完成 | 未取得 | 未进入 | 超时 | 已用 283.08 秒 | 截止时 709 MiB |
| `3f451f4` | 142.70 秒 | 62.19 GiB | 8.36 秒 | 152.30 秒 | 270.93 秒 | 867 MiB |
| `b5d8969` | 44.27 秒 | 8.05 GiB | 7.70 秒 | 53.52 秒 | 116.47 秒 | 848 MiB |

`3f451f4` 保留 η 展开时的已核验类型信息，停止记录投影对接收者的循环比较，避免对弱头归约前后未变的应用重复比较。`b5d8969` 将固定输入留在原作用域，循环入口、各条不变式及回边的证明只需引用实际携带的状态。独立核验仍检查捕获、状态类型、入口及回边证据。两次完成的构建相比，主线程累计分配减少约 87%，峰值 RSS 减少约 2%。最早一轮在源码检查时终止，不能用它估计完整构建的峰值。

两份 JAR 逐字节相同。分别用 `lym quicksort.jar` 执行，两次均用时约 0.19 秒。按[安装版用例](../../../tests/installed-toolchain/program-contracts/quicksort/check.py)逐项核对八组数组，包括空区间、重复元素、逆序和区间外的哨兵值。

在 `b5d8969` 上另用 `lymc check --project examples/program-contracts/quicksort --cold --json --work` 验证源码重建。含 Prelude 在内的 11 个模块全部从源码检查，无复用、无缓存恢复，信任摘要为空。墙钟 61.29 秒，进程 CPU 126.08 秒，峰值 RSS 719 MiB。该次运行与 JVM 集成测试部分重叠，仅用于核对冷查能否在时限内完成。分区回边反例仍准确拒绝了未递增扫描位置的分支。

## 首个跨包用例

### 已有的安装版记录

[验收脚本](../../../tools/check_installed_toolchain.py)包含以下可重复使用的项目。下表给出脚本要核对的结果，便于在接口格式变化后重跑。历史记录只适用于当时的工具链和发布物。

| 项目 | 提供方与客户 | 需要观察的结果 |
| --- | --- | --- |
| Fold | 发布 [Monoid 与折叠定理](../../../tests/installed-toolchain/formalization/provider/algebra/Monoid.lymx)和[泛型策略](../../../tests/installed-toolchain/formalization/provider/strategies/Apply.lymx)，移走提供方源码。[客户](../../../tests/installed-toolchain/formalization/client/customer/Fold.lymx)调用 `@applyTo<List<Nat>>` 和 `@applyTo.{0}<List<Nat>>` | `customer.explicitUniverse` 重放列出 `opaque=[algebra.monoidFoldAppend]`。`customer.selectedFoldResults` 通过 `refl` 核对 `(5,6)`，`opaque=[]`、`axioms=[]` |
| Tree | 提供方先从[源码](../../../tests/installed-toolchain/formalization/provider/trees/Tree.lymx)重放 `trees.mapSize`，再发布并移走源码。[客户](../../../tests/installed-toolchain/formalization/client/customer/TreeProofs.lymx)核对叶节点归约、节点方程与映射保持大小 | 提供方重放的 `opaque` 和 `axioms` 都为空。`customer.preservedSize` 的 `opaque=[trees.mapSize]`、`axioms=[]` |
| Finset | 依次发布多重集与有限集，移走两端源码。[运行客户](../../../tests/installed-toolchain/finite/client/Run.lymx)只用薄接口编译，凭两个 JVM 库链接 | [两种顺序](#多重集与有限集)的成员与基数检查结果和实际运行一致。拒绝用经典选择提供运行时判定 |

Fold 首轮记录使用透明策略，后续已改用不公开计算方程的入口及私有辅助函数和数据类型。泛型幺半群推广到 `Type u` 后，安装版还调用 `@applyLaw` 验证抽象字典、自然数加法和乘法的右单位律，用 `@fromGroup(foldRules)` 验证拼接律。[验收脚本](../../../tools/check_installed_toolchain.py)逐项核对十个拒绝例的诊断和位置，覆盖层级实参数量错误、证明实参类型错误、误用另一种运算、给错载体、字段不存在、全称目标中误用左单位律、对非绑定器目标请求抽象、搜索时未选用规则、同时启用加法和乘法后省略字典、客户导入私有的 `planFor`。

另有一次以 LymStdlib `a98184f` 的幺半群、列表算法、折叠与自然数实例签发临时扩展的记录，客户通过项目清单选择扩展，并从另一个库取得策略。

### 泛型折叠的 JVM 入口

[跨库回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmNestedDictionaryTest.kt)只为上表的 `algebra.monoidFold` 签发一个泛型 JVM 入口。客户分别构造自然数加法、自然数乘法和布尔列表拼接的幺半群。父记录保留二元运算，外层保留单位元，三条定律均擦除。客户先用 `refl` 核对一个具体输入，再用独立接口编译，移走客户和提供方源码及薄接口后链接。输入 `(2, true)` 得到 `([5, 6, 0, 1], [true, false, true])`，输入 `(0, false)` 得到 `([3, 0, 0, 1], [false, false, true])`，其中后两个自然数是两种空折叠的结果。

一次外部兼容性试验使用 LymStdlib `a98184f` 的六份代数源码及列表算法。原始源码的 `fun <A> name` 被现行语法拒绝。在临时目录调整泛型与接收者、参数分组和运算符声明，推广结构层级并补齐半环定律后，用 `publish-jvm --stdlib-source` 选择 `lym.math.algebra.fold.monoidFold`。冷查 4.94 秒，宿主编译 1.18 秒，整次发布 6.34 秒。客户通过项目清单选定临时扩展，重用折叠拼接律和分配律，用本地全函数构造实例。检查 1.10 秒，编译链接 2.70 秒，启动 0.47 秒，输出 `(5, 6)`，公理摘要为空。此项仅记录迁移前的兼容性试验。

### 首批标准库源码

Lym `9199940bd` 与 LymStdlib `a9492fc` 在本地通过 `publish-jvm --stdlib-source` 一同检查 60 份源码，选用 43 个 JVM 入口。源码检查 15.78 秒，宿主编译 2.31 秒，发布命令合计 18.63 秒。独立的 `examples/math` 客户只使用发布目录。项目检查 1.73 秒，接口摘要匹配，公理摘要为空。整数入口编译 3.45 秒，运行 0.11 秒，输出 `[-1, -12, -7, 4, 1]`。错误的多项式交叉项和错误的减法符号均被拒绝。其余入口在各自迁移时分批验证，尚未做本次整版回归。

使用 Lym `463c7552c` 的工具链与 LymStdlib `e94ec6e` 再次验证上述 60 份源码和 43 个 JVM 入口。半环和幺半群采用普通值字段，代数和序结构按字段名构造。发布耗时 13.16 秒。独立客户通过 `tools/stdlib.py --verify` 只加载该次发布的接口和 JVM 库，检查耗时 1.54 秒，接口摘要匹配，无新增信任项。下表给出同一轮六个入口的结果。并行核验了安装版折叠用例，耗时只作本地记录。

| 入口 | 编译（秒） | 运行（秒） | 结果 |
| --- | ---: | ---: | --- |
| `integers` | 3.17 | 0.10 | `[-1, -12, -7, 4, 1]` |
| `algebra` | 3.13 | 0.09 | `((5, 6), 25)` |
| `binary` | 3.23 | 0.11 | `([false, true, true, false], [false, true, false, true])` |
| `numerals` | 4.01 | 0.11 | `[false, true, false, true]` |
| `order` | 3.78 | 0.12 | `([true, false, true], ((2, 5), (5, 2)))` |
| `arithmetic` | 4.21 | 0.10 | `([6, 6, 0, 120], (4, 3))` |

客户检查、编译、运行与 13 个拒绝例共 46.50 秒。移除 [自然数映射](math-library.md#泛型数字与代数分层) 的局部转换后，返回 `Nat` 值的表达式无法满足任意 `A` 的预期类型。其余拒绝例覆盖实例歧义、缺失证明、依赖索引不符和错误的计算结果。

旧 `lym.proof.plan.intindex` 的 `indexComparisons` 规则组在构造 `ProofAction.solve` 时未能解析，未列入上述 60 份源码。迁移与发行验收仍在进行。

同一份临时标准库由另一个客户用顶层 `val` 构造两种实例，检查、编译链接和启动分别用时 1.16、2.85 和 0.09 秒，也得到 `(5, 6)`，公理摘要为空。仓库内的跨库回归另把 `algebra.NatAddition`、`algebra.NatMultiplication` 和 `algebra.monoidFold` 一同发布。客户只把两种导入的值放入一个私有二元组，通过相应的上下文做两次折叠。输入 3 和 0 分别得到 `(5, 6)` 和 `(2, 0)`。

[安装版](../../../tools/check_installed_toolchain.py)直接选取[原客户](../../../tests/installed-toolchain/formalization/client/customer/Fold.lymx)中的顶层值 `customer.foldChoices` 作为 JVM 入口。用 `refl` 证明结果后，从原源码生成独立链接输入。另从同一份提供方源码签发两个 JVM 库，核对二者的逻辑接口摘要都等于检查器发布的摘要。移走双方源码和所有接口文件，只给出折叠函数和加法字典时，链接明确指出缺少 `algebra.NatMultiplication`，没有生成应用。改用还含乘法字典的库，链接成功。移走实现库再启动应用，输出 `(5, 6)`。

本次共 32.00 秒，包含提供方和客户的证明重放、十个源码拒绝例和 JVM 验收。两个 JVM 库发布分别为 2.45 和 2.47 秒，客户编译 2.64 秒，拒绝缺项 0.12 秒，完整链接 0.13 秒，启动 0.09 秒。此处比较同一声明的已证计算结果和具体执行，未建立 JVM 编译链的普遍正确性。

### 泛型数字与跨库派生

Lym `0c3e5d87e` 通过 1 项分层检查、16 项前端测试和 49 项工具链测试，含编译、安装共 25.77 秒。[规则加载](../../../src/toolchain/src/test/kotlin/lymc/toolchain/AttachedInstanceTest.kt)核对别名、撤销、添加竞争规则和篡改的来源记录。[字面量](../../../src/toolchain/src/test/kotlin/lymc/toolchain/NaturalLiteralTest.kt)覆盖负号、精确索引、内建范围和效果调用。[运算输入](../../../src/toolchain/src/test/kotlin/lymc/toolchain/LiteralOperatorInputTest.kt)覆盖两侧数字、异构输入、已知类型与歧义。[共同来源](../../../src/toolchain/src/test/kotlin/lymc/toolchain/DerivedNumeralTest.kt)在删除提供方源码后重放证明，验证沿父角色取得的运算与派生运算均不能使用冲突的数字解释。

LymStdlib `e5967b5` 使用本轮工具链发布 61 份源码、47 个 JVM 入口，耗时 12.61 秒。独立客户只加载已发布的接口和 JVM 库，接口摘要匹配，无新增信任项。分批检查七个执行入口与十六个拒绝例。下表前三行是最后一次 `tools/stdlib.py --verify` 复查的数据，客户检查用时 1.63 秒，连同六个拒绝例共 21.27 秒。后四行来自此前同一份库的分批检查。

| 入口 | 编译（秒） | 运行（秒） | 结果 |
| --- | ---: | ---: | --- |
| `numerals` | 3.42 | 0.09 | `([false, true, false, true], [false, true, true, true])` |
| `integers` | 3.65 | 0.10 | `[-1, -12, -7, 4, 1, -5, 7, 42, 17]` |
| `large` | 3.03 | 0.10 | `65537` |
| `binary` | 3.69 | 0.09 | `([false, true, true, false], [false, true, false, true])` |
| `algebra` | 3.46 | 0.09 | `((5, 6), 25)` |
| `arithmetic` | 3.51 | 0.09 | `([6, 6, 0, 120], (4, 3))` |
| `order` | 3.61 | 0.09 | `([true, false, true], ((2, 5), (5, 2)))` |

`numerals` 分别用异或与析取解释加法，二的取值不同。客户证明了零、一、二的归约式和两组布尔结果。多项式策略证明了 `2 * x + 0 == x * 1 + x` 和 `3 * x == x + (x + x)`，并保留带自然数参数的普通函数项。错误系数、同层两个半环和移除普通自然数转换的程序均被拒绝。

**大数的证据范围**　`integers` 的具体结果含泛型构造的 17，已有 `refl` 证明。用同一方法直接归约泛型构造的 65537 时，检查进程耗尽了 1536 MiB 的堆空间。单独的 `large` 入口验证了跨库传值和 JVM 计算结果，当时尚未验证该等式的大数归约。后续结果见[自然数映射和紧凑系数](#自然数映射和紧凑系数)。

### 接口运算符和派生成员

Lym `2539bc02f` 的定向检查覆盖[直接运算与投影校验](../../../src/toolchain/src/test/kotlin/lymc/toolchain/InterfaceOperatorTest.kt)、[派生定义和证明](../../../src/toolchain/src/test/kotlin/lymc/toolchain/DerivedMemberTest.kt)及[已选来源与目标输入联合推断](../../../src/toolchain/src/test/kotlin/lymc/toolchain/InstanceInputTest.kt)。联合运行的 1 项分层检查、35 项前端测试和 68 项工具链测试通过。移走提供方源码后，客户仍能导入接口别名，调用继承的派生方法并重放证明。篡改派生成员的元数或把不合法的运算符标记附在投影上，即使重新编码并计算摘要，装载时也会拒绝。[示例中的 Sum](interface-members.md) 另用安装版独立检查，空缓存进程发布成功，下一进程从缓存恢复，信任摘要为空。

LymStdlib `bbb214f` 使用配套工具链的 `544945376` 发布 61 份源码、42 个 JVM 入口，耗时 12.81 秒。发布标识为 `f0b46e0b55c48c6969e7c01c3cf325e8851a5131523a371a97954d02b6e86939`。通过 `tools/stdlib.py --verify` 让独立客户只读取发布物。分批复核了上表七组计算和 19 个不同的拒绝例，包括把两个幺半群同时用于折叠、覆盖派生减法和缺少非零证据。构造半环时省去右单位律，构造加法幺半群时仍将 `s.addZero` 整项传入。

最终安装版 `2539bc02f` 再次读取同一份发布物。独立客户检查用时 1.86 秒。`algebra` 编译和运行分别用时 3.36、0.09 秒，`binary` 分别用时 3.54、0.09 秒。两组结果与上表一致，关联的 8 个拒绝例也通过。本轮未做全量回归。

### 幂运算、序关系与跨库记号

Lym `f14c5800e` 通过 1 项分层检查、77 项前端测试和 67 项工具链测试，安装和联合验证共用时 25.53 秒。随后在同一实现上补入两个拒绝例，重跑的 14 项工具链测试通过，用时 11.46 秒。两批合计 147 项不同的检查。安装版另用 1.29 秒检查[关系判定示例](../../language-reference/13-formal-declarations.md#关系运算符与判定)和同时使用 `@`、`**`、`⊗⊗` 的等式证明，公理列表为空。未运行全量回归。

- [解析](../../../src/frontend/src/test/kotlin/lymc/frontend/OperatorSyntaxTest.kt)覆盖右结合的 `^`、负号、`**`、同行中缀 `@` 和连续 Unicode 符号。[跨库查找](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ImportedOperatorTest.kt)覆盖移除源码后的导入、语法冲突、包内及导入的优先级变化和旧缓存失效。
- [关系判定](../../../src/toolchain/src/test/kotlin/lymc/toolchain/RelationOperatorTest.kt)检查接口签名、固定实现、判定接收者和有序计算的操作数。对调或固定操作数、借用另一个序的判定、保留两个同级判定均失败。篡改已发布判定方法所关联的关系后，即使重新编码并计算摘要，装载也会拒绝。

使用整合后的安装版重新发布 LymStdlib `32fabe0`，62 份源码、47 个 JVM 入口，发布用时 9.53 秒。逻辑库与 JVM 库和上一轮同源发布逐字节一致。8 个客户程序和 24 项不同的拒绝例分批通过。最终安装版使用 `tools/stdlib.py --verify` 选取下列两组客户及其 7 项拒绝例复核，客户检查用时 1.63 秒，无新增信任项。

| 客户 | 编译 | JVM 运行 | 实际结果 |
| --- | ---: | ---: | --- |
| `powers` | 3.36 秒 | 0.09 秒 | `([1, 8, 512], [-4, 4, 512])` |
| `order` | 3.46 秒 | 0.08 秒 | `([true, false, true, true, true, false, false, true], ((2, 5), (5, 2)))` |

`powers` 以自然数验证 `2 ^ 0`、`2 ^ 3` 和 `2 ^ 3 ^ 2`，以整数验证 `-2 ^ 2`、`(-2) ^ 2` 和未显式标注的幂链。`order` 对 5 和 2 计算四种比较及正序、逆序的上下界。客户还在同一个自然数类型上分别证明零是通常序的最小元和整除偏序的最大元。[设计与使用](relation-operators.md)

### 自然数映射和紧凑系数

Lym `6b2d94938` 与 LymStdlib `6481d82` 采用[同一个自然数映射](literal-instances.md#计算和证明)。标准库证明了任意半环上的 `fromNatZero`、`fromNatOne`、`fromNatAdd` 和 `fromNatMul`。多项式证明通过这组定理合并系数。内核在[替换中保留共享](../../implementation/checked-source-sharing.md#内核替换中的共享)，并让具体记录的[字段投影](../../../src/kernel/src/test/kotlin/lymc/core/ProjectionConversionTest.kt)先归约，避免为比较正规形而求值记录中的原表达式。两项改动都沿用原有的定义相等规则。

此前在 1536 MiB 堆上耗尽内存的 `largeLiteral<Int>(IntSemiring) == 65537` 现在用 `@exact(refl)` 通过检查，改为 `65536` 则被拒绝。加入大系数后，客户检查一度超时。调整投影比较顺序后，独立客户在同样的堆上用 2.05 秒检查完整项目，接口摘要匹配，信任摘要为空。安装版发布 62 份源码和 47 个 JVM 入口，用时 8.68 秒。逻辑库的 SHA-256 为 `a5bfc4245da310bb6d9a16dc1d471ed455072e3bc8d97592869a082a5faeaa30`。

| 客户入口 | 编译 | JVM 运行 | 实际结果 |
| --- | ---: | ---: | --- |
| `integers` | 3.82 秒 | 0.09 秒 | `[-1, -12, -7, 4, 1, -5, 7, 42, 17]` |
| `large` | 3.33 秒 | 0.09 秒 | `65537` |
| `numerals` | 3.58 秒 | 0.09 秒 | `([false, true, false, true], [false, true, true, true])` |
| `wide` | 3.74 秒 | 0.27 秒 | `(false, true)` |
| `powers` | 3.79 秒 | 0.09 秒 | `([1, 8, 512], [-4, 4, 512])` |

`tools/stdlib.py --verify` 选取前三个入口和九个拒绝例。首次生成的 `wide` 样例中，行首的括号被解析为上一行的调用。为结果加上局部绑定后，用同一份发布物单独复查该样例及其拒绝例。它在异或半环上计算两个相邻的万位数，并在任意交换半环上证明 `c * x + x == (c + 1) * x`，其中 `c` 和右侧系数均直接写为 1001 位数字。把右侧末位从一改成零后，`@ring` 失败。幂运算复用同一套二进制计算，另行核对入口和三个拒绝例。三批用时分别为 31.92、6.10、12.10 秒，共覆盖 13 个拒绝例。

编译器定向检查覆盖 1 项分层检查、85 项前端测试、183 项内核测试、13 项 JVM 后端单元测试、2 项 JVM 集成测试和 32 项工具链测试。最终安装与联合检查在 55.31 秒时达到本批时限，剩余工具链测试单独重跑用时 28.01 秒，全部通过。未做全量回归。

- [十进制和缓存恢复](../../../src/toolchain/src/test/kotlin/lymc/toolchain/NaturalLiteralTest.kt)检查类型索引和取值相等、定宽越界和恢复前后的接口摘要。[跨库派生](../../../src/toolchain/src/test/kotlin/lymc/toolchain/DerivedNumeralTest.kt)移走提供方源码后重放 10001 位索引的证明，改动末位后拒绝。
- [JVM 发布和执行](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmIntegerConstantTest.kt)用十进制 120412 位的 `2 ^ 400000 + 17` 检查分块、正负值和同一发布物内跨包复用。这里验证的是内建大整数的装载和执行，泛型半环的运行用例见上表。

### 向量、矩阵、映射和整数下标

Lym `c8d9534c1`、LymStdlib `d2427f0`。安装版按 `tools/stdlib.py` 的清单调用 `publish-jvm --cold`，从源码检查 Prelude，发布 71 份库源码、70 个 JVM 入口，用时 14.71 秒。逻辑接口的 SHA-256 为 `81fd756d9ad43b726694893951b53b834c48fc9edeb7992c9f4ff50e989639c9`，JVM 库的 SHA-256 为 `2a1398b2c96004cb8cb61366fee52e288ad7ad014545a346da5d6c77efdc006d`。

独立客户只安装本次发布的接口、JVM 库和清单。运行 `tools/stdlib.py --verify DIR --case linear --case maps --case indices`，检查项目用时 2.11 秒，接口摘要相符，信任摘要为空。连同下列三次编译、运行及 12 个拒绝例共 35.11 秒。

| 入口 | 编译 | JVM 运行 | 实际结果 |
| --- | ---: | ---: | --- |
| `linear` | 3.67 秒 | 0.09 秒 | `[5, 14, 8, 17, 2, 0, 0]` |
| `maps` | 3.81 秒 | 0.09 秒 | `([10, 30, 20, 0], [false, true, true, false])` |
| `indices` | 3.65 秒 | 0.07 秒 | `[30, 20, 40]` |

- [线性代数](math-library.md#向量矩阵和集合)在任意半环上证明矩阵乘零向量和首项公式。客户将两行 `[1, 2, 3]`、`[4, 5, 6]` 分别与 `[2, 0, 1]` 作点积，再对矩阵逐项加一，凭长度等式搬运输入后重算。最后三项核对零列矩阵结果的长度和末项、零行矩阵结果的长度。错配列数、从空向量取末项、用反向等式搬运和改错结果均被拒绝。
- 映射与集合的反例包括覆盖后仍读取旧值、缺少相等判定的正确性证明、把反向的不等证明直接交给定理，以及丢失已插入的成员。
- `@indexBounds()` 和 `@indexBoundsWithin(span)` 由库内的证明计划组合公开算术定理。客户显式导入 `lym.math.int.order.*`。检查器拒绝下界方向错误、后继没有足够余量、允许偏移等于切片长度和错传切片长度。策略按层尝试算术规则，单条分支至多使用 24 层，候选的前提无法全部闭合时回退。原先在库函数体中引用私有规则组的失败见[首批标准库源码](#首批标准库源码)。

同一发布物另用 `--case large --case algebra` 复查[自然数映射和紧凑系数](#自然数映射和紧凑系数)与幺半群折叠。客户检查用时 2.11 秒。编译和运行 `large` 分别用时 3.25、0.08 秒，得到 `65537`。`algebra` 分别用时 3.86、0.13 秒，得到 `((5, 6), 25)`。自动生成的 `wide` 分别用时 3.38、0.25 秒，得到 `(false, true)`。连同 11 项拒绝例共 31.96 秒。

联合安装与定向回归用时 30.47 秒，覆盖 1 项分层检查、51 项前端测试、31 项程序安装与布局测试、16 项中间表示校验、10 项 JVM 集成测试和 19 项工具链测试，合计 128 项通过。[自然数索引推断](../../../src/toolchain/src/test/kotlin/lymc/toolchain/NaturalLiteralTest.kt)覆盖后继匹配、零、重复约束、超大索引和有状态调用。[等式搬运的独立发布](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmProofProjectionTest.kt)覆盖移走提供方源码、错误实参替换、缺少索引数据和布局不符。本批未做整版回归。

### 线性代数、范畴与有限集

以下为 LymStdlib 分步迁移的安装版记录。每行按该次提交的 `tools/stdlib.py` 清单冷发布。客户仅安装接口、JVM 库和清单。表中列出独立客户入口的编译时间、JVM 运行时间与结果。通用规律另由库中定理证明。[线性代数与范畴](math-library.md#线性代数与范畴) · [有限集与判定](math-library.md#有限集与判定)

| LymStdlib | 入口 | 冷发布 | 编译 | JVM | 实际结果 |
| --- | --- | ---: | ---: | ---: | --- |
| `f5ac427` | `coordinates` | 16.20 秒 | 3.61 秒 | 0.09 秒 | `[5, 5, 2, 4, 10, 3, 0]` |
| `8c7a778` | `products` | 24.90 秒 | 3.89 秒 | 0.10 秒 | `[14, 32, 32, 77, 18, 6, 2, 3, 0, 0]` |
| `a7cde6d` | `spaces` | 25.41 秒 | 4.45 秒 | 0.10 秒 | `([46, 109, 3, 12], [true, false, true, false])` |
| `db1f344` | `kernels` | 28.64 秒 | 4.24 秒 | 0.12 秒 | `[true, true, false, false, false, true]` |
| `6b9f48f` | `squares` | 26.36 秒 | 4.47 秒 | 0.11 秒 | `([1, 0, 1, 1, 2, 0], [-1, -1])` |
| `112c73f` | `categories` | 26.76 秒 | 4.02 秒 | 0.10 秒 | `[1, 4, 7, 16]` |
| `5575b2a` | `bags` | 27.25 秒 | 3.74 秒 | 0.09 秒 | `([3, 0], [true, false, false])` |
| 同一发布物 | `finite` | 同上 | 3.09 秒 | 0.09 秒 | `([2, 2, 3, 1, 4], [true, false, true, false])` |

- 坐标与矩阵乘法覆盖零行、零列和空内维，拒绝交换坐标、错传结果宽度和把空和改成非零值。空间、核与方阵的反例包括把异或换成逻辑或、传入核外的向量、对调乘法因子和把方阵数字填在非对角位置。
- 普通数学客户的信任摘要为空。矩阵范畴客户交换复合端点、错用恒等函子、漏掉转置均失败。单独检查 `examples/functor` 时，`ComponentExtensionality` 由 `lym.logic.extensionality.function.funExt` 提供，信任摘要只含这一项，换成自反性证明会失败。
- Lym `acc272afe` 和 LymStdlib `5575b2a` 冷发布 98 份源码、110 个 JVM 入口。逻辑接口和 JVM 库的 SHA-256 分别为 `5722f6bb5e993e2370561754bfa747e6c5de180e748627d27124be4211f5441b` 和 `fd0c5ef01cfcf5cf7b84249fe95376945c2da699a400621ab9d028745ee0fc7e`。以 `--verify DIR --case bags --case finite` 检查两个客户用时 2.30 和 1.44 秒，含编译、运行和六个拒绝例共 20.40 秒。有限集客户只依赖 `lym.logic.extensionality.propExt` 和 `lym.quotient.quotSound`。误删重复元素、改错两个成员查询、换序时丢失成员、重复插入导致基数增加和漏传商相等证据均失败。
- 由上述客户发现并修复的编译问题覆盖[单字段泛型记录](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmNestedDictionaryTest.kt)、[私有证明与等式重写](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ThinLibraryInterfaceTest.kt)、[依赖实参与父投影](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ContextParentTest.kt)及[有状态调用的返回值](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmScopedInstanceTest.kt)。两次调用计数器分别取回 `7` 和 `8`，最终计数器为 `9`。第二个调用给先写出的匿名函数提供类型线索。

### 标准库全量源码与质数客户

Lym `9476e46ed` 与 LymStdlib `8a8e780` 在隔离环境中用安装版 `publish-jvm --stdlib-source .` 冷发布全部 253 份源码，选取 239 个 JVM 入口，用时 32.64 秒。逻辑接口和 JVM 库的 SHA-256 分别为 `59a08de1a6fab94905927e9776e3a47ddb0a3cbd9deaf1543b6a1d816d3f2b71` 和 `10e8185c49f93daacec9c8950463acb802206360ea88e372090070504f21c6b8`。工具链版本号仍为 0.1.0。

- `leastFactorCorrect` 证明最小非平凡因子的整除性与最小性，试除只在候选的平方严格大于输入时提前结束。由阶乘的整除性推出 `euclidPrime(n)` 大于 `n`，并用其最小因子性质证明它是质数。`infinitePrimes(n)` 只接受自然数参数。
- `tools/stdlib.py --verify DIR --case primes` 共 14.86 秒。独立数学客户检查 2.79 秒，编译 4.47 秒，执行 0.10 秒。客户核验了 `leastFactor(49) == 7` 和 `Prime<13>`，信任摘要为空。`euclidPrime(5)` 返回 11。颠倒上界、把 49 的最小因子写成 49、用判定结果证明 15 为质数均被拒绝。`--case arithmetic` 共 10.34 秒，客户检查 2.70 秒，编译 4.20 秒，执行 0.10 秒，两个反例均被拒绝。
- 这次全库发布时，`Succ(previous)` 导致核验 49 的闭项在 1.5 GiB 堆上耗尽内存，试除暂用 `plus(1, previous)`。薄接口缺少顶层判定登记，客户当时还要对 `primeDecision(n)` 分支并向 `#requires static` 显式传入证明。下文记录了两处修复。

### 质数客户的跨包判定与后继归约

Lym `c2d345093` 统一原生运算对自然数实参的读取，`471118f12` 在薄接口中保留并重新核验公开默认判定。LymStdlib `4230e12` 恢复 `Succ(previous)`。客户从质数包按名导入 `Prime` 和所用的函数、定理，未导入 `primeDecision`。

- [归约测试](../../../src/toolchain/src/test/kotlin/lymc/toolchain/NaturalOperandTest.kt)在限定步数内核验两个实参带不同后继层数的除余，覆盖大整数、4096 层嵌套计算、不透明定义、含变量的方程以及错误结论。183 项内核测试通过。
- [跨包测试](../../../src/toolchain/src/test/kotlin/lymc/toolchain/PublishedDecisionTest.kt)覆盖只导入命题别名、只导入操作数类型、公开重导出、私有隔离、歧义、无效登记、缓存失效和移走提供方后的独立复核。无登记的旧接口仍可读取，须重新生成才能带上默认判定。
- 安装版以 `publish-jvm` 单独构建质数包及其依赖，共 33 份源码，选取 `leastFactor`、`isPrime`、`primeDecision`、`euclidPrime` 四个 JVM 入口，用时 7.02 秒。独立客户只安装本次产物，在 512 MiB 堆上检查 `Primes.lym` 用时 2.21 秒，编译 5.06 秒，运行 0.14 秒。含四个拒绝例共 14.38 秒。信任摘要为空。
- `leastFactor(49) == 7` 由自反性核验。普通 `#requires (prime: Prime<n>)` 在 11 上通过，15 触发异常并返回 0，13 使用显式证明。反转上界、把 49 的最小因子改成 49、用 13 的证明代替 15 的证明和声称 15 为质数均被拒绝。
- 额外客户在相同堆限制下核验了 1369 的最小因子是 37、997 是质数及十进制整数 `10^68 + 1` 的最小因子是 73。检查耗时 1.36 秒，无公理依赖。这些记录只覆盖定向检查，未执行发行验收。

### 从现有记录到独立复核

在候选工具链上重新签发两个项目，分别保存 `publishedFoldProof` 和 `nestedTree` 的实际报告。现有重放仍使用客户源码和完整库。[独立复核脚本](../../../tools/check_proof_audit.py)另行签发并导出附件，移走源码、缓存和策略实现后，先复核客户证书，再补入提供方证明，按[最小复核流程](proof-audit.md#最小复核流程)核对两次信任清单。执行命令见[安装版证明附件验收](../../../tools/README.md#单独验收安装版证明附件)。两组用例作为早期回归保留，下面三组数学项目和独立求解器仍须分别验收。

引入 `--publication` 的安装版验收中，首次发布和缓存恢复后导出的提供方证明使用相同的发布摘要。Tree 用错误摘要再次导出时失败，已有附件的 SHA-256 保持不变。移走生成目录后，每次复核都使用新进程。下表只记录本轮选定的公开定理。

| 客户目标 | 只给客户附件时尚待复核 | 加入提供方附件后通过核验的定理 |
| --- | --- | --- |
| `customer.explicitUniverse` | `algebra.monoidFoldAppend` | `customer.explicitUniverse`、`algebra.monoidFoldAppend` |
| `customer.preservedSize` | `trees.mapSize` | `customer.preservedSize`、`trees.mapSize` |

两组补证后均通过 `--complete`。`customer.selectedFoldResults` 单独通过 `--complete`。五次复核的不透明定义、包公理、实际公理和签发方申报的公理清单均为空。

### 按模块裁剪证明材料

`--case materials` 分两次发布[五个模块](../../../tests/installed-toolchain/proof-materials)。客户只导入 `second.shifted`，补证依次需要 `first.invert` 和 `basis.flip`。另一条路径 `extra → spare` 不进入客户的附件。移走源码、完整库和生成缓存后，`verify-proof --materials` 列出以下接口。表内字节数只计算逻辑接口，未计入证明及附件头。

| 发布内的模块 | 原库字节 | 客户所需模块 | 接口字节 | 补交 `first.invert` 所需模块 | 接口字节 |
| --- | ---: | --- | ---: | --- | ---: |
| `basis`、`spare` | 2,005 | `basis` | 1,440 | `basis` | 1,440 |
| `first`、`second`、`extra` | 3,087 | `first`、`second` | 2,348 | `first` | 1,626 |

只改动 `extra` 并重新发布，`first` 的 1,626 字节及摘要完全相同，原客户仍拒绝另一版的补证。[附件回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)还分别换入同一发布的完整库、另一条路径或客户的较大接口，以及删去底层接口。重新计算附件摘要后均被拒绝。选中模块内仍保留完整声明，包括未被目标定理引用的部分。

与 `deployment`、`privateProofs` 合跑 `--profile --jobs 3` 共 31.76 秒。客户附件 9,748 字节，按乱序补齐三份证明后用时 2.04 秒，核对四条定理，无待补依赖和公理。进程内读入及核对三份补证的接口占 1 毫秒，证据核验占 21 毫秒。

### 逐层补证的声明引用

`--case materials` 给[客户](../../../tests/installed-toolchain/proof-materials/customer/Result.lymx)增加未用的公开定理 `inactive`。四个模块的接口共保留五条核心声明。对同一客户目标运行 `verify-proof --declarations`，清单按实际核对的证据变化。

| 已交证明 | 累计到达的接口声明数 | 尚待复核 |
| --- | ---: | --- |
| `customer.commute` | 2 | `second.shifted` |
| 再交 `second.shifted` | 3 | `first.invert` |
| 再交 `first.invert` | 4 | `basis.flip` |
| 四份证明齐全 | 4 | 无 |

与 `importedFamily` 合跑 `--profile --jobs 2` 共 29.80 秒。客户附件 9,962 字节，完整复核用时 1.71 秒。另在[回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)中给 `basis.flip` 增加名为 `customer.inactive` 的附件私有引理，四个模块的引用清单保持不变。

### 按声明裁剪目标模块

在上一轮的[客户](../../../tests/installed-toolchain/proof-materials/customer/Result.lymx)之外，给[提供方](../../../tests/installed-toolchain/proof-materials/second/Shift.lymx)也加入一条同模块的 `inactive`。安装版 `--case materials` 仍核对三个发布身份。下表的字节数仅计对应发布的逻辑接口。

| 附件目标 | 所含 `first`、`second`、`extra` 的材料 | 字节 |
| --- | --- | ---: |
| 原始发布 | 三个完整模块 | 3,293 |
| `customer.commute` | `first` 和 `second` 均完整，含 `second.inactive` | 2,554 |
| `second.shifted` | `first` 完整，`second` 只保留 `shifted` | 2,348 |
| `first.invert` | 只有 `first` | 1,626 |

客户的自身接口为 1,712 字节，含 `customer.commute`，已移除 `customer.inactive`。全部补齐后，五条随附核心声明中有四条被引用。另在测试中用 `second.inactive` 作为 `basis.flip` 私有引理的名字，确认未误计入引用。将补证换为同一发布、同一组模块的 2,554 字节接口，重新计算摘要后仍被拒绝。

与 `shapes`、`polynomial` 合跑 `--profile --jobs 3` 共 55.26 秒。三份补证乱序交付，客户完整复核用时 2.02 秒。嵌套归纳和多项式客户分别补齐所用证明，复核用时 1.99 和 1.76 秒。

### 导入归纳族中的未选构造器

`--case importedFamily` 的[提供方](../../../tests/installed-toolchain/proof-materials/laws/Ticket.lymx)为 `Ticket` 定义两种构造器。`standard` 没有参数，`custom` 的参数类型通过 `Message` 使用了 `laws.exchange`。[客户](../../../tests/installed-toolchain/proof-materials/gate/Check.lym)只导入 `Ticket`，只构造 `standard`。

| 所交材料 | 接收方观察 |
| --- | --- |
| `gate.plain` | 包汇总含 `propExt`，证明没有实际公理或待补定理。交入 `laws.exchange` 会因无关而拒绝 |
| `gate.chosen` | 直接从所用类型追到 `Ticket.custom` 和 `laws.exchange`。后者报告了 `propExt`，核对前仍是待补定理 |
| `gate.prepared` | 先要求 `gate.inspect` 的实现，单交 `laws.exchange` 无法核验这层依赖 |
| `gate.prepared` 加实现 | 从实际调用 `stamp(Ticket.standard, n)` 追到同一构造器类型，要求同一份外部定理证明 |

与 `externalWorker`、`privateProofs` 合跑 `--profile --jobs 3` 共 30.54 秒。`laws.exchange` 附件 6,830 字节，工作体 8,176 字节。两种目标缺少该定理时均拒绝完整复核，补齐后分别用时 1.85 和 1.66 秒。报告均沿 `laws.Ticket → laws.Ticket.custom → laws.exchange` 到达实际公理 `propExt`，仅由签发方报告的公理清单为空。

### 混合模块的声明选取

在同一份[客户源码](../../../tests/installed-toolchain/proof-materials/gate/Check.lym)中加入对象类型 `Desk` 和反身等式 `assigned`。四个目标按同一个发布摘要导出。安装版 `--case importedFamily` 与 `layouts`、`separateDeployment` 合跑 `--profile --jobs 3` 共 34.98 秒。

| 目标 | 模块内保留的材料 | 整份附件字节 | 完整复核秒数 |
| --- | --- | ---: | ---: |
| `gate.plain` | 目标签名 | 8,416 | 1.85 |
| `gate.chosen` | 目标签名，引用外部 `Ticket` | 8,414 | 1.66 |
| `gate.assigned` | 用到对象布局，保留完整模块 | 10,804 | 1.82 |
| `gate.prepared` | 用到本地计算入口，保留完整模块 | 10,964 | 1.76 |

四份附件都带有完整的 `laws` 逻辑模块。`plain` 对其中七条核心声明的引用清单为空。`chosen` 和 `prepared` 仍须补交 `laws.exchange`，后者另需工作体。此次 `laws.exchange` 自身附件 5,799 字节，定义方毋须再带上未引用的 `Ticket`。

### 私有归纳类型与普通证明

`--case privateProofs` 将[提供方](../../../tests/installed-toolchain/private-proofs/laws/Seal.lymx)和[客户](../../../tests/installed-toolchain/private-proofs/client/Seal.lymx)分别检查。客户 `used` 对自然数后继应用 `returned`，`higher` 对类型构造器 `List` 应用同一定理。原始接口只提供定理签名。移走源码和接口后，两个目标各自仅待补 `laws.returned`。加入同一份补证，检查器重新建立记录、类型别名、递归类型与互归纳关系，再检查引理和原公开定理。两个目标均通过 `--complete`，没有公理依赖。

一轮 `--profile --jobs 3` 同跑 `privateProofs`、`privateDeployment` 和 `publishedFoldProof`，共 34.35 秒。使用普通证明格式 `0x4C595003`，提供方附件 19,203 字节，两个客户附件分别为 7,705 和 7,739 字节。两个目标补证后各自完整复核用时 2.16 和 2.05 秒。客户两条声明首次定型 2 次，同会话重复和新进程恢复均为 0 次。

[内容回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)重新计算附件摘要后，分别检查缺少互归纳成员、先于别名安装递归族、重复组、空组、不满足严格正性的组、复用已发布或导入的名字、无关类型。另一个对照只构造 `Ticket.standard`，同组 `Ticket.custom` 的参数类型引用 `exchange`。检查器沿构造器类型追踪到 `propExt`，省略 `exchange` 将被拒绝。同包的 `plain` 未用这个类型，包公理仍含 `propExt`，实际使用的公理为空。

### 跨目录重新签发

`--case relocation` 在两个临时目录、两个独立的工具链用户目录下，分别从[同一文件](../../../tests/installed-toolchain/worker-evidence/helpers/nested/Proofs.lym)发布逻辑接口和两份附件。定理用到私有定义和引理，工作体还调用私有全函数 `next`。工作体附件保留行列和偏移，省去签发方的本机路径。第二次签发要求匹配首次发布身份。脚本逐一比较逻辑接口、`nested.removeZero` 证明和 `nested.caller` 工作体的摘要。移走两套源码、库和缓存，删除第一次签发的两份补证，用第二次的附件完整复核原客户。

安装版同时运行 `--case relocation --case recursion --case nestedTree --profile --jobs 3`，共 47.27 秒。三份摘要逐一相同。定理附件 8,017 字节，工作体 10,793 字节，客户 11,427 字节。使用另一目录的补证完整复核用时 2.37 秒，未报告额外公理或不透明前提。另一次用 `--case privateProofs` 核对上述私有归纳类型，提供方附件为 11,291 字节，两个客户附件仍为 7,705 和 7,739 字节。

[文件作用域回归](../../../src/toolchain/src/test/kotlin/lymc/cli/check/LogicCheckTest.kt)从两个同名文件分别起查，反向指定入口文件，验证两个 `hidden` 的定义、来源和可见性，恢复本机快照后分别调用。另有 [JVM 回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmPrivateFileTest.kt)在两个源码根使用同名私有类，分别存放自然数和布尔值，输入 0、7 得到 `(1, true)`、`(8, true)`。文件身份的稳定范围见[声明查询](../../implementation/declaration-lookup.md#私有声明的文件身份)。

### 开放项策略的安装版记录

对 [Fold 客户](../../../tests/installed-toolchain/formalization/client/customer/Fold.lymx)单独运行 `check_published_fold_proof`。提供方发布用时 1.10 秒，移走提供方源码后的客户检查用时 1.10 秒，重放 `customer.abstractRightUnit` 用时 1.68 秒。七个拒绝例均定位到调用或导入行。

同一版检查器运行 [独立复核脚本](../../../tools/check_proof_audit.py) 的 `--jobs 3` 模式，Fold、Tree 和多重集三项共导出九份附件，整组墙钟 15.36 秒。其中 `dictionary` 单凭 25,960 字节的客户附件核验了 `customer.abstractRightUnit`，墙钟 1.64 秒。`verified` 仅列该定理，`opaque`、`opaqueDefinitions`、`packageAxioms`、`axioms` 和 `reportedAxioms` 均为空。上述计时来自单次运行，未覆盖全部发行用例。

### 打开绑定器并抽象返回

[`@abstractLaw`](../../../tests/installed-toolchain/formalization/provider/strategies/Apply.lymx) 打开客户的全称目标，核对变量类型，投影字典中的定理，将新变量用作实参，比较实例化后的结论与目标的体，再把抽象返回的函数作为证据。[客户](../../../tests/installed-toolchain/formalization/client/customer/Fold.lymx) 的 `everyRightUnit` 对任意 `A : Type u` 和幺半群成立。安装版移走提供方源码后检查用时 1.08 秒，重放该定理用时 1.66 秒。替换为左单位律和去掉目标的绑定器分别在原调用处被拒绝。

移走完整发布物、源码和本机缓存后，28,722 字节的附件单独通过 `--complete`，用时 2.13 秒，无待补定理、不透明定义或公理。含此例的六组安装版审计共十九份附件，`--jobs 3` 整组用时 39.79 秒。以上为单次记录。

### 符号层级与声明身份

安装版的 `--case levels` 先独立发布[策略](../../../tests/installed-toolchain/levels/inspect/Reverse.lymx)和[二元关系](../../../tests/installed-toolchain/levels/binary/Relation.lymx)。移走双方源码后，[客户](../../../tests/installed-toolchain/levels/client/Relation.lymx)分别使用单个层级参数、调换顺序的最大值、条件最大值和具体自然数。两次跟踪各有四次 `exact`，生成工作量依次为 776、825、782、763，输出均为 182，执行均为 4。把示例载体的 `max(v,u)` 改为 `imax(v,u)`、把 `Bool` 改为 `Type`，均在层级检查时失败。把目标换成同样展开为等式的另一关系时，策略识别出声明不同。把目标两端调换时，生成的应用未通过类型检查。

四份证明各自只需补入 `binary.swap`。移走源码、完整库和缓存后，用 6,033 字节的提供方附件逐份补证，均无未核验依赖、无公理。例如 `client.joined` 为 11,022 字节，加入附件后独立核验用时 2.12 秒。与条件简化项目共同运行 `--profile --jobs 2` 时，整个客户文件的首次检查、会话内复查和新进程恢复分别为 1,194、2 和 1,119 毫秒，重新细化的声明数依次为 4、0 和 0。

### 规则应用与层级

`--case unitRules` 独立发布[按组选择规则的策略](../../../tests/installed-toolchain/heuristic/search/Select.lymx)和[范畴单位律](../../../tests/installed-toolchain/structures/category/Units.lymx)。[七条客户定理](../../../tests/installed-toolchain/structures/client/Units.lymx)分别使用直接应用、显式实例、在复合内部重写、搜索、按组预览、重复化简和带前提的规则。层级不兼容、最大值仍有多解、条件为零时可能有多解，以及给出反向前提均被拒绝。

和 `polynomial`、`heuristic` 一同运行，`--jobs 3` 下共 20 份附件，整组用时 46.63 秒。单位律项目占十份。移走源码、完整库和缓存后，每条客户定理只需所选的那一条单位律。例如 `client.changed` 为 43,193 字节，补入 35,080 字节的 `category.changeLeft` 后用时 1.87 秒，无公理或待补依赖。再附上同组的 `category.removeLeft` 会被判为无关。与 `schedule`、`retry` 合跑 `--profile --jobs 3` 时，客户文件首次检查、会话内复查和新进程恢复分别为 1,442、3 和 1,372 毫秒，客户声明定型次数分别为 7、0 和 0。

### 依赖的两层见证

安装版 `--case witnesses` 分别发布[选择规则](../../../tests/installed-toolchain/heuristic/dependent/Select.lymx)和[候选对策略](../../../tests/installed-toolchain/heuristic/decide/Pairs.lymx)，移走提供方源码。[客户](../../../tests/installed-toolchain/heuristic/client/Dependent.lymx)自行定义 `Box<A, n>`。在 `selected` 中，规则从第二层见证的类型推断 `B(i) = Box<A, Nat.Succ(i)>`，并从目标取得取值条件。策略核对两个值、一个证明及三条依赖边。它只应用一次规则，选入第一对后找不到证据，回退到三个目标，再选第二对。两次检查的轨迹一致，生成、输出和执行工作量为 1,541、207 和 92。在 `Box<Type, i>` 中首对就成功，三项为 1,237、203 和 71。

提前选择第二个目标、错用下标或上一对的值以及两处反向等式均被拒绝。移走库、策略和缓存后，手写应用、自动搜索和两次策略调用各自只需补入 5,795 字节的 `dependent.choose`。以 `client.selected` 为例，客户附件 12,701 字节，补证通过后无公理或待核项。和 `simplification`、`levels` 合跑 `--jobs 3` 时共 13 份附件，34.62 秒。和 `unitRules` 合跑 `--profile --jobs 2` 时，客户源码首次检查、会话内复查和新进程恢复为 1,088、2、1,016 毫秒，客户声明定型次数为 5、0、0。

### 从重复条件取回见证

`--case repeated` 分别发布[定理](../../../tests/installed-toolchain/heuristic/verified/Certify.lymx)和[策略](../../../tests/installed-toolchain/heuristic/decide/Single.lymx)。[客户](../../../tests/installed-toolchain/heuristic/client/Certify.lymx)的目标同时要求具体查询成立和存在一对满足同一条件的见证。规则 `certify` 从存在量词内的 `lookup(i, j) == value` 取得条件，再从第一项取回 `a` 与 `b: Box<A, Nat.Succ(a)>`，最后检查前提。排在前面的 `following` 要求第一项给出一个后继数，在任意 `a` 上不适用。

两次跟踪中，`chooseOnly` 只收到第二条规则，预览只留一个证明前提。两次策略调用的生成、输出和执行工作量分别为 1,511、121、104 和 1,358、121、104。强用第一条规则、在一个位置对调等式两端、提交反向证据、只把高层级等式中的 `Nat` 换成 `Bool` 或只改变它的证明，均被拒绝。另有[局部回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/DependentRuleTest.kt)覆盖后出现的完整函数和重复谓词参与的重写。

安装版与 `retry`、`heuristic` 合跑 `--profile --jobs 3`，共 37.58 秒。首次检查、同会话复查、新进程恢复分别耗时 1,195、4、1,121 毫秒，客户声明定型次数为 5、0、0。移走库、策略、源码和缓存后，手写应用、搜索及两次策略调用各自仅需 7,112 字节的 `verified.certify` 补证。客户 `selected` 的附件为 13,503 字节，补证后完整复核 1.64 秒，无公理或待核项。

### 从复合条件逐层推断函数

`--case images` 的[规则](../../../tests/installed-toolchain/heuristic/stages/Image.lymx)从前提 `P(f(g(a)))` 证明这个条件以及三个分别关于 `i`、`j`、`k` 的存在命题。[客户](../../../tests/installed-toolchain/heuristic/client/Image.lymx)没有写出 `P`、`f` 和 `g`。匹配器从 `score(k) == goal` 取得 `P`，由 `score(two(j, j)) == goal` 取得复制输入的函数，再从 `two(label(i, v), label(i, v))` 确定配对函数。两个位置的输入必须一致。最后由具体条件取回 `a`。要求原始编号形如后继的 `afterZero` 不能用于任意编号。

手写应用、规则搜索、[独立策略](../../../tests/installed-toolchain/heuristic/decide/Single.lymx)和载体为 `Type` 的策略客户都只需补交 `stages.image`。两次策略调用均只看到第二条规则，生成工作量分别为 3,817 和 3,753，输出各 121，执行各 343。[工具链测试](../../../src/toolchain/src/test/kotlin/lymc/toolchain/DependentRuleTest.kt)验证生成与执行上限各自少一都失败，另核对相同头部引出的错误内层猜测不会影响应用或重写。安装版还拒绝强用第一条规则、只改一处配对输入、两份副本取不同的值、换掉外层条件和提交另一项证据。

与 `retry`、`schedule` 一同运行 `--profile --jobs 3`，共 37.20 秒。首次检查、会话内复查、新进程恢复分别 1,312、3、1,199 毫秒，客户声明定型次数为 6、0、0。移走源码、库和缓存后，用 7,590 字节的提供方附件补齐 16,185 字节的 `client.selected`，完整复核 1.80 秒，无公理和未核验依赖。

### 规则组的安装版记录

加入显式组后重新运行 [Fold 验收](../../../tools/check_installed_toolchain.py)，移走提供方源码后的客户检查用时 1.09 秒，重放 `customer.groupedAppend` 用时 1.74 秒。用 `@solve()` 去掉显式选择后，检查器在原调用行报告没有可用证据。八个反例全部按预期拒绝。

本次 [独立复核](../../../tools/check_proof_audit.py) 用 `--jobs 3` 导出十份附件，整组墙钟 18.84 秒。移走源码、库和策略实现后，先只复核 28,296 字节的 `customer.groupedAppend` 附件，用时 1.61 秒，唯一未复核依赖为 `algebra.monoidFoldAppend`。补入匹配附件后两条定理通过 `--complete`，用时 1.66 秒。两次的不透明定义、包公理、实际公理和申报公理清单均为空。计时来自单次运行。

### 索引归纳与多条递归假设

先单独发布 [Lym 归纳策略](../../../tests/installed-toolchain/indexed/induction/Index.lymx)，再独立发布[等高二叉树](../../../tests/installed-toolchain/indexed/balanced/Tree.lymx)。[客户](../../../tests/installed-toolchain/indexed/client/Mirror.lymx)用显式消去器、手写 `@induct` 和 `@byIndex` 三种方法证明镜像两次得到原树。策略从递归字段的实际类型取得高度，按构造器顺序传入左子树、左侧假设、右子树、右侧假设。高度固定为零时，消去器的矛盾证据关闭不可能的分叉，不需要步骤定理。

对自然数归纳的后继分支也调用同一策略，检查外层假设没有混入步骤实参。另给一个依赖于树的后续参数时，两份假设各自量化相应的子树参数。`dependentJoin` 先分别实例化两份假设，再应用步骤定理。错用普通步骤、交换左右证据和叶子分支缺证据均失败。[向量回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/IndexedTacticTest.kt)用同一策略读取长度，直接应用客户传入的步骤函数，错误的后继索引被拒绝。

移走完整发布物、源码和生成缓存后，三种方法的证明附件分别为 19,251、19,741、19,690 字节。各自只缺 `balanced.join`。嵌套调用和后续参数泛化的客户也只需这份 16,978 字节的证明。固定高度为零的附件可单独完整复核。八组安装版审计共二十九份附件，`--jobs 3` 一次运行用时 59.96 秒。这里记录的是单族归纳，外层嵌套调用没有使用多动机消去器。

复合高度 `Succ(Succ(n))` 的客户另取左子树并以 `refl` 检查投影方程。手写归纳对依赖于高度和树的任意命题使用分叉步骤，省略叶子。把结果换成右子树、交换步骤的参数均失败。后者的错误指向 `Tree.fork` 分支。生成归纳在这个高度和字面量 `4` 上各留下分叉目标，改为任意高度则恢复两个目标。

更新后的安装版用 `--case indexed --profile --jobs 1` 核对九份证明，用时 46.79 秒。移走生成环境后，`client.innerEquation` 和 `client.atFork` 各自单独复核通过，分别为 19,343 和 22,151 字节，用时 1.65 和 1.67 秒，无公理依赖。

### 多索引与重复变量

[提供方](../../../tests/installed-toolchain/indexed/grid/Mark.lymx)用行列索引给格点分类，读取操作返回携带两个坐标的位置。若仅读取存放的值，调换两个坐标后值相同，无法用这个反例核对方向。[客户](../../../tests/installed-toolchain/indexed/client/Grid.lymx)的 `inside` 对任意内部格点证明两种读法一致。调换两个坐标、向上移动时误改列号、把对角线的两个位置放宽为独立变量却仍只写两个分支，均被拒绝。

单独发布的[策略](../../../tests/installed-toolchain/indexed/induction/Fixed.lymx)对真实目标做归纳，再用假设关闭每个可达分支。安装版先后两次检查均生成[相同的构造器序列](../../implementation/dependent-constructor-indices.md#多个索引)，四个目标分别产生一、二、二、四个分支。另在 [JVM](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmIndexedMatchTest.kt) 上核对有副作用的输入，输入 7 和 0 分别得到 `((8, 7), 8)` 和 `((1, 0), 1)`。内层是交换次序后的两个字段，外层末项是更新一次的计数器。

`client.inside` 单独复核时只缺 `grid.readInterior`，补入其 9,328 字节的附件后完成。公开方程、定理证据分开检查。另四份客户证明 `upInterior`、`diagonalValue`、`diagonal`、`corner` 分别可单独完整复核。六份证明均无公理依赖。

加入后续依赖参数后，`--case grid --profile` 在 37.53 秒内核对九份附件。新增的计算方程 `carryInterior`、手写证明 `specialize` 和生成证明 `specializeByPlan` 可分别独立复核，附件为 28,198、31,277 和 31,352 字节。前者转交依赖于两个先前参数的值，后两者在格点具体化后使用对应于第一个值的证据。把目标换成第二个值都失败。JVM 核对中，两个标签依赖于同一个格点，交换标签次序后输入 7 和 0 分别得到 `(8, 7)` 和 `(1, 0)`。

### 阶段帧头与返回字段

[帧库](../../../tests/installed-toolchain/indexed/frame/Frame.lymx)中，`Header<s>` 的类型依赖于阶段 `s`。帧头 `Header.pair(left, right)` 对应两个有效载荷，索引分别是 `left` 和 `right`。[客户](../../../tests/installed-toolchain/indexed/client/Frame.lymx)取第二项并证明其索引等于 `right`。改取第一项、用第一项的定理证明第二项的性质、放宽帧头后仍省略结束分支，均被拒绝。

安装版 `--case frames --case grid --profile --jobs 2` 共用 40.69 秒。单独发布的 [byBranch](../../../tests/installed-toolchain/indexed/induction/Fixed.lymx) 在两次检查中产生相同的分支。指定双载荷帧头后只剩数据分支。只固定活动阶段时还保留结束分支。阶段和帧头都任意时三个分支全部保留。

移走签发目录后复核七份附件。客户定理 `secondIndex` 为 23977 字节，只缺帧库的 `pieceIndex`。补入 9787 字节的证明后完整复核用时约 1.85 秒。其余五份客户证明分别覆盖公开计算方程、固定端点、从属参数和两种开放程度的归纳，均可单独完整复核。七份证明均无公理依赖。

[JVM 测试](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmIndexedMatchTest.kt)直接复用这两份帧源码和独立发布的归纳策略。构造自然数帧时，先读取计数器，再把它加一。左项保留旧值，右项保留新值。布尔帧采用同一个泛型取值函数。输入 `(0, true)`、`(11, false)` 分别得到 `((7, 1), (true, 1))`、`((7, 12), (false, 12))`。输出依次记录右项的索引、自然数值、布尔值和最终计数器。这项检查覆盖擦除核验和实际执行。

### 传输方向与共享长度

[传输库](../../../tests/installed-toolchain/indexed/frame/Transfer.lymx)用阶段、帧头和方向共同标记一次传输。帧头和方向各自记录两个长度。[客户](../../../tests/installed-toolchain/indexed/client/Transfer.lymx)只从接收方向取第二项，结果为 `Piece<A,right>`。在分支中，帧头和方向的第二个长度都由同一字段确定。若只把左右两处都写成同一个名字，检查器仍不允许任选一项。换成第一项、错用第一项的定理、指定发送方向却只写接收分支也会失败。

| 已给出的索引 | 两次策略执行中都进入的分支 |
| --- | --- |
| 活动阶段、双载荷帧头、接收方向 | 接收 |
| 活动阶段、双载荷帧头 | 发送、接收 |
| 活动阶段 | 停止、发送、接收 |
| 全部为独立参数 | 排队、停止、发送、接收 |

安装版 `--case transfers --case grid --profile --jobs 2` 共用 40.01 秒。传输客户首次定型七项，用时 1,104 毫秒，原会话复查和新进程恢复分别为 2 和 1,038 毫秒，均未再次定型客户。移走签发目录后，36,816 字节的 `receivedIndex` 仅缺 `frame.pieceIndex`。补入这份 12,479 字节的证明后，完整复核用时 1.89 秒，峰值 RSS 460 MiB。其余五份客户证明各自独立复核。七份证明均无公理依赖。

[JVM 测试](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmIndexedMatchTest.kt)复用传输库和客户源码。计数器初值为 0 和 102 时，返回的第二项索引、值和最终计数器分别为 `(9, (1, 1))`、`(9, (103, 103))`。这也检查了生成输入的带状态调用只执行一次。

### 三个相依索引上的递归

[历史记录](../../../tests/installed-toolchain/indexed/frame/History.lymx)以最近一次传输的阶段、帧头和方向为索引。每条记录保存一次传输和先前的历史。三个旧索引可以与当前索引全部不同。`relabel` 沿历史递归，允许把载荷从 `A : Type u` 改为 `B : Type v`，并保持每次传输的三个索引。

[客户](../../../tests/installed-toolchain/indexed/client/History.lymx)对任意历史和映射函数证明记录数不变。归纳步先用提供方的 `recordMap` 改写当前记录，再对上一步的计数等式取后继。[规则回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/IndexedTacticTest.kt)分别只给规则名、给普通实参和给全部参数。改用当前三个索引读旧记录、删去要重写的调用、用反身性代替归纳假设、交换两个载荷的顺序，均被拒绝。

安装版 `--case history --case shapes --case simplification --profile --jobs 3` 共 48.66 秒。历史客户首次检查六条声明，同会话与新进程复查均未重新定型。移走源码、库和缓存后，`client.countMap` 的 38,400 字节附件只缺 21,924 字节的 `frame.recordMap`，补齐后复核用时 2.02 秒。具体计算 `client.observed` 的 32,362 字节附件可单独复核，用时 1.96 秒。两者均无公理依赖。

[执行回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmIndexedMatchTest.kt)先对 0、7、42、127 检查同一程序。输入 7 时输出 `(4, [1, 9, 0, 8])`。计数函数只接收历史，记录只保存传输和先前的历史。将递归实参改成最初的历史，独立擦除核验拒绝。给活动阶段配等待帧头，或给结束帧头配等待方向，入口检查拒绝。[固定参数反例](../../../src/semantics/src/test/kotlin/lymc/installation/ProgramInstallationTest.kt)另让一个没有参与计算的固定参数依赖初始索引，逻辑计算成立，直接重新进入同一函数被拒绝。

随后只发布泛型 `frame.relabel`，移走提供方源码。客户在同一程序里对自然数逐项加一，并把另一份布尔载荷映射成自然数。客户源文件和薄接口都移走后，缺实现时链接失败，提供库时成功。移走库再运行，输入 `(7, true)`、`(42, false)` 分别输出 `((4, [1, 9, 0, 8]), [7])` 和 `((4, [1, 44, 0, 43]), [0])`。这里核对具体执行和擦除结果。

### 构造器回调与相依字段

[同一客户](../../../tests/installed-toolchain/indexed/client/History.lymx)把 `Succ` 直接传给 `relabel`，从 `numbered` 的预期类型推断 `Piece.at` 的载荷类型。用 `refl` 核对构造器本身和映射后的具体值。改为 `Piece.at<Bool>` 会在检查函数值时失败。安装版 `--case history --case frames --case transfers --profile --jobs 3` 共 43.05 秒。`sameBuilder`、`observed` 的附件分别为 22,552 和 31,661 字节，单独复核用时 2.36 和 2.21 秒。`countMap` 补齐 `recordMap` 后用时 2.28 秒，均无公理依赖。

[程序核对](../../../src/semantics/src/test/kotlin/lymc/installation/ProgramInstallationTest.kt)拒绝换族、改成同类型的另一构造器、交换两个同类型字段和漏字段。[跨包回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/TopLevelValueTest.kt)覆盖私有构造器和逻辑字段的限制。[JVM 执行](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmIndexedMatchTest.kt)把带固定索引的构造器、列表构造器和后继分别存为函数值。两个字段实参依次将同一计数器加一，后一个值再取后继。初值 0 和 7 分别得到 `([1, 3], 2)` 和 `([8, 10], 9)`。

客户后来还直接调用了提供方未标类型的 `tagPiece = Piece.at<Nat>`。分别将客户自有的 `numbered` 和导入的 `tagPiece` 拆成两次调用，安装版都报告第一组需要两个实参。此时运行历史程序需要同一发布的 `relabel` 和 `tagPiece`。只提供一项时链接指出缺少的另一项，同一逻辑接口的两份独立实现包也不能拼接。提供一份同时导出这两项的实现包，移走所有输入文件后，两例输出与上文相同。

### 对话与消息的互归纳

[提供方](../../../tests/installed-toolchain/indexed/frame/Conversation.lymx)用 `Conversation<A, n>` 保存恰好 `n` 条收到的消息。一条回复可以引用另一段对话。消息的阶段决定帧头类型，阶段和帧头共同决定方向类型。两个映射函数把数据从 `A : Type u` 换为 `B : Type v`，映射每个分片时保留它的编号。提供方用两族共用的消去器和反身性证明追加对话和引用对话的展开方程。这两项是逻辑计算。

[客户](../../../tests/installed-toolchain/indexed/client/Conversation.lymx)用手写归纳证明恒等映射还原整段对话。`append` 同时取得先前对话和当前消息的假设，后者涉及[完整的帧头与方向](../../implementation/dependent-constructor-indices.md#互归纳中的伴随动机)。`reply` 的假设回到引用的对话。[独立策略](../../../tests/installed-toolchain/formalization/provider/companions/Induct.lymx)显式传入消息动机，生成五个分支，在追加时改写两次、回复时一次。另对固定接收方向的消息证明先映射再取第二片等于先取第二片再映射，分类只生成回复分支。只取编号代替完整索引、使用另一条假设、遗漏发送分支、调换方向和取错分片均被拒绝。

安装版 `--case conversation --case shapes --case transfers --profile --jobs 3` 共 53.67 秒。移走源码、接口和缓存后，35,368 字节的 `client.restored` 仅缺 `frame.mapAppend` 和 `frame.mapReply`。补入前一份 17,372 字节的证明后只缺后一份，再补入 17,387 字节的证明，完整复核用时 2.36 秒。`client.planned` 的 37,113 字节附件可独立复核，用时 2.35 秒。选取分片和以 `Type` 为载荷的两个证明均单独复核，六份附件均无公理依赖。

继续从 `Message` 一侧归纳，`client.counted` 证明每条消息实际遍历得到的引用长度等于逻辑索引。对话分支需用前缀的归纳假设，回复分支需用被引用对话的归纳假设。用自反性代替后者、遍历前缀却仍指定原长度、把带引用的结果写成零，均被拒绝。扩展后的 `--case conversation --case history --profile --jobs 2` 共 51.68 秒。三份新增附件 `counted`、`quoted`、`plain` 分别为 34,130、49,209、49,194 字节，均单独复核通过，耗时依次为 1.64、1.69、1.67 秒，无公理依赖。

[JVM 测试](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmMutualMatchTest.kt)单独发布 `length`、`quotedLength`，移走提供方源码再编译客户。两个入口各只保留一个值参数，追加对话保留前缀和消息，回复保留两个分片和被引用的对话。缺实现时链接失败。链接后移走源码、接口及提供方实现，对 0、7、42、127 各运行两种引用选择。输入 7 时分别得到 `(2, [(8, 1), (7, 0)])` 和 `(2, [(8, 0), (7, 0)])`，与客户的两个具体等式一致。

### 良基递归的展开方程

[提供方](../../../tests/installed-toolchain/recursion/stride/Countdown.lymx)用自然数强递归生成 `Chain<n>`。长度为零和一时直接构造。长度为 `Succ(Succ(k))` 时先得到长度为 `k` 的递归结果，再放入两个元素。证明步骤保持逐点相等时，只需要在这个 `k` 和对应的下降证据上使用假设。[客户](../../../tests/installed-toolchain/recursion/client/Countdown.lymx)对任意 `k` 证明长度为 `Succ(k)` 的结果等于在长度为 `k` 的结果前放一个 `k`。后继分支先用公开展开定理，再用归纳假设。

`--case recursion --profile` 共用 34.95 秒。安装目录摘要 `8c134ee456ab6df295c3fca6284dccf2b741053fefa47a12e8902352905c4756`。客户输入 2,559 字节，首次定型九条声明用 920 毫秒，复查和新进程恢复分别 3 和 883 毫秒，均未再次定型客户。引入展开方程时，完整 Prelude 源码冷查为 340 个文件、4,225 条声明，512 MiB 堆上限，用时 6.25 秒。

| 客户证明 | 附件字节 | 完整复核所用的外部证明 | 复核秒数 |
| --- | ---: | --- | ---: |
| `client.actualEdge` | 21,966 | 无，沿抽象树的实际子树展开 | 1.69 |
| `client.anyWitness` | 21,919 | 无，给定 `RespectsCalls` 后可换树 | 1.64 |
| `client.four` | 21,028 | 公开方程引用的私有下降证明，12,137 字节 | 1.67 |
| `client.next` | 23,133 | 先补同一份下降证明，再补 `stride.unfold` 的 15,822 字节 | 1.65 |
| `client.readMap` | 22,268 | 无，任意长度和函数下，先映射再读出等于读出后逐项映射 | 1.70 |
| `client.observed` | 21,167 | 求值 `run(2)` 时只补同一份下降证明 | 1.65 |

八份附件均无公理依赖。把下降证据换成别的边，或改成合法下降一步却返回错误长度，都在实际调用处失败。[源码测试](../../../src/toolchain/src/test/kotlin/lymc/toolchain/WellFoundedRecursionTest.kt)还拒绝用 `refl` 代替抽象树的展开或换树证明。映射漏掉表头、预期列表缺一项时，对应的客户证明失败。

[JVM 测试](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmReturnIntegrationTest.kt)逐项核对长度 0、1、2、5、10 的生成结果。客户对尾部作[结构递归](../../language-reference/18-erasure-semantics.md#类型索引的默认擦除)，分别读出逐项加一的变长链和固定长度为 3 的链。独立核验拒绝把尾部换回原序列。[安装层反例](../../../src/semantics/src/test/kotlin/lymc/installation/ProgramInstallationTest.kt)的终点分支直接读取初始索引。在不同索引处重新进入函数会改变结果，因此拒绝这种执行。

### 递归调用的显式索引

[同一客户](../../../tests/installed-toolchain/recursion/client/Countdown.lymx)用 `explicitMap<k>(f, rest)` 显式指定尾部长度，并对任意长度和映射函数用 `refl` 证明结果等于省略索引的 `mapChain(f, chain)`。把 `k` 改回外层长度 `n` 会在调用处被拒绝。[前端回归](../../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt)还让两个索引在形参表和递归字段中分别换位，检查部分省略、固定参数依赖旧索引，以及仅接收非空链的函数对任意尾部的调用。

扩充后的 `--case recursion --profile` 共 46.03 秒。客户 12 条声明，首次检查 944 毫秒，同会话复查与独立恢复分别 3 和 960 毫秒，均未重新定型客户。`client.explicitSame` 附件 22,372 字节，移走源码、库和缓存后用时 1.77 秒独立复核，无外部补证或公理。JVM 上两种调用都按长度 0、1、2、5、10 逐项核对，输入 5 时得到 `[5, 4, 3, 2, 1]`。

### 沿函数字段取得子树

[提供方](../../../tests/installed-toolchain/recursion/edges/Descend.lymx)把 `below(y, edge)` 得到的子树直接传回 `descend`。结果族 `B: A -> Sort v` 可依赖节点，展开方程由 `refl` 得到。[客户](../../../tests/installed-toolchain/recursion/client/Descend.lymx)在步骤函数保持逐点相等的前提下，证明对任意树的结果都等于 `wellFoundedRec`。客户还在具体自然数上计算，每次下降一步，在零处返回 2，输入 3 时得到 5。

安装版 `--case edges --case history --case blocks --profile --jobs 3` 共 33.42 秒。移走源码、库和缓存后，`client.agrees` 的 16,431 字节附件只缺提供方的 `edges.descendStep`，补入 8,847 字节后用时 1.80 秒。`client.three` 的 12,966 字节附件可独立复核。两项均无公理依赖。漏传边、将边用于另一个节点、沿用旧索引、把整棵树重建后递归、用反身性冒充归纳假设、把结果写成 4，均被拒绝。

[前端回归](../../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt)另用 `Flag.left` 和 `Flag.right` 选择子树，区分字段函数与外部函数，核验别名、字段实参和返回值。上述函数字段下降只用于逻辑定义。[JVM 回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmReturnIntegrationTest.kt)核对普通列表尾部经过两次不可变绑定后仍能直接递归，空表与三元素列表分别得到 0 和 3。

### 自定义关系与直接递归

[单步前驱](../../../tests/fixtures/language/checked-well-founded-recursion.lym)定义自己的关系和可达性见证。手写库调用及源码 `#decreases` 都以反身性核对具体值。[回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/WellFoundedRecursionTest.kt)还使用任意层级的载体、关系和见证检查程序里的自调用，以及局部证明里的同一调用。更换入口见证、用原参数递归、传入不满足前提的值和让同名形参遮蔽全局关系都被拒绝。

[序列库](../../../tests/installed-toolchain/recursion/step/Series.lymx)把长度放在第二个参数，按严格小于关系每次少二，并把种子更新两次。下降证明与调用前提均查到具体递归实参，返回的 `Series<A, k>` 再补回两项。[客户](../../../tests/installed-toolchain/recursion/client/Series.lymx)证明任意初值和函数生成的前三项为 `x, f(x), f(f(x))`，并核对从 8 开始的五项。改动下降位置、调用前提、第二次迭代或输出次序均被拒绝。

安装版 `--case series --jobs 1` 普通运行与 `--profile` 共用 37.00 秒。后者首次检查四条客户声明用 934 毫秒，同会话复查和新进程恢复分别 3 和 868 毫秒，均未重新定型客户。移走签发输入后，`client.three` 和 `client.five` 的附件分别为 19,283 和 19,004 字节，都只缺同一发布的私有引理 `lower`。提供 13,392 字节的引理后两次完整复核分别用 1.61 和 1.62 秒，无公理依赖。

[JVM 测试](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmReturnIntegrationTest.kt)对单步前驱检查 0、1、8、41 的返回值和见证擦除。对序列检查长度 0、1、2、5、10 的每一项。两例都先核验从受检程序到 MIR 的擦除，再编译运行。

### 按距离递归的游标

[提供方](../../../tests/installed-toolchain/recursion/route/Trail.lymx)用 `ghost` 函数读取游标的剩余距离。每次递归重建游标，距离减一，标志翻转。[客户](../../../tests/installed-toolchain/recursion/client/Trail.lymx)证明步骤函数只依赖实际使用的回调结果，用 [`measureRecUnfold`](../../../prelude/lym/math/nat/recursion/Measure.lymx) 导出任意游标的展开方程，进而证明任意正距离的单步公式。证明无需函数外延。检查器拒绝保持原距离递归、以布尔值作度量、给错回调一致性证明、漏掉翻转及写错结果。

安装版 `--case trail --jobs 1 --profile` 用 22.12 秒。首次检查客户八条声明用 918 毫秒，同会话复查和新进程恢复分别用 2 和 856 毫秒，均未重新定型。移走双方源码、发布库和签发缓存后，五份证明各自完整复核，用时 1.58 至 1.63 秒。展开方程占 21,382 字节，单步定理占 22,176 字节，后者包含展开方程。五份都没有待补定理或公理依赖。

[JVM 测试](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmReturnIntegrationTest.kt)核对两种初始标志和距离 0、1、2、9、20，并检查度量函数及可达性见证未进入执行代码。

### 多个形参上的度量

先发布[索引序列](../../../tests/installed-toolchain/recursion/step/Series.lymx)，移走源码后再发布[两段序列](../../../tests/installed-toolchain/recursion/fill/Blocks.lymx)。度量和返回长度都是第 2、4 项的和。第一段左边减少，第二段右边减少。保持任一项不变且另一项也不减、篡改前提、给错尾部长度、互换任意两个元素或少写一项均被拒绝。

[客户](../../../tests/installed-toolchain/recursion/client/Blocks.lymx)证明任意层级的两个元素按一项和两项的次序排列。具体计算另验两段都有、任一段为空和两段都为空。[回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/WellFoundedRecursionTest.kt)还让度量函数接收三项，其中一项有抽象类型，另一个不参与度量的形参类型随首项变化。[JVM 测试](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmReturnIntegrationTest.kt)核对左段长度 0、1、4 和右段长度 0、1、3 的九种组合。

单独运行安装版 `--case blocks --jobs 1 --profile` 用 25.37 秒。首次检查客户十条声明用 919 毫秒，同会话复查和新进程恢复分别 3 和 885 毫秒，均未重新定型。移走签发输入后五份附件各自完整复核，大小在 30,031 至 30,477 字节之间，单份复核用 1.65 至 1.69 秒，没有待补定理或公理依赖。

### 多动机归纳

[生成策略](../../../tests/installed-toolchain/formalization/provider/companions/Induct.lymx)、[树及其计算方程](../../../tests/installed-toolchain/formalization/provider/trees/Tree.lymx)和[索引互归纳族](../../../tests/installed-toolchain/formalization/provider/paths/Types.lymx)分别独立发布。这里的动机是对每个索引和该索引下的对象要证明的命题。

| 客户目标 | 实际进入的分支 | 独立复核 |
| --- | --- | --- |
| [映射保持树的节点数](../../../tests/installed-toolchain/formalization/client/client/Children.lymx) | 节点使用整列子树的归纳假设。空列表由自反性闭合，非空列表分别按孩子和尾部的假设改写 | `client.byChildren` 的 50,610 字节附件单独通过。对照 `customer.preservedSize` 直接调用提供方定理，必须补入 `trees.mapSize` |
| [从左族或右族出发](../../../tests/installed-toolchain/formalization/client/client/Paths.lymx) | 左族带自然数索引，右族带布尔索引。两次都依序检查 `Left.zero`、`Left.next` 和 `Right.back`，主族不同，传入的伴随动机也不同 | `client.fromLeft` 与 `client.fromRight` 两份附件分别为 29,830 和 29,863 字节，均单独通过 |

安装版单独运行这一组用时 24.22 秒。加入这三份附件后，八组安装版审计共三十二份附件，`--jobs 3` 一次运行用时 85.65 秒。三份新证明在删除源文件、库、缓存和策略实现后都没有待补定理、不透明定义或额外公理。[定向回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/IndexedTacticTest.kt)从三族中的第二族开始，检查动机次序和数目。固定左族索引为零时，只有左族的后继分支可凭矛盾证据关闭。交换动机、用外层树替代整列假设、使用不可见构造器或向没有嵌套消去器的族请求伴随动机均被拒绝。

固定索引的补充回归采用同一份[路径源码](../../../tests/installed-toolchain/formalization/client/client/Paths.lymx)。手写的 `atOne` 用右族字段的标注推导伴随动机。递归回左族时，只能在 `k == 1` 下使用左族假设。把这个前提删去或改成 `k == 0` 都失败。`atZero` 以独立于对象的目标推导常值伴随动机，缺少右族的分支也会失败。

| 自动推导伴随动机的调用 | 实际打开的分支 |
| --- | --- |
| `zeroByPlan` 选择 `Left<0>` | `Left.zero`、`Right.back` |
| `unmarkedByPlan` 选择 `Right<false>` | `Left.zero`、`Left.next` |

加入这四个目标后，安装版 `--profile --case nestedTree --jobs 1` 用时 39.49 秒。两个客户包的 11 条声明首次定型用 1,001 毫秒，原会话复查和新进程恢复分别为 4 和 897 毫秒，均未再次定型客户。移走源码、发布库和缓存后，共核对九份附件。新增四份附件各为 25,789 至 26,627 字节，单份复核用时 1.61 至 1.65 秒，没有待补定理、定义或公理。

在同一组路径上，[普通分类](../../../tests/installed-toolchain/formalization/client/client/Paths.lymx)用 `when` 匹配右族中的左族字段。`reversed` 证明这种写法和直接匹配左族结果一致，生成策略 `selectCases` 仅打开 `Left.zero`、`Left.next`。对于 `Left<0>`，手写和生成分类都只需 `Left.zero`。对于 `Right<false>`，手写分类用空分支证明矛盾。删除可达分支、通过公开类型调用带私有构造器的整组消去器、绕过整组消去层级限制都会失败。[程序核验回归](../../../src/semantics/src/test/kotlin/lymc/installation/ProgramInstallationTest.kt)还检查替换主族动机、伴随动机或证明后，核心项即使仍然定型也不能冒充对应程序。

加入普通分类后，安装版 `--profile --case nestedTree --jobs 1` 用时 53.44 秒。两个客户包的 17 条声明首次定型用 1,006 毫秒，同会话复查和新进程恢复分别 4 和 914 毫秒，没有重新定型。共核对十三份附件。新增四份附件各为 29,428 至 30,154 字节，单份复核用时 1.63 至 1.73 秒，无待补项或公理依赖。

[互归纳值的 JVM 回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmMutualMatchTest.kt)复用上述路径源码。短路径输出 `(Right.back(Left.zero), true)`，长路径输出 `(Right.back(Left.next(Right.back(Left.zero))), false)`。另一个三族循环在同一构造器中携带跨族边和直接递归字段，沿本族字段递归得到 1，取出另一族保存的路径再递归得到 2。单独发布的泛型 `nodes.read` 入口只接收 `Edge<A>` 和缺省值，实际数据字段在 `Node<A>` 上。移走提供方源码后客户仍能对 `Nat` 和 `Bool` 应用同一入口，链接时再移走客户源码及逻辑库，实际得到 `(7, (true, 9))` 和 `(0, (false, 9))`。改写另一族的递归目标、漏掉伴随族或把高阶递归字段当成直接边均被拒绝。

### 局部规则组与条件简化

[客户](../../../tests/installed-toolchain/simplification/client/Simplify.lymx)分别导入三个独立发布的包。[策略](../../../tests/installed-toolchain/simplification/strategy/Simplify.lymx)在调用时选择规则组。[第一组](../../../tests/installed-toolchain/simplification/guard/Fixed.lymx)把 `apply(f,x)` 化为 `x`，前提为 `f(x) == x`。当 `f = box<A>(flag)` 时，[第二组](../../../tests/installed-toolchain/simplification/boxes/Rules.lymx)用对布尔参数的分类证明这个前提。两条计算方程已发布，但未知的 `flag` 阻止直接归约。外层任意函数 `g` 下的改写还需要等式消去。

安装版单独运行这一组用时 15.07 秒。删除源码、库及生成缓存后，19,496 字节的 `client.useBoth` 附件先列出 `boxes.remove` 与 `guard.fixed`。补入 7,403 字节的前者后只缺后者，再补入 7,601 字节的后者即通过完整复核，额外公理为空。[回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)还核对相反补入顺序和手写 `@simpOnly` 的结果。以局部假设证明前提时仅需 `guard.fixed`。关闭第二组且没有局部证据、换成不相关假设、提交无关证明都被拒绝。

[增量回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ScopedSimplificationTest.kt)保持策略包、第一组和客户源码不变，先确认复用了客户缓存。只替换第二组的成员，客户依赖随之从 `boxes.remove` 改为 `boxes.alternate`。再换成需要 `False` 的规则时，客户因缺少证据失败，恢复原组后重新通过。含条件简化的七组安装版审计共二十二份附件，`--jobs 3` 一次运行用时 49.93 秒。

### 多重集的商归约与公理依赖

[多重集](../../../tests/fixtures/language/packages/fixture/quotient/Multiset.lymx)的同一份发布包含 `cardOfList` 和 `swapAdjacent`。移走生成目录后，安装版单独复核 `cardOfList`，先检查 `sizeStable` 再恢复 `card` 方程。代表元上的基数等式通过 `refl` 和 `--complete` 检查。包公理列有 `lym.quotient.quotSound`，实际公理、申报公理和不透明前提均为空。

只核验[客户](../../../tests/fixtures/language/packages/fixture/quotient/client/Swap.lymx)的 `useSwap` 时，路径止于 `swapAdjacent`，`quotSound` 仅出现在签发方申报与包公理中。补入提供方的 `swapAdjacent` 附件后，同一客户证明通过 `--complete`，不透明前提和申报公理清空。实际公理只有 `lym.quotient.quotSound`，路径为 `fixture.quotient.client.useSwap -> fixture.quotient.swapAdjacent -> lym.quotient.quotSound`。这组对照覆盖相邻交换。

[基数加法律客户](../../../tests/fixtures/language/packages/fixture/quotient/client/Card.lymx)另外检查 `card(s + t) == card(s) + card(t)`。安装版先据报告取回公开的 `lengthAppend` 和三份[私有定理补证](proof-audit.md#公开方程用到的私有定理)，再移走源码、完整库和发布缓存。在独立目录只给客户证书时仍列出原四项。补齐后 `verified` 列出客户和长度加法律，唯一实际公理路径为 `cardAdd → multisetAdd → quotSound`。本次五份附件合计 106,678 字节，含生成和独立复核共用时 11.29 秒。

### 第三方证明与实现附件

[三方示例](../../../examples/program-contracts/user-proofs)分别签发 `act` 和 `laws`。每次签发后移走该方源码，导出客户证明后移走所有库和签发缓存。安装版用同一根证明的摘要，在独立进程中检查以下组合。具体命令见[复核公开计算入口](../../../tools/README.md#复核公开计算入口)。

| 给 `thirdparty.sameEntryAndGrowth` 的附件 | 仍缺的作者定理 | 仍缺的工作体 |
| --- | --- | --- |
| 只给客户证明 | `laws.sameReceiver`、`laws.issuedRowsSurviveUpdate` | `act.record` |
| 另给两条作者定理 | 无 | `act.record` |
| 另给实现 | 两条均待核 | 无 |
| 同时给作者定理和实现 | 无 | 无 |

用 `bfc88a1aa` 的检查器和三个并行任务实测，三份证明分别为 20,966、18,477、18,801 字节，所需实现为 4,457 字节。最后一项用时 2.30 秒，实际公理与申报公理均为空。四次报告都保留从客户经 `act.recordEntry` 到规范计算入口的路径。要求完整复核时，漏交实现和额外交付 `act.clear` 都被拒绝。这组结果只核对[受检实现](proof-audit.md#工作体与使用条件)，不涉及 JVM 链接。

### 实现所需的私有类

[提供方](../../../tests/installed-toolchain/worker-evidence/layouts/nested/Workers.lym)的 `caller` 经 `leaf` 读取公开的 `Cell`，构造私有的 `Scratch<Nat>` 和 `Outer`，再读取嵌套字段。[客户](../../../tests/installed-toolchain/worker-evidence/layouts/used/Client.lymx)证明当两个接收者相等时，相同起点得到的准备结果相等。换成没有相等证据的第三个对象或显式导入 `Scratch` 都会失败。

安装版 `--profile --case layouts --case worker --jobs 2` 共用时 39.54 秒。`used.retained` 附件 12,875 字节，`nested.caller` 实现附件 18,755 字节。移走库、源码和缓存后，漏交实现无法通过 `--complete`。补齐后复核用时 2.30 秒，峰值 RSS 473 MiB，无待补定义和公理。客户首次检查 1,272 毫秒，同会话原样复查 3 毫秒，新进程恢复 1,559 毫秒。三次客户定型数依次为 1、0、0。同批重新导出的 `act.record` 附件 4,483 字节，含公开类名，完整复核通过。

### 成员方法的实现证据

[提供方](../../../tests/installed-toolchain/worker-evidence/members/nested/Members.lym)的 `caller` 通过 `Ticket.inspect` 调用纯方法 `Ticket.serial` 和读取私有字段的 `Vault.read`。附件选中这三个方法，略去 `Vault.other` 和 `Ticket.unused`。[客户](../../../tests/installed-toolchain/worker-evidence/members/used/Members.lym)可调用 `box.read()`，直接读 `box.left` 会失败。客户证明比较相等接收者在同一起点的准备结果。把右侧的起点换成后继会失败。

安装版 `--profile --case members --case layouts --case worker --jobs 3` 共用 28.01 秒。`used.inspect` 证明附件 14,014 字节，实现附件 9,070 字节。移走库、源码和缓存后，漏交实现时保留待核依赖，补齐后复核用时 2.25 秒，峰值 RSS 453 MiB，三组均无待补定理和公理。成员方法客户首次检查 1,369 毫秒，同会话原样复查 3 毫秒，新进程恢复 1,119 毫秒。三次定型数依次为 2、0、0。

[重新签发回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)把私有的 `left` 换成同类型的 `right`，或把公开字段改名。即使再把附件上的发布标记改回原值并重新计算文件摘要，复核仍会拒绝。删去纯方法、改变其可见性或去掉正常退出证明也被拒绝。

### 互递归登记与终止证据

[三成员组](../../../tests/installed-toolchain/worker-evidence/groups/nested/Recursive.lym)中 `caller` 与 `phase` 相互调用。两者没有调用 `idle`，但登记表有它的一行。组外的 `unrelated` 不随附件交付。[客户](../../../tests/installed-toolchain/worker-evidence/groups/used/Recursive.lymx)只使用公开的准备函数。删除第三个成员并修改计数、交换后两个成员、改动第二个成员的返回值或借用第一个成员的正常退出证明，复核均拒绝。这个组没有声明终止性。

[自递归](../../../tests/installed-toolchain/worker-evidence/measured/nested/Measured.lym)在后继分支递归两次，声明 `#terminating` 与 `#nothrow`。[客户](../../../tests/installed-toolchain/worker-evidence/measured/used/Measured.lymx)证明相同起点得到相同的准备结果。只把第二次调用的参数换回 `n` 会在该调用处失败。把附件中的终止证明换成无关项也会失败。

安装版 `--profile --case members --case layouts --case groups --case measured --jobs 3` 共用 27.65 秒。两项新增客户分别首次定型一条声明，复查和新进程恢复都未重新定型。缺失实现时完整复核失败，补齐后四项均无待补定理和公理。

| 用例 | 证明与实现字节 | 首查、复查、恢复（毫秒） | 独立完整复核 | 峰值 RSS |
| --- | ---: | ---: | ---: | ---: |
| `groups` | 10,509 与 13,986 | 1,320、2、1,270 | 2.05 秒 | 468 MiB |
| `measured` | 10,982 与 16,633 | 886、1、858 | 1.64 秒 | 469 MiB |

[带度量的三成员组](../../../tests/installed-toolchain/worker-evidence/peers/nested/Peers.lym)中，`caller(n)` 与 `phase(n,seed)` 都在后继分支调用另一成员。`idle` 同组登记。把前向调用的实参增大到入口的后继，或让回边沿用原始自然数，检查器都会拒绝。步骤附件少交一份或借用不同签名成员的终止步骤也会被拒绝。[重放回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectTerminationTest.kt)另查三个实际参与递归的成员，在移走源码后确认每个成员的结论都以本组全部工作体的选择为条件，且已消除较小调用的完成性假设。

`--profile --case peers` 一次运行用时 15.88 秒。[客户](../../../tests/installed-toolchain/worker-evidence/peers/used/Peers.lymx)的证明与实现附件为 10,963 和 23,582 字节。首查、复查、恢复用时为 1,192、2、1,104 毫秒，分别定型 1、0、0 条客户声明。独立完整复核 1.91 秒，峰值 RSS 468 MiB，无不透明依赖或公理。

[JVM 回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)以 `7` 初始化对象字段，两个成员分别返回自然数和原对象。在实际调用后读取该对象，输入 `0` 到 `4` 时，结果和最终字段依次为 `(7,7)`、`(9,8)`、`(10,9)`、`(12,11)`、`(13,12)`。交换度量与初值两个同类型参数时，中间表示核验拒绝执行。

[三阶段回归](../../../tests/installed-toolchain/worker-evidence/phases/nested/Phases.lym)的两个前向调用保持度量相等，最后通过前驱回到首个成员。对调后两个成员并重新编码附件，原来的前向调用成为回边，核验器会拒绝非严格下降的证据。增大前向实参、同度量自调用、同度量回边和错误的客户准备参数也分别被拒绝。另有用静态前提 `natLe(k,n)` 或 `Lt<k,n>` 证明向后续成员传参的[回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectTerminationTest.kt)。

接入[阶段秩](../../../prelude/lym/math/nat/recursion/Phase.lymx)后，`--profile --case measured --case peers --case phases --jobs 3` 一次运行用时 23.12 秒。三组客户均只在首次检查时定型一条声明，移走源码、库和缓存后都能完整复核，未留下公理或不透明依赖。

| 用例 | 证明与实现字节 | 首查、复查、恢复（毫秒） | 独立完整复核 | 峰值 RSS |
| --- | ---: | ---: | ---: | ---: |
| `measured` | 10,982 与 16,633 | 1,406、3、1,474 | 2.85 秒 | 468 MiB |
| `peers` | 10,963 与 24,179 | 1,530、2、1,427 | 2.31 秒 | 451 MiB |
| `phases` | 10,499 与 25,946 | 1,520、2、1,468 | 2.00 秒 | 463 MiB |

### 有状态的互归纳匹配

[提供方](../../../tests/installed-toolchain/worker-evidence/mutual-match/nested/Follow.lym)在同一组里声明 `Route<A>` 和 `Link<A>`。`Route.via` 依次存放跨族字段、本族递归字段和备用值。`follow` 先调用一次 `inspect`，再拆解至多三层构造器。检查器核对终止、不抛异常、对 `calls` 与 `last` 的访问范围和退出时 `last == result`。[JVM 回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmMutualMatchTest.kt)对 `n = 0, 5, 47` 各运行下表四条路径。

| 进入外层分支 | 选用较长路径 | 命中的模式 | 调用次数 | 返回值与写回值 |
| --- | --- | --- | ---: | --- |
| 否 | 否 | `Route.stop` | 1 | `n` |
| 否 | 是 | `Route.via(Link.closed(), _, fallback)` | 1 | 17 |
| 是 | 否 | `Route.via(Link.back(Route.stop(value), _), _, _)` | 1 | `n + 1` |
| 是 | 是 | `Route.via(Link.back(Route.via(_, _, _), label), _, _)` | 1 | 29 |

[跨包回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/MutualInductiveTest.kt)还检查无索引主体中位于索引字段之后的数据和证据。同组含私有构造器时，外部客户无法使用该消去器。[核心对应回归](../../../src/semantics/src/test/kotlin/lymc/installation/EffectBranchCorrespondenceTest.kt)拒绝改写伴随动机、换用另一条定义相等的证明、引用隐式递归结果或把另一族的构造器加入效果分支。

`--case mutualMatch` 的[客户](../../../tests/installed-toolchain/worker-evidence/mutual-match/used/Dispatch.lymx)证明给定相同实参时直接引用程序与公开入口得到同一个计算。交换两个布尔实参、漏掉构造器、删去写权限或改动写回值均被拒绝。移走源码和库后，12,758 字节的客户附件还缺 `nested.caller` 的实现。加入 99,994 字节的工作体附件后，完整复核用时 2.14 秒，无公理和待补依赖。与 `relations`、`exceptions` 合跑 `--profile --jobs 3` 共 29.77 秒。上表的具体执行另由 JVM 回归检查。

### 有状态游标的关系递归

[提供方](../../../tests/installed-toolchain/worker-evidence/relations/nested/Route.lym)用 `#decreases (c, Nearer, access(c))` 指定下降关系。每一步从 `(Succ(k), light)` 进入 `(k, !light)` 并把计数加一。到达零时写入并返回标志。源码同时声明静态调用前提、允许读写的字段及退出时字段与结果相等。调用者分配新对象，从真值开始，返回计数、调用结果和读回的标志。[客户定理](../../../tests/installed-toolchain/worker-evidence/relations/used/Prepared.lymx)证明两个相等的起点得到相同的准备结果。工作体的完成和访问范围由实现附件分别复核。

安装版 `--profile --case relations --jobs 1` 用时 18.49 秒。客户证明 14,033 字节，单交时仍须补实现。移走源码、库及缓存后，补入 86,332 字节的实现附件，完整核验用时 1.81 秒，峰值 RSS 475 MiB，未留下公理或不透明依赖。首次、原会话复查、新进程恢复分别用 956、2、947 毫秒，分别定型 1、0、0 条客户声明。

错误的准备参数、入口见证、不下降的调用、假前提、错误的退出性质或少列一个写入字段均被拒绝。[重放回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)还检查替换下降参数、关系、见证及改为每次加二的实现。[JVM 回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)以距离 0、1、2、5、10、23 运行，计数等于距离，返回值与对象中的标志都只在距离为偶数时为真。针对这些输入的运行观察与一般的退出契约分别核对。

### 互递归中的游标接力

[提供方](../../../tests/installed-toolchain/worker-evidence/relay/nested/Relay.lym)的 `left` 和 `right` 在同一个计数器上交替记下访问次数。当前游标分别是第一、第三个参数，后者还接收同类型的旧游标。每次调用将距离减一并翻转标志，终点写入标志再返回。两个成员使用定义相等的 `Nearer` 和 `Earlier`，未被调用的 `standby` 也按此关系登记。[客户](../../../tests/installed-toolchain/worker-evidence/relay/used/Relay.lymx)证明两个相等的输入在同一基址有相等的准备结果。终止性须补入提供方的实际实现。

安装版 `--case relay --case relations --case phases --profile --jobs 3` 共 21.61 秒。移走源码、库及缓存后，13,295 字节的客户附件还缺 `nested.caller` 的实现，补入 88,865 字节的工作体附件后，完整复核用时 1.88 秒，峰值 RSS 476 MiB。未留下公理或不透明依赖。首次、原会话复查、新进程恢复依次为 1,234、2、1,238 毫秒，分别定型 1、0、0 条客户声明。

增加双向读写范围后，同一命令复测用时 29.32 秒。两个成员都声明读两个计数、写两个计数及末次标志，`standby` 未声明范围。移走源码、库及缓存后，13,554 字节的客户附件加上 110,137 字节的工作体附件在 1.97 秒内通过完整复核，无公理和未决依赖。漏列对方的读或写、删去被调成员的范围、重新编码后用另一成员的归纳步替换读写证明均被拒绝。[链接测试](../../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt)从构建快照恢复，另核验[自然数同度量前向调用](../../../tests/fixtures/program-contracts/surface/MeasuredHeapPeers.lym)的两个入口及依赖返回类型。

两条边中任一条保留原距离、把旧游标的可达性见证用于新游标、传入假前提或仅给备用成员换用自然数度量都被拒绝。[重放回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)也检查改用不同的载体或关系、重新编码后换掉下降参数位置和备用成员的入口见证。[JVM 回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)对距离 0、1、2、5、10、23 检查两个计数、返回值和读回的标志。距离 5 时为 `((3, 3), (false, false))`，距离 10 时为 `((6, 5), (true, true))`。这些是给定输入的执行观察，客户定理未断言计数公式。

### 递归的异常出口和处理器

[提供方](../../../tests/installed-toolchain/worker-evidence/exceptions/nested/Recover.lym)自己定义 `Previous(y,x) = Succ(y) == x` 和入口可达性见证。每一步递归都增加同一对象的计数，在零处按参数正常返回或抛出调用者传入的对象。前者证明字段等于结果，后者证明字段为假且异常正是传入的对象。外层处理器在调用处使用这两条异常事实，另证 `#terminating #nothrow`。此时内部仍用 `RuntimeException` 传递异常。[客户](../../../tests/installed-toolchain/worker-evidence/exceptions/used/Recovered.lymx)从独立发布的签名取得程序的计算入口，证明它等于提供方所给的入口。

安装版 `--profile --case exceptions --case relations --jobs 2` 用时 20.49 秒。异常用例的客户证明 11,190 字节，实现附件 96,473 字节。首次、原会话复查、新进程恢复分别用 1,051、2、981 毫秒，分别定型 2、0、0 条客户声明。移走源码、库和缓存后，完整复核用时 2.05 秒，峰值 RSS 431 MiB，两项均无公理或不透明依赖。

客户或提供方擅自把异常类型改成 `Nothing`、客户更换入口实参、递归未下降、写错正常或异常字段都会失败。[附件回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)另查用公开签名代替父类初始化、把传给父类的消息改成常量再换回原发布标识。两种改动均被拒绝。

[JVM 执行](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)以 0、1、2、5、10、23 各运行两种出口。计数都等于传入的自然数。正常路径返回真、`"ok"` 和已写入的真值。异常路径的 `sameRef(caught, issue)` 都为真，读得原消息 `"stopped"` 和抛出前写入的假值。[另一个回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmExceptionMessageTest.kt)从子类和纯函数的父类参数读取同一消息，核对空字符串及调用者传入的非空字符串。

### 带度量分支的依赖返回

[依赖返回](../../../tests/fixtures/program-contracts/surface/MeasuredPeerReturns.lym)和[共享计数器](../../../tests/fixtures/program-contracts/surface/MeasuredHeapPeers.lym)两个原例都以 `left(n)` 同度量调用后续成员，在 `right` 的后继分支以 `k` 调回。两者都保留静态布尔前提，结果长度由输入决定。安装版分别用 2.55、4.54 秒检查源码，未使用公理。

[本机构建快照测试](../../../src/toolchain/src/test/kotlin/lymc/toolchain/IndexedEffectProgramTest.kt)移走源码后重放两个成员以及入口、观察函数。重编码快照时分别取消等式观察和依赖结果标记，两种变体都会被拒绝。将后继分支的向量缩短一项或给回边传入错误的布尔值，源码检查也会失败。

[JVM 测试](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)移走源码后生成两个 JAR，分别从 `run`、`runRight` 执行。对于长度 0、1、2、5 和 9，核对每个元素、共享计数和最后写入的初值。左侧入口的计数为 `3n+2`，右侧入口为 `3n+1`。右侧入口仅在非空时以 29 开头，其余元素都是 17。这些等式用于核对所列输入，尚无任意长度的结果证明。

### 实现附件中的归纳族

[提供方](../../../tests/installed-toolchain/worker-evidence/families/nested/Families.lym)先给对象写入 `Stamp(n, Ticket.empty)`，再由两个带度量的成员返回 `Vec<n>`。种子取自私有记录 `Scratch`。虽然程序只构造 `Ticket.empty`，另一构造器需要互归纳组中的 `Trace`。复核时先检查这组声明、记录和向量，按发布接口重建需要 `Stamp` 的公开类，最后核对程序与终止证据。未使用的私有记录 `Unused` 无须交付。

[客户](../../../tests/installed-toolchain/worker-evidence/families/used/Families.lymx)证明初始位置相等时两次准备得到相等的结果。这个命题没有断言每个返回元素等于 17。[附件回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)重新计算附件摘要后，分别检查构造器和族的顺序、静态参数、逻辑字段、私有可见性、严格正性，以及种子改成 18 的另一份合法实现。还要求拒绝提早重建布局和夹带无关归纳族。

安装版 `--profile --case families --case members --case layouts --jobs 3` 一次运行用时 18.25 秒，三项均通过。安装目录摘要 `43dfc3ed623c616aacc1452b2fea51caa644c9df2c6d986b0bc3eaf085a8769d`。`families` 的证明和实现附件分别为 15,900 和 44,947 字节。客户首次检查、原会话复查、新进程恢复各用 1,326、2、1,357 毫秒，分别定型 1、0、0 条声明。移走源码、库和缓存后的完整复核用时 2.40 秒，峰值 RSS 399 MiB，未留下公理或不透明依赖。

### 定理与实现共用的证据

[提供方](../../../tests/installed-toolchain/worker-evidence/helpers/nested/Proofs.lym)用 `removeZero(n)` 满足私有程序 `increment(n)` 的静态前提。这条定理用到私有类型别名、命题定义和引理。[客户](../../../tests/installed-toolchain/worker-evidence/helpers/used/Proofs.lymx)用同一定理改写准备过程的位置。复核器在没有源码、库和缓存的独立进程中检查四种组合。

| 在客户证明之外提交的材料 | 仍需核对的定理 | 仍需核对的实现 |
| --- | --- | --- |
| 无 | `nested.removeZero` | `nested.caller`，只见入口类型 |
| 仅定理 | 无 | `nested.caller`，只见入口类型 |
| 仅实现 | 无，已核验实现所用的原定理 | 无 |
| 定理与实现 | 无，另交的定理也须通过核验 | 无 |

[补证回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)拒绝把定理换成同型定义、删去私有依赖、加入无关证明、把本地公理当作证明提交，或者在正确实现之外再交错误的同名证明。两条可独立通过的不同证明若改变了工作体的依赖，也不能互换发布摘要。

安装版 `--profile --case helpers --case measured --case members --jobs 3` 一次运行用时 24.35 秒，三项均通过。安装目录摘要 `2e1ea917a3f7036c9fa4fac9bc3019d2d1cf35c9988af0125b5efba5b37f697b`。客户证明、提供方定理和实现附件分别为 11,423、9,549、12,811 字节。客户首次检查、原会话复查、新进程恢复各用 1,424、2、1,352 毫秒，分别定型 1、0、0 条声明。客户证明加实现附件的完整复核用时 1.79 秒，峰值 RSS 460 MiB，无公理或不透明依赖。

### 实现引用的外部证明

[客户](../../../tests/installed-toolchain/worker-evidence/external/used/Prepared.lymx)只使用 `nested.entry`。准备阶段用到的[程序](../../../tests/installed-toolchain/worker-evidence/external/nested/Bump.lym)以私有引理 `reorder` 满足调用前提。引理引用独立发布的 [`laws.exchange`](../../../tests/installed-toolchain/worker-evidence/external/laws/Exchange.lymx)，通过命题外延性把两个析取方向的蕴含合成等式。三次检查的包公理都有 `propExt`。

| 已交材料 | 待补依赖 | 签发方报告的公理 | 已核验部分使用的公理 |
| --- | --- | --- | --- |
| 客户证明 | `nested.caller` 的实现 | 计算入口报告 `propExt` | 无 |
| 再交实现 | `laws.exchange` | 外部定理报告 `propExt` | 无 |
| 再交原定理 | 无 | 无待核声明 | `propExt` |

最后一条路径从客户证明经公开入口、实际工作体和 `reorder` 到达 `laws.exchange` 与 `propExt`。脚本要求中间两次检查使用相同的私有声明身份。缺少原定理时完整复核失败。同一包中同型的 `laws.other` 也无法补入。若没有工作体材料，客户证明并未直接引用 `laws.exchange`，单交此定理也会按无关材料拒绝。

安装版 `--profile --case externalWorker --case helpers --case worker --jobs 3` 一次运行用时 31.52 秒，三项均通过。安装目录摘要与[共用证据记录](#定理与实现共用的证据)相同。`externalWorker` 的客户证明、实现与外部定理分别为 13,351、10,998、5,976 字节。客户首次检查、原会话复查、新进程恢复各用 1,332、4、1,290 毫秒。首次检查对客户和外延性包各定型一条声明，其余两次均无重新定型。完整复核为 2.10 秒，峰值 RSS 466 MiB。

### 静态前提中的外部计算入口

[外层程序](../../../tests/installed-toolchain/worker-evidence/linked/outer/Claim.lym)调用本地的 `accept`，传入静态证明，证明中引用[另一发布的计算入口](../../../tests/installed-toolchain/worker-evidence/linked/origin/Advance.lym)。该证据编译后擦除。把证明里的 `begin(n)` 换为 `begin(0)` 会在源码处失败。

`--case linkedWorker --profile --jobs 1` 使用检查器 `2fa2895f0`。移走三方源码、两份库和缓存后，[客户证明](../../../tests/installed-toolchain/worker-evidence/linked/used/Prepared.lymx)起初只要求 `outer.caller` 的实现，单交内层实现会被判为无关。核对外层实现后，报告沿 `used.prepared → outer.entry → outer.caller.$linkedEntry → outer.caller → origin.begin → origin.advance.$linkedEntry` 要求另一份实现及其发布身份。此时 `--complete` 拒绝。补齐两层实现后，两种提交顺序都保留两条路径，待核清单和公理依赖均为空。完整复核的独立进程分别耗时 1764 和 1811 毫秒。

此处的第二个入口出现在静态前提中。运行时直接调用外部程序还要在同一张代码表中核对被调工作体和登记参数。

### 同一发布内的跨模块调用

`--case deployment` 将[底层](../../../tests/installed-toolchain/worker-evidence/linked/origin/Advance.lym)、[中间层](../../../tests/installed-toolchain/worker-evidence/deployment/middle/Repeat.lym)和[外层](../../../tests/installed-toolchain/worker-evidence/deployment/outer/Direct.lym)作为三个独立源码模块一同发布。`origin.advance` 取后继，`middle.twice` 调用它两次，`outer.caller` 再对结果调用一次。三个程序各自公开受检计算入口，各自导出实现。每份附件只含一个模块的一项程序声明。

安装版 `--case deployment --case linkedWorker --case externalWorker --profile --jobs 3` 通过。三份实现依次为 4810、5952、6610 字节。移走源码、库和缓存后，只交[客户证明](../../../tests/installed-toolchain/worker-evidence/linked/used/Prepared.lymx)时只有外层实现待补。提交该实现后，漏交中间层或底层都会导致登记所需的代码不全。补齐后三个入口分别核对，底层只需一份实现，两种提交顺序得到同一组路径。报告为每项依赖保留一条路径。这里的底层路径来自外层的直接调用。

[重新签发的反例](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)把底层实现换为直接返回参数。即使各层签名不变，另一发布的实现也无法替代原附件。改写该附件的发布身份并重算文件摘要后仍会在实现摘要处拒绝。

### 分别发布的直接调用

`--case separateDeployment` 让同样三个模块依次独立发布。每次导出实现后都移走该方源码。中间层用底层的公开库和工作体生成计算入口，外层用前两份公开库和两份实现生成自己的入口。[客户证明](../../../tests/installed-toolchain/worker-evidence/linked/used/Prepared.lymx)只选择三份公开库。接收方移走签发目录后重新核对每项实现所属的发布，并按实际调用关系重建代码表。

安装版 `--case separateDeployment --case deployment --case linkedWorker --profile --jobs 3` 通过。分别发布时，客户附件 17443 字节，三份实现仍分别为 4810、5952、6610 字节。只交客户证明时，仅外层实现待补。补入外层后，缺底层或中间层均在对应的发布处失败。两种顺序的完整复核分别耗时 1990 和 1678 毫秒，均报告三个已核对的计算入口，待核项和实际公理为空。这些时间来自一次并行检查，不能据此比较提交顺序的性能。

[源码回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)另在底层放入一个私有程序和一个私有全函数。它们只随底层交付。外层能独立导出本地定理和实现。去掉实现再次检查发布方、改写发布身份后重算文件摘要、重复提交、用实现文件作为输出或向只用公开接口的客户传入实现都会失败。

### 跨发布调用中的私有泛型函数和证明

`--case specializedDeployment` 分别发布[定理](../../../tests/installed-toolchain/worker-evidence/external/laws/Exchange.lymx)、[底层程序](../../../tests/installed-toolchain/worker-evidence/specialized/origin/Advance.lym)和[外层程序](../../../tests/installed-toolchain/worker-evidence/specialized/outer/Forward.lym)。私有的 `keep<A>` 在程序里接收 `Nat` 值，在静态证明中接收 `Type` 层级的 `Nat` 类型。把后一处实参改为 `Bool` 会在源码处失败。生成外层计算入口时，每处引用都使用其实际层级。静态参数的证明从底层重新核对的证书取得，私有声明不会加入外层的接口。

安装版 `--case specializedDeployment --case separateDeployment --case externalWorker --profile --jobs 3` 通过。底层和外层实现分别为 15677、5351 字节。移走签发目录后，客户证明只能确认外层入口的签发方申报过 `propExt`。此时直接提交 `laws.exchange` 会被判为无关。补入两份实现后，实际依赖到达底层的私有引理 `reorder` 和它调用的 `laws.exchange`。该定理仍待复核，`--complete` 拒绝。再补入定理证明才得到以下实际公理路径。完整复核独立进程耗时约 1.96 秒，峰值常驻内存约 484 MiB。

```text
used.prepared → outer.entry → outer.caller.$linkedEntry → outer.caller
  → origin.advance.$linkedEntry → origin.advance → reorder
  → laws.exchange → lym.logic.extensionality.propExt
```

为便于阅读，以上省略重载摘要和私有文件标识。验收脚本按完整标识核对每个端点和各段路径。

### 跨发布调用中的私有归纳类型

`--case privateDeployment` 的[底层程序](../../../tests/installed-toolchain/worker-evidence/private-types/origin/Advance.lym)用私有的 `Box<A>` 存值，`Path.start` 的字段和读取函数都通过私有别名 `Payload<A>` 指向这份记录。程序构造 `Path.next(Path.start(...))`，再由递归的私有全函数解出结果。[中间层](../../../tests/installed-toolchain/worker-evidence/deployment/middle/Repeat.lym)调用两次，[外层](../../../tests/installed-toolchain/worker-evidence/deployment/outer/Direct.lym)同时调用前两层。三个发布中只有底层的实现附件携带两份归纳声明和中间的别名。底层还定义了未使用的 `Unused`，无需交付。[客户](../../../tests/installed-toolchain/worker-evidence/linked/used/Prepared.lymx)只使用公开库。

安装版 `--profile --case privateDeployment --case specializedDeployment --case heuristic --jobs 3` 一次运行用时 33.92 秒。私有类型用例的三份实现依次为 28,692、5,952、6,610 字节，客户证明 17,443 字节。客户首次、原会话复查、新进程恢复分别用 986、2、1,312 毫秒，分别定型 1、0、0 条声明。移走签发目录后完整复核用时 1.65 秒，峰值 RSS 435 MiB，反序提交也通过。没有实际公理或待核项。

中间层和客户都不能导入私有类型或别名。更改准备参数、缺任一被调实现或从附件删去 `Box` 或 `Payload` 都会失败。[补证回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)另让同一文件的两个计算入口复用这组类型，分别导出并单独复核实现。三个公开接口和上层的实现附件均不重复携带这些声明。

## 三组数学项目

### 代数层级、子群与多项式策略

独立客户经半环和加法群两路取得抽象环的加法幺半群，以 `refl` 核对共享投影。另给自然数加法、乘法两个幺半群，把同一列表 `[2,3]` 分别折叠成 `5` 和 `6`。故意给共享父字段提供冲突运算，诊断应指向构造处。将两个独立结构作为同层等优候选再省略实参，诊断应指向调用处。子群场景用原群及封闭性构造群实例，验证同态作用于成员并保持运算。移去封闭性证据后，派生实例应被拒绝。

[环的定义](../../../tests/installed-toolchain/polynomial/algebra/Ring.lymx)把第二个父记录的逆元律索引固定为第一个父记录的加法幺半群。安装版移走库、源码和缓存后，[客户](../../../tests/installed-toolchain/polynomial/client/Ring.lymx)的 `shared` 和 `roundTrip` 分别凭 79,641 和 80,774 字节的附件通过完整复核，无待补定理和额外公理。前者直接用 `refl`，后者先对记录及其逆元律分情况。把同载体的独立加法群传给第二个父位置，即使另有父记录相等的证明，诊断也指向传入的逆元律，列出两条路径的 `op`。此轮九组安装版审计共三十九份附件，`--jobs 3` 一次运行用时 88.75 秒。

[安装版子群回归](../../../tools/check_structure_proofs.py)每次签发后移走对应源码，依次发布环、子群与同态。移走三份库和缓存后，客户的 `cancelInside` 附件为 72,189 字节，补入 `subgroup.memberExt` 后用时 2.03 秒。另一份 `imageAdd` 为 72,067 字节，须先沿 `hom.mapSubAdd` 才能到达 `subgroup.memberExt`。两份补证一同提供时两种顺序都通过，正序用时 1.79 秒。两条链均无公理依赖。去掉类型、函数、值三种转换之一，省略原群或封闭性，换成另一个群或同时给出两个等优候选，七项均被拒绝。

先在代数库内独立证明正规化保持求值，对抽象交换半环验证该定理。把证据换成同类型而运算不同的字典所给的规律，须在回填时失败。

[手写客户](../../../tests/installed-toolchain/polynomial/client/Checked.lymx)已在 `A : Type u` 上组合[求值等式](../../../tests/installed-toolchain/polynomial/algebra/Certificates.lymx)验证平方展开式。[跨包回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)拒绝同编号的两个抽象变量冒充同一因子，也拒绝把另一份结构的证据用在本次乘法中。移走库与源码后，客户附件要求 `algebra.agree`、`algebra.normalizedAdd` 和 `algebra.normalizedMul`。补齐后三份证明共同引用的引理按声明身份核验，共复核七条公开定理，不透明前提及实际公理均为空。

第三方库用纯 Lym 编写 `@ring`，只公开策略入口，内部正规化器和表达式类型保持私有。客户在 `A : Type u` 的抽象交换半环及具体实例上，用它证明 `x + 0 = x`、`x * 1 = x`、`x * 0 = 0`、`x * y = y * x`，并验证 `(x + y) * (x + y)` 的展开式。只给一般半环时，任意 `x,y` 的乘法交换律必须留下未解目标或报告失败。在客户源码中直接引用策略的私有表达式类型或正规化器应被拒绝。 [策略发布边界](proof-automation.md#跨包策略的公开边界) · [mathlib 的环正规化](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Ring/RingNF.html)

[安装版回归](../../../tools/check_tactic_traces.py)分别发布[策略](../../../tests/installed-toolchain/polynomial/strategy/Ring.lymx)和[代数库](../../../tests/installed-toolchain/polynomial/algebra/Certificates.lymx)，移走两边的源码后再检查[抽象客户](../../../tests/installed-toolchain/polynomial/client/Basic.lymx)和[自然数客户](../../../tests/installed-toolchain/polynomial/client/Natural.lymx)。两组都覆盖上述五个目标，另有 `Type 1` 上的三变量分配律和含重复函数应用的四项重排。两次检查的十二个调用各只发出一个 `exact` 动作。一般半环不能给出所需结构，换用另一份字典或改错平方交叉项都会在核对证明时失败。

| 平方展开 | 生成 | 输出 | 执行 | 客户附件字节数 |
| --- | ---: | ---: | ---: | ---: |
| `client.automatedSquare` | 24674 | 1093 | 4 | 80315 |
| `client.naturalSquare` | 11933 | 1093 | 4 | 79977 |

表中数值来自加入具名父记录和共享项编码后的安装版复核。两份客户附件各补入同一组代数证明，待补定理数都从三依次降到零。最终各复核七条公开定理，无公理及不透明定义。[增量回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/PolynomialTacticTest.kt)先确认客户可从缓存恢复，再只改私有正规化器，让它用加法证明处理乘法。未改动的客户重新检查并拒绝证书，恢复原策略后通过。客户直接引用 `Expression` 或 `normalize` 均失败。

### 导入范围与实例查找

`--case contexts --profile --jobs 1` 依次发布[代数结构](../../../tests/installed-toolchain/polynomial/algebra/Ring.lymx)和[系数接口](../../../tests/installed-toolchain/structures/coefficients/Scalars.lymx)，移走两份源码。[客户](../../../tests/installed-toolchain/structures/client/Context.lymx)通过别名 `Scalars<A>` 接收环，始终启用相同的四个构造函数，调用 `withUnit(x)`，以 `refl` 核对使用的是加法。直接导入 `Ring` 会同时引入两个父角色，所以最小范围下仅通过别名使用环。

[查找跟踪](../../implementation/project-cli.md#查看词法实例查找)中的计数合并了这次调用与所有递归前提。每次查找只有一个可见的上下文值。规则检查包含按结果接口排除的规则，实际尝试只计开始推断的规则，候选数在合并等价结果前统计。后三列在关闭跟踪的独立缓存中量得，单位为毫秒。每次都检查同一文件的两条声明，会话内复查和新进程恢复都没有重新细化声明。

| 在最小导入上增加的内容 | 局部值检查 | 父投影 | 规则检查 | 实际尝试 | 候选 | 首查 | 会话复查 | 新进程恢复 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 无 | 5 | 0 | 12 | 4 | 6 | 1,019 | 2 | 954 |
| `Ring.semiring` | 4 | 3 | 8 | 3 | 5 | 1,001 | 2 | 1,065 |
| 整个 `Ring` | 4 | 6 | 8 | 3 | 5 | 1,162 | 2 | 977 |
| `Ring.semiring` 和 `Semiring.parent` | 1 | 2 | 0 | 0 | 1 | 994 | 2 | 962 |
| 两个包的全部公开声明 | 1 | 3 | 0 | 0 | 1 | 999 | 2 | 967 |
| 仅扩大为 `coefficients.*` | 5 | 0 | 12 | 4 | 6 | 989 | 2 | 960 |

表中保留验收时的导入名 `Semiring.parent`。当前[查找脚本](../../../tools/check_structure_proofs.py)使用具名父角色 `Semiring.addition`。

最小导入时，半环与加法群两条路径的最终结果定义相等。导入 `coefficients.product` 不改变候选，显式再启用它则有三个结果、两个不同的字典，调用报告歧义。撤回这次修改，查找记录逐项恢复。开放完整父路径后不再尝试构造函数。这是单次小样本，检查总耗时还包括安装依赖等工作，不能据此比较查找算法的速度。

本次安装版验收用时 29.21 秒。移走生成环境后，最小导入的 `client.inferredAddition` 用 43,660 字节的附件单独复核，耗时 1.79 秒，无外部待补定理和公理。

### 多重集与有限集

用相邻交换生成列表的排列关系，再按排列取商。用 `refl` 检查 `card(ofList(xs)) = length(xs)`，用普通定理证明置换代表元所得的商值相等，并检查二元提升。提升依赖顺序的取首函数、直接匹配商值以读回有顺序的代表元及缺少所需导入时引用 `quotSound` 均应被拒绝。 [现有多重集夹具](../../../tests/fixtures/language/packages/fixture/quotient/Multiset.lymx)

先对相邻交换和前缀下的交换证明长度、成员与无重复条件在更换代表元后保持，再把运算提升到商。二元提升分别检查左右参数的相容性，故意撤去其中一个证明应失败。记录哪些等式只用商归约，哪些步骤使用 `quotSound` 或其他外延性原则。

[有限集的定义](../../../tests/installed-toolchain/finite/finite/Predicates.lymx)使用 `Subtype<Multiset<A>, nodup.{u}<A>>`。对一次交换按成员来源分情况，再对交换前缀归纳。相容性证明用显式导入的 `propExt` 把逻辑等价转为提升到 `Prop` 所需的相等。[客户](../../../tests/installed-toolchain/finite/client/Representatives.lymx)用 `refl` 检查成员、无重复性和基数的代表元方程，另用两条相容性定理检查前缀下的交换。代表元计算仍需提供方先证明提升合法。[跨包回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/FiniteSetInterfaceTest.kt)分别删除两层提供方源码，拒绝依赖顺序的取首函数、匹配商值、越过导入调用 `quotSound`、省略或伪造无重复证明，以及将任一侧拼接相容性换为只证明原列表等于自身的证据。

[外延性证明](../../../tests/installed-toolchain/finite/finite/Extensionality.lymx)从左边的代表列表取出表头。利用成员逐点等价，在右边以存在量词给出同一元素移到表头的排列。用两侧的无重复性排除尾部成员落在对方表头的情形，再对尾列表归纳。存在证据始终在命题内消去。[客户](../../../tests/installed-toolchain/finite/client/Extensionality.lymx)对任意 `A : Type u` 从两个方向的包含证明得到集合相等，实例化到类型的有限集，并证明两个相异元素构成的集合与次序无关。无需相等判定或经典选择。只给同一个方向两遍，或用同一端的成员关系代替另一端，均被拒绝。

给出可执行的元素相等判定后，插入须保持无重复并满足 `x ∈ insert(a,s) ↔ x = a ∨ x ∈ s`。用不同顺序的代表元分别插入新元素和已有元素，验证成员一致、新元素使基数增加一、重复插入保持原基数。归档实际执行结果和对应定理，不能只比较代表列表的顺序。缺少无重复证明的构造应失败。仅有经典选择时，可在逻辑中使用其结论，运行通用插入算法须有实际判定。 [mathlib 的有限集](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Finset/Defs.html)

[通用插入](../../../tests/installed-toolchain/finite/finite/Insert.lymx)已证明成员等价、插入已有元素的集合相等以及新旧两种情形的基数定理。[客户](../../../tests/installed-toolchain/finite/client/Insert.lymx)还用成员等价和外延性证明连续插入任意两个元素时次序无关，包括两元素相等的情形。把“尚未包含”换成“已包含”、修改插入后的基数或偷换查询元素，客户检查均失败。

[具体客户](../../../tests/installed-toolchain/finite/client/Run.lymx)用 `refl` 核对从 `[1,2]` 和 `[2,1]` 构造的两个商值及 `client.observed` 的结果。分别在原集合上操作，按 1、2、3、4 的顺序观察成员。两个代表元在独立 JVM 应用上都得到下表。

| 操作 | 基数 | 成员 |
| --- | ---: | --- |
| 原集合 | 2 | `[true, true, false, false]` |
| 插入 3 | 3 | `[true, true, true, false]` |
| 插入 2 | 2 | `[true, true, false, false]` |

一次安装版定向运行中，发布多重集和有限集分别用时 2.53、2.61 秒。各阶段使用独立用户目录。移走两层库源码后，客户检查用时 1.17 秒，只列出 `propExt` 和 `quotSound`。编译客户用时 3.13 秒。移走客户源码及薄接口后链接用时 0.14 秒，移走两个库 JAR 后启动用时 0.10 秒。[选择反例](../../../tests/installed-toolchain/finite/negative/example/Choice.lymx)在 1.07 秒内按预期失败。逻辑中可显式引用 `typeChoice`，全函数中调用它生成判定会定位到调用行。这组具体运行与证明结果吻合，未对 JVM 编译链本身作形式化证明。

#### 有限集的独立复核

[安装版脚本](../../../tools/check_proof_audit.py)将多重集、有限集和客户分开检查，收集十五份附件。签发时只从客户报告取得需要的私有签名及其所属发布。移走双方源码、完整库和生成缓存后，每个阶段在独立进程复核。表中列出三条证明尚未核验的外部定理数。

| 目标 | 只给客户 | 加入有限集的公开定理 | 补齐所有实际依赖 |
| --- | ---: | ---: | ---: |
| `client.equalByMembers` | 3 | 3 | 0 |
| `client.insertCommutes` | 9 | 3 | 0 |
| `client.observed` | 8 | 未单独测量 | 0 |

外延性补入 `finite.finsetExt` 后，缺项的数量相同，内容已经变化。原先缺有限集外延性及两个相容性证明，此时它们均已复核，待补项换成底层的 `swapAdjacent`、`appendRightStable` 和 `leftCompatible`。插入次序另外补入 `finite.containsInsert` 后也只缺这三项。只给客户时，外延性尚未实际用到公理，插入次序和具体观察已通过 `multisetAdd` 用到 `quotSound`。

具体观察补入 `finite.hasIff`、私有的 `freshPrepend`、两项拼接相容性以及 `sizeStable`。只去掉最后一项时，`--complete` 准确指出缺少该发布的长度不变性证明。新元素增长和重复插入基数不变也分别完整复核。五个目标最后均无待补项和不透明定义，实际公理与包公理均为 `propExt`、`quotSound`，仅由签发方申报的公理清单为空。这里核对的是 Lym 定理，JVM 的运行记录见上表。

一次 `--jobs 3` 运行中，十个项目的五十四份附件全部通过，整组墙钟 101.69 秒。只计这五份客户附件，外延性、插入次序、具体观察、新元素增长、重复插入分别占 60,315、69,693、59,840、60,220、60,168 字节。同次运行中，提供全部所需附件时复核这五个目标分别用时 2.17、2.16、2.11、2.27、2.23 秒。这里的并发计时用于记录本次运行。

### 范畴、函子与自然变换

固定两个范畴 `C`、`D`，其对象分别在 `Type uC`、`Type uD`，态射分别在 `Type vC`、`Type vD`。四个层级独立量化。按下面的字段表示推导预期上界，再用公开签名和客户实例化核对。这里的层级表达式采用数学记法。

| 结构 | 贡献层级的数据字段 | 预期类型 |
| --- | --- | --- |
| `Functor(C,D)` | 对象映射及对所有端点的态射映射 | `Type max(uC,vC,uD,vD)` |
| `NatTrans(F,G)`，固定 `F,G : Functor(C,D)` | 对每个 `X : Obj(C)` 给出 `Hom_D(F(X),G(X))` | `Type max(uC,vD)` |

保持恒等、保持复合和自然性都是 `Prop` 中的规律，不额外抬高上述数据层级。若表示改为把范畴或函子本身存入记录，须按实际字段重新推导。用同一泛型声明覆盖全零、两端异层和对象与态射异层。比较显式传入四个层级与信息足够时推断的结果，缺少信息时应指明需要补写的层级。

定义恒等函子、函子复合并证明相应规律。以函子为对象、自然变换为态射构造函子范畴。客户依据公开方程核对恒等和逐分量复合，证明范畴律。若从逐点等式得到函数等式时使用 [`funExt`](../../stdlib/logic-axioms.md)，须显式导入并计入该证明的依赖。端点不匹配、缺失自然性证明、层级被强行固定或未经证明的搬运都应拒绝。 [函子范畴参照](https://leanprover-community.github.io/mathlib4_docs/Mathlib/CategoryTheory/Functor/Category.html)

**安装版独立复核记录。** 用 `0f124ea` 的检查器发布[提供方](../../../tests/installed-toolchain/structures/category/Category.lymx)，导出三条提供方证明，移走源码。用同一发布物检查[客户](../../../tests/installed-toolchain/structures/client/FunctorCategory.lymx)并导出两条结合律。移走生成目录及完整库后，按[独立复核流程](../../../tools/README.md#独立复核普通定理)在新进程中先检查客户证明，再用 `--with-proof` 逐一指定表中相应的提供方附件并要求 `--complete`。

| 客户目标 | 只给客户附件时的未复核定理 | 补齐后的实际公理 |
| --- | --- | --- |
| `client.functorAssoc` | 经 `category.composeFunctor` 引用 `category.compositeId`、`category.compositeCompose` | 无 |
| `client.transAssoc` | 经 `category.composeTrans` 引用 `category.pasteSquares` | 经 `client.transExt` 引用 `lym.logic.extensionality.function.funExt` |

两条证明补齐后均通过，`opaque` 和 `opaqueDefinitions` 均为空。两者的包公理都含 `funExt`，只有后者的实际公理含这一项。复核 `client.transAssoc` 时还检查了同模块的 `componentExt`、`transExt` 及所需的私有引理。层级推断、单位律、分量方程和拒绝例见[函子复合与函子范畴](dependent-types.md#函子复合与函子范畴)。

[现行复核脚本](../../../tools/check_structure_proofs.py)在安装版中逐条断言上表的依赖路径、发布摘要和实际公理。用 `--jobs 3 --case subgroup --case category --case simplification` 运行这三组用例，墙钟 37.27 秒。两份结合律附件分别为 46,255 和 52,675 字节，补齐后复核分别用时 2.10 和 2.08 秒。把同层级的两个中间范畴混用、更改显式层级、调换自然变换首尾、省略自然性证明或撤去 `funExt` 导入都会失败。把 `pasteSquares` 附在函子结合律上也会被拒为无关证明。

加入[条件层级](dependent-types.md#层级比较与源码推断)后，`--case category --jobs 1` 用时 26.22 秒。客户通过 `conditionalGuard` 比较隐式和显式实例。对 `imax(?v,w) = max(w,z)` 报告约束冲突，对 `imax(?v,w) = imax(w + 1,w)` 要求补写第二个层级。移走库后，两条结合律仍只需上表所列的提供方附件。配套的 `:measureColdPrelude` 使用 512 MiB 堆上限，在新进程内冷查 340 份源码并核对 4,220 个声明的核心证据，用时 6.34 秒。

## 用户自定义启发式求解器

在三组数学项目之外，独立验收一个纯 Lym 搜索策略。两个包各发布一组规则，第三方策略按客户当前目标查询候选，自行评分、选择分支并生成证明。用安装版客户从发布物调用。 [策略接口与预算设计](proof-automation.md#4-由用户策略调度有预算的搜索)

**已有顺序搜索与独立复核记录。** [甲组](../../../tests/installed-toolchain/heuristic/zero/Choose.lymx)、[乙组](../../../tests/installed-toolchain/heuristic/one/Choose.lymx)和[搜索策略](../../../tests/installed-toolchain/heuristic/search/Select.lymx)分别发布，发布策略无需访问任一规则包。对 [客户](../../../tests/installed-toolchain/heuristic/client/Select.lymx) 的存在目标，两个见证均可用时先选第一组。只有 `P(1)` 时，尝试甲组失败后回退，选择乙组。只传入甲组则失败。[跨库测试](../../../src/toolchain/src/test/kotlin/lymc/toolchain/RuleQueryTest.kt)对照证书实际依赖，还核对了改变启用顺序及不匹配的高层级目标。

[安装版审计](../../../tools/check_proof_audit.py)在顺序搜索中记录候选与依赖。[策略记录](../../implementation/project-cli.md#查看策略执行记录)在两个独立进程中逐项相同，用时 1.51 和 1.35 秒。两份证据齐备的 `tied` 选甲，生成、输出、执行消耗依次为 815、302、33。`reconsider` 选甲后在 `P(0)` 回退，改选乙得到 `P(1)`，三项消耗依次为 869、311、61。清除签发环境后，11,911 字节的 `client.reconsider` 附件只列 `one.atOne` 一条未复核定理，用时 2.31 秒。补入 4,791 字节的匹配证明后两条定理均通过 `--complete`，用时 2.20 秒。两次的不透明定义及各项公理清单均为空。

**库内评分和重放。** 固定两个规则包、目标和局部证据，分别将 [`preferZero` 与 `preferOne`](../../../tests/installed-toolchain/heuristic/planner/Schedule.lymx) 传给同一策略。两次都先展开甲，观察 `P(0)` 后前者用局部证据闭合，后者先转向乙，在 `P(1)` 闭合。同分时按查询顺序选择。[客户](../../../tests/installed-toolchain/heuristic/client/Schedule.lymx) 的 `replayFirst` 依次访问甲、乙、甲。`savedFirst` 只应用甲、乙各一次，恢复甲时是 `P(0)`。`savedSecond` 在甲上缺证据，恢复乙时是 `P(1)` 并闭合。`replayFirst`、`savedFirst`、`longSaved` 的证书分别为 25,176、25,172、25,511 字节，各自只需补入 5,118 字节的 `zero.atZero` 证明。两次执行记录一致。

**重放与恢复。** 只给 `P(0)` 时，每种调度的有效展开都为两次。下表的重复列只统计为恢复前提重做的规则应用，另列前缀引入次数、查询次数和未用句柄的同时存活峰值。[复验脚本](../../../tools/check_tactic_traces.py)核对每次恢复的句柄、原目标和实际见证。

| 前缀层数 / 轮数 | 调度 | 引入 | 查询 | 重复 | 峰值 | 生成 | 输出 | 执行 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 / 1 | 共用前缀再重放 | 0 | 1 | 1 | 0 | 1,503 | 271 | 80 |
| 0 / 1 | 恢复分支 | 0 | 1 | 0 | 2 | 2,511 | 446 | 56 |
| 4 / 2 | 从根重放 | 20 | 5 | 3 | 0 | 5,667 | 1,559 | 186 |
| 4 / 2 | 共用前缀再重放 | 4 | 1 | 3 | 0 | 2,729 | 329 | 140 |
| 4 / 2 | 恢复分支 | 4 | 1 | 0 | 2 | 4,849 | 720 | 72 |
| 8 / 4 | 共用前缀再重放 | 8 | 1 | 7 | 0 | 5,627 | 437 | 248 |
| 8 / 4 | 恢复分支 | 8 | 1 | 0 | 2 | 10,415 | 1,268 | 92 |

恢复省去了重复展开，分步调度需要更多生成和输出额度。对八层前缀的两个程序各自先用默认额度通过，再使用同一份客户输入和本机缓存，把执行额度降到 100。重放在执行阶段失败，恢复仍能通过。以上计量未比较堆内存及运行速度。

**保存分支后的预算重试。** [客户](../../../tests/installed-toolchain/heuristic/client/Budget.lymx)只给 `P(1)`。分别发布两个规则包、评分调度和[重试策略](../../../tests/installed-toolchain/heuristic/strategies/Retry.lymx)，移走提供方源码后检查。每次被中断的子搜索都已切换过分支。三次重试都只调高耗尽的一项，重新从存在目标开始，峰值同时保留两个句柄。下表为外层调用的合计消耗，包含失败尝试。

| 首次子额度的改动 | 生成 | 输出 | 执行 |
| --- | ---: | ---: | ---: |
| 沿用 32,000 / 3,000 / 8,000 | 3,172 | 500 | 65 |
| 生成降至 2,000 | 5,376 | 813 | 114 |
| 输出降至 350 | 5,444 | 873 | 114 |
| 执行降至 45 | 5,202 | 813 | 112 |

最后一行另用 112 个执行单位完成检查，再在同一缓存下用 111 个执行单位重查。外层调用在恢复的分支 `#4` 报告执行额度耗尽，焦点为 `P(1)`。23,627 字节的客户附件只需补充 `one.atOne` 证明。[独立复核测试](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)逐项检查三次重试生成的证明，拒绝无关的 `zero.atZero`。包含重试的安装版审计在六个项目中导出十八份附件，`--jobs 3` 整组用时 49.31 秒。

**完整验收要求**

1. **候选范围与排序。** 让两组中各有一条规则可用于同一目标。客户导入两组，先在证明中只启用甲组，确认查询结果只含甲组候选。再启用两组，固定目标、导入和预算，只替换库内评分函数。让两次搜索都先展开甲，观察新前提出现后，一次继续甲，另一次转向乙，记录两次的展开顺序。相同输入和评分重跑，核对同分时的候选次序、选中证据与耗费。
2. **切换后继续原分支。** 对任意谓词 `P : Nat → Prop` 和存在目标 `Exists<Nat, P>`，甲、乙两条路线分别选见证 `0` 和 `1`。依次展开甲、展开乙、回到甲，记录甲恢复时的前提为 `P(0)`，并用客户给出的证据闭合。将证据换成 `P(1)` 后，甲须留下未解前提，乙可用这份证据闭合。 [存在引入定理](../../../prelude/lym/logic/Quantifiers.lymx)
3. **普通失败与未搜完。** 规则不匹配或其前提无法闭合时，策略可根据普通失败转向下一候选。对本可成功的路线，轮流压低生成、输出、执行三项子额度，核对策略能读出哪一项耗尽，并能在父额度内提高该项上限、重试成功。另在搜索途中耗尽最外层额度，调用应终止并报告当前分支、未解目标和耗尽项。先前在较大额度下生成的缓存不得使该源码调用通过。
4. **独立核验证书。** 给足额度后，在新会话中移出求解器及评分函数的执行材料，仅凭客户证书和匹配的逻辑依赖核验原目标。报告所用的逻辑依赖及其中仍缺证据的部分。 [跨库证明与独立复核](#跨库证明与独立复核)

另在同一用例中加长共同前缀并增加切换次数，记录有效展开、为恢复而重复的步骤及消耗的额度。求解器应能在足以完成必要展开和调度、但不足以每次从根重新搜索的预算内完成正例。

## 内核、前端与策略回归

- 对可能落在 `Prop` 的族和结果保证为正的族，分别核对公开消去器与投影的权限及归约前后的类型。依赖匹配只在有经检查的矛盾证据时省略分支。另用 `@induct` 证明带 `List<Tree<A>>` 孩子的树满足 `size(map(f,t)) = size(t)`。检查节点分支的孩子列表假设，以及 `List.cons` 分支中各属实际字段的孩子假设和尾部假设。分别用 `refl` 和公开展开定理检验递归方程。 [依赖类型验收](dependent-types.md)
- 相同命题分别通过证明项、手写证明动作和源码策略建立。用源码策略打开绑定器、构造项并抽象返回。试用带依赖前提的引理，先选见证 `a`，后继目标应精化为 `P(a)`。试探失败后换一个见证，核对原约束、证书与目标均已恢复，已用额度仍计入预算。预算耗尽或目标未闭合时保留源码位置和实际目标。 [策略验收](proof-automation.md)
- 案例依赖的实例和转换必须来自实际导入模块。改变无关导入、改变共享父运算、加入冲突实例和替换接口版本，分别检查解析结果、诊断和依赖失效。 [数学库验收](math-library.md)

## 跨库证明与独立复核

按[独立证明复核](proof-audit.md)分别归档包的信任汇总、已核验部分的实际公理和未复核的外部定理。每个项目至少选一条跨库证明，先只提供客户证书，再加入被引用的提供方附件。多重集项目额外比较 `card` 代表元方程与相邻交换等式。错配工件、缺少必要逻辑依赖或循环证明必须拒绝。

## 依赖变化与增量复验

固定客户源码和其余依赖，每次只改一项。对照冷查、同会话增量检查与独立进程恢复，核对所选声明、证明目标、诊断和信任报告。记录实际重检范围与原因，区分目前整份接口摘要变化造成的重检和未来按读取内容精细复用的目标。

| 变化 | 要核对的观察 |
| --- | --- |
| 改私有策略、移走执行材料或降低预算 | 重新生成须读取新实现并遵守新预算，缺实现时调用失败。已有证书在原逻辑依赖上仍能独立复核 |
| 为原本为空的查询增加首个匹配规则、改变重导出或停用规则组 | 新查询反映变化，不能复用旧失败或已不可见的候选。改动未启用的组保持选择不变 |
| 加入同层等优字典、更换共享父运算或撤去子群前提 | 省略字典时报告歧义，显式选择仍可核对。共享冲突指向构造处，缺少前提指出所需证据 |
| 改变读取过的透明方程、增加普通函数重载、换用同名异版接口 | 重新核对读到的等式和候选集合。原函数未变的参数签名保留身份，客户不能把原证书套到另一重载或另一发布记录上 |

### 规则库和策略替换

[客户](../../../tests/installed-toolchain/heuristic/client/Pick.lymx)有两条定理。`unchanged` 直接用自反性，`pick` 用两个独立规则包和一个策略包，从 `P(0)`、`P(1)` 证明存在满足 `P` 的自然数。[换库脚本](../../../tools/check_library_changes.py)保持源码、定理目标、模块名和提供方文件位置不变。每次仅替换一个包，并逐项核对发布摘要、定理类型摘要、实际引用和公理。

检查器 `32eea2aed`，`--case changes --profile --jobs 1`。下表给出一次检查请求的墙钟毫秒数，含安装或复用 Prelude，独立提取证明依赖的时间另记。前三列时间来自同一 JVM。后两列分别用新进程读取换库后的缓存和从空缓存重建。

| 变化 | 实际引用或诊断 | 首次 | 重复 | 换库 | 原缓存 | 空缓存 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 第一组增加首个匹配项 | `one.atOne` → `zero.atZero` | 1013 | 1 | 19 | 969 | 1056 |
| 增加未启用的组 | 仍用 `zero.atZero` | 1016 | 1 | 19 | 983 | 1027 |
| 私有策略改用最后一项 | `zero.atZero` → `one.atOne` | 1008 | 2 | 24 | 951 | 1011 |
| 私有策略拒绝候选 | `@useBoth` 处失败 | 1014 | 2 | 19 | 1024 | 992 |

在该版检查器上，前三组首次和空缓存检查都定型两次。换库后回放 `unchanged`，重新定型 `pick` 一次。当时只增加未启用的组也会重跑策略。重复检查和新进程成功恢复都没有重新定型。三种路径取得相同的换库后证明目标、实际引用和信任报告，没有公理依赖。

最后一组的三次检查均在同一源码范围拒绝，均未报告可回放的目标。恢复原库后可直接从原缓存取回定理。删除源码、库和缓存后，原证明仍可由 `zero.atZero` 补齐，单独提供 `one.atOne` 被拒绝。

### 按实际调用的策略回放

加入[策略实现和配置的读取记录](../../implementation/module-artifacts.md)后，再用同一客户运行 `--case changes --profile --jobs 1`，整组墙钟 42.62 秒。下表只列同会话换库请求的时间。重查列统计重新定型或尝试定型的声明，包括最终失败的声明。

| 变化 | 实际引用或诊断 | 重查 | 回放 | 换库毫秒 |
| --- | --- | --- | ---: | ---: |
| 第一组增加首个匹配项 | `one.atOne` → `zero.atZero` | `pick` | 1 | 18 |
| 增加未启用的组 | 仍用 `zero.atZero` | 无 | 2 | 16 |
| 只改同包的 `@useOnly` | 仍用 `zero.atZero` | 无 | 2 | 17 |
| 私有策略改用最后一项 | `zero.atZero` → `one.atOne` | `pick` | 1 | 19 |
| 私有策略拒绝候选 | `@useBoth` 处失败 | `pick` | 1 | 17 |

同会话结果与独立进程恢复、空缓存检查逐项一致，拒绝位置也相同。[另一组客户](../../../src/toolchain/src/test/kotlin/lymc/toolchain/PublishedTacticReplayTest.kt)分别用外部配置、策略自己的默认值和局部证据。改动前两项各只重查一条定理。改两者共用的私有选择函数则重查两条，局部证据证明仍能回放。两次更换选择条件都改变了实际使用的定理，公理列表始终为空。

### 多项式策略的替换

[六条客户定理](../../../tests/installed-toolchain/polynomial/client/Basic.lymx)通过字典中的函数字段调用加法和乘法，统一用 `@ring(certificates(s))` 证明。固定代数库和客户文件，只替换独立的[策略库](../../../tests/installed-toolchain/polynomial/strategy/Ring.lymx)。安装版 `--case ringReads --profile --jobs 1` 共 42.83 秒。下表的时间单位是毫秒。每次从新会话和空客户缓存开始，三列用时来自同一进程。

| 改动 | 换库时的实际工作 | 首查 | 重复 | 换库 |
| --- | --- | ---: | ---: | ---: |
| 同包增加未调用的策略入口 | 六条全部回放 | 1075 | 2 | 50 |
| 私有正规化深度由 16 减至 12 | 六条重新定型并通过 | 1043 | 2 | 97 |
| 私有正规化深度改为 0 | 第一条 `addZeroRight` 失败，未检查其余五条 | 1001 | 2 | 23 |

成功时，`client.automatedSquare` 的类型摘要、引用和信任报告均与新进程恢复和空缓存重查一致。失败时三个入口均在第 10 行的 `@ring` 处报告表达式超过深度限制。恢复原库仍能取得原客户证明。

移走全部源码、逻辑库和缓存后，70,523 字节的平方展开证明需补 `agree`、`normalizedAdd` 和 `normalizedMul`。三份附件还携带同包的 `orderedSumSound`、`evaluateSum` 和 `evaluateExpansion`。完整复核 1.76 秒，未使用公理。

[调用回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/CallBindingReplayTest.kt)另固定含函数字段的 `Box`。给 `b.op(n)` 加入实参数量不符的扩展函数，原证明仍可回放。新增可用扩展后，只有依赖这次选择的等式被拒绝。前缀与中缀 `+` 的候选分别核对。只改 `⋆` 的优先级或 `<` 的反射关系，均会使相应的原证明失效。

### 互归纳声明的替换

[客户](../../../tests/installed-toolchain/library-changes/client/Paths.lymx)从[路径库](../../../tests/installed-toolchain/formalization/provider/paths/Types.lymx)导入互归纳的 `Left<n>` 和 `Right<flag>`。[发布脚本](../../../tools/check_library_changes.py)在该库内增加透明的 `origin() = Left.zero`。另一份独立发布的[策略](../../../tests/installed-toolchain/formalization/provider/companions/Induct.lymx)按实际构造器分类，再用自反性解决所有分支。客户证明任意 `x: Left<0>` 都等于 `origin()`，并分别为自然数和右侧族保留一条自反性证明。

| 仅改变路径库 | 回放 | 重新定型 | 同会话换库毫秒 |
| --- | --- | --- | ---: |
| 增加一个独立记录 | 全部三条 | 无 | 24 |
| 给 `Right.back` 增加自然数字段 | `unchanged` | `same`、`atZero` | 28 |
| 将 `Left.next` 改为私有 | `unchanged` | `same` 通过，`atZero` 在 `@selectCases` 处失败 | 18 |

最后一行中，`next` 的结果索引为一，不能构造 `Left<0>`。但它的可见性决定能否使用这组消去器。换库后、从原缓存恢复和空缓存重查三个入口均报告消去器不可用。恢复原库可重新取得原证明。[定向回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/PublishedTacticReplayTest.kt)还核对记录投影改名与同族构造器换序。

安装版 `--case familyReads --case unitRules --profile --jobs 2` 共 46.76 秒。移走源码、策略和逻辑库后，`client.atZero` 的 14,008 字节附件独立复核用时 1.79 秒，无待补证明和公理。

### 显式搜索的候选依赖

[显式客户](../../../tests/installed-toolchain/heuristic/client/Solve.lymx)从两个独立发布的包选用规则。客户原文保持不变，`second` 只查第二组，`pick` 按顺序查两组，还有一条自反性证明。`--case solve --profile --jobs 1` 在安装版检查器上用时 33.52 秒，含签发、五次换库、新进程从原缓存恢复和空缓存重建以及删除源码后的证明复核。

| 第一包的变更 | `pick` 选中的定理 | 客户重新定型 / 回放 |
| --- | --- | --- |
| 通配导入中新增未启用的组 | 仍为 `zero.atZero` | 0 / 3 |
| 原先不匹配的首项改为接受 `P(1)` | `zero.atZero` → `zero.reflexive` | 1 / 2 |
| 两个都匹配时交换顺序 | `zero.reflexive` → `zero.atZero` | 1 / 2 |
| 撤去唯一匹配项 | `zero.atZero` → `one.atOne` | 1 / 2 |
| 补回首个匹配项 | `one.atOne` → `zero.atZero` | 1 / 2 |

四次重新定型都只涉及 `pick`。每次换库的类型摘要、实际引用、信任报告均与对应的空缓存检查一致。原客户只需 `zero.atZero` 的附件，完整复核 1.71 秒，无公理依赖。另用[声明回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/RuleGroupTest.kt)检验只有失配分支展开过的透明方程发生改变时，搜索能转向更早的候选，直接指定另一条规则的 `@apply` 保持可回放。

### 改写规则和隐式辅助定理

[提供方](../../../tests/installed-toolchain/library-changes/laws/Keep.lymx)声明两条同类型的改写定理，并重导出 `Iff` 和 `iffRefl`。[客户](../../../tests/installed-toolchain/library-changes/client/Keep.lymx)分别使用组内简化、显式正反改写和逻辑自反性。`--case rewrite --profile --jobs 1` 用时 28.46 秒。

- 增加未启用组、只给 `iffRefl` 换导出别名，两次都回放四条证明。
- 调换所选组的成员顺序时，只有 `reduced` 重新定型，实际引用从 `laws.first` 切换到 `laws.last`。另两条显式改写仍使用原定理。
- 撤掉 `iffRefl` 后，回放前三条，在第四条的 `@simp()` 上拒绝。换库、重新打开原缓存、空缓存检查的错误及源码位置一致，原发布仍可恢复。

客户独立复核保留 `laws.first` 和两个只有签名的定义 `keep`、`other`。把两个定义改成透明后再签发同名定理，不能给原客户补证。两份发布的摘要不同。

加入[导出前核对接口](proof-audit.md#导出前核对接口)后，`--case rewrite --case simplification --profile --jobs 2` 用时 40.86 秒。原提供方尝试导出 `laws.first` 时，预检发现 `refl` 需要两个未公开的方程，指出两个定义的完整身份，已保存的客户附件摘要未变。改用公开方程并重新发布双方后，同一份客户源码生成的新证书只需 `laws.first`，完整复核 1.75 秒，无公理依赖。

两个透明函数在完全归约后都返回原参数。第一条规则仍可把写出的 `keep(n)` 换为 `other(n)`，对第二条规则只靠归约整个目标得到的同项替换不计入化简，也不会引入 `laws.last` 依赖。显式单步改写仍可使用这种转换。

### 签发和预检共用基础模块

安装版 `--case rewrite --case simplification --profile --jobs 2`。两次均含六份成功导出的普通定理附件，各附件的发布身份、摘要和字节数逐一相同。前次为 `cd7dae15b` 的已有记录。随后把完整 Prelude 检查放在源文件检查阶段，并让同次导出的预检复用该模块。两次整组墙钟分别为 40.86、37.39 秒。下表取三次成功导出，阶段耗时为毫秒，全进程为秒。

| 导出目标 | 源文件检查 | 接口预检 | 导出全进程 |
| --- | --- | --- | --- |
| 原客户 `client.reduced` | 1027 → 1712 | 1096 → 29 | 2.33 → 1.92 |
| 新提供方 `laws.first` | 890 → 1484 | 1051 → 19 | 2.10 → 1.66 |
| 新客户 `client.reduced` | 919 → 1498 | 1013 → 22 | 2.10 → 1.69 |

原客户预检线程分配量从 828 MiB 降到 11 MiB，源文件检查线程分配量从 341 MiB 增到 897 MiB。导出进程的峰值常驻内存分别为 493、487 MiB。数据来自同机各一次运行，不能单独用预检阶段的变化估计整次签发的收益。

`--case separateDeployment --case relocation --case series --profile --jobs 3` 另用 27.01 秒，覆盖三层独立发布、换目录签发及私有定理补证。三个工作体的预检耗时分别为 42、45、60 毫秒。[脚本](../../../tools/proof_attachments.py)从分阶段日志逐次核对，签发进程先安装再复用，独立复核进程自行安装。

### 透明方程和普通函数重载

[提供方](../../../tests/installed-toolchain/library-changes/operators/Image.lymx)公开透明的 `image(n: Nat) = n` 和定理 `self(n): n == n`。[客户](../../../tests/installed-toolchain/library-changes/client/Image.lymx)的 `untouched` 没有提及 `image`，`sameCall` 只需两边是同一个调用，`evaluates` 需展开方程才能用 `self(n)` 证明 `image(n) == n`。

检查器 `32eea2aed`，`--case changes --case equations --profile --jobs 2`。时间列与上一节口径相同，单位为毫秒。回放列只统计换库时复核通过的声明组，失败检查没有完整的模块计数。

| 改动 | 重新定型 | 回放 | 首次 | 重复 | 换库 | 原缓存 | 空缓存 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 增添无关函数 | 0 | 3 | 1149 | 2 | 17 | 1388 | 1368 |
| 增添 `image(Bool)` | 2 | 1 | 1187 | 2 | 22 | 1096 | 1198 |
| 改写为 `if (true) n else 0` | 1 | 2 | 1143 | 2 | 18 | 1087 | 1151 |
| 改为恒等于零 | 拒绝 | — | 1110 | 2 | 19 | 1123 | 1088 |
| 撤去跨包可见的方程 | 拒绝 | — | 1138 | 2 | 16 | 1110 | 1170 |

前三组在新进程中从缓存恢复时均未重新定型，空缓存时均定型三次。三种路径取得相同的定理类型摘要、`image(Nat)` 声明身份和外部引用 `operators.self`。后两组都在 `evaluates` 的同一范围报告类型不符，恢复原库后可继续读取旧结果。

原库和增加重载后的库都对 `operators.self` 签发证明。即使该定理的名字、命题和证明代码没有变化，也只能用原发布的附件补齐原客户证明。另一版的真实附件因发布身份不符而被拒绝。

后续用 `--proof` 的[逐条记录](../../implementation/compiler-sessions.md)核对了上述五组。加入重载后，只有 `untouched` 回放。改写函数体或改为常量零时，`untouched` 和 `sameCall` 都回放。撤去透明性会改变签名记录中的可见方程标志，`sameCall` 也要重新定型。两次拒绝在读取原缓存的新进程中都重现了相同的尝试与回放，空缓存则依次定型三条。上一节四种规则和策略变更都只回放 `unchanged`，都尝试重新定型 `pick`。

### 父角色和子群前提的替换

[换库检查](../../../tools/check_library_changes.py)以[抽象环](../../../tests/installed-toolchain/polynomial/algebra/Ring.lymx)和[子群](../../../tests/installed-toolchain/structures/subgroup/Subgroup.lymx)为基础。每一行的客户文件保持不变，只更换一份库。检查器 `2fa2895f0`，`--case parents --case premises --profile --jobs 2`。时间列与前两节相同，单位为毫秒。

| 改动与客户 | 结果 | 首次 | 重复 | 换库 | 原缓存 | 空缓存 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 乘法字段提升为同型父角色，[省略字典](../../../tests/installed-toolchain/library-changes/client/Choose.lymx) | `withUnit(x)` 同时找到加法与乘法，拒绝 | 1141 | 2 | 28 | 1148 | 1137 |
| 同一改动，[指定加法](../../../tests/installed-toolchain/library-changes/client/Explicit.lymx) | 通过，引用 `algebra.unitLaw` | 1163 | 2 | 25 | 1103 | 1158 |
| 逆元律的底层运算从加法改为乘法，[重新组装环](../../../tests/installed-toolchain/library-changes/client/Rebuild.lymx) | 在传入 `p` 处指出 `semiring.multiplication.op` 与 `additive.base.op` 冲突 | 1204 | 2 | 36 | 1214 | 1161 |
| [闭包证据](../../../tests/installed-toolchain/library-changes/evidence/Closed.lymx)由父角色降为普通字段，[自动查找](../../../tests/installed-toolchain/library-changes/client/Restricted.lymx) | 缺少 `groupAddition → subgroupGroup → Subgroup<A, g, H>` 的最后一项 | 1190 | 2 | 19 | 1167 | 1154 |
| 同一改动，[给出实际字段](../../../tests/installed-toolchain/library-changes/client/Stated.lymx) | 通过，使用原群和闭包证据 | 1213 | 2 | 22 | 1165 | 1247 |

当时五次换库都重新定型目标定理，第一行还回放了无关的 `untouched`。三次失败在换库、原缓存重开、空缓存检查时的消息和位置逐一相同。重新选用原库都能直接恢复。两次成功在新进程中从缓存恢复时没有重新定型。

移走所有源码和库后，`client.choose` 只依赖 `algebra.unitLaw`。原版 `client.restricted` 还经 `subgroupGroup` 依赖 `subgroup.memberExt`。只补前者时保留后者的完整路径，补齐两份附件后没有待核定理或公理。

### 字典查找的声明依赖

[声明组](../../implementation/module-artifacts.md)分别记录显式字段读取和实际搜索过的父角色。仍用上节的客户，再分别向代数包和闭包证据包增加一个无关声明。安装版 `--case parents --case premises --case contexts --profile --jobs 3` 一次运行共 37.80 秒。下表的定型列含失败的尝试，时间列只含同一会话的换库请求。

| 改动 | 定型 | 回放 | 毫秒 |
| --- | --- | --- | ---: |
| 增添独立记录 | 无 | `untouched`、`choose` | 29 |
| 乘法成为父角色，自动查找 | `choose` 歧义 | `untouched` | 26 |
| 同一改动，显式选择加法 | 无 | `explicit` | 25 |
| 改变逆元律依赖的运算 | `rebuild` 共享字段冲突 | 无 | 36 |
| 增添无关定理 | 无 | `restricted` | 21 |
| 闭包证据成为普通字段，自动查找 | `restricted` 缺前提 | 无 | 21 |
| 同一改动，显式传入字段 | 无 | `stated` | 21 |

三条拒绝诊断与原缓存重开和空缓存检查一致。成功项目仍逐项核对定理类型摘要、已选证明和信任报告。原客户附件在移走源码和库后仍能独立补齐。

两个回归还检查容易漏掉的输入。[原先没有父角色](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ContextParentTest.kt)时，客户用构造函数选择第二个字典。将第一个字段改为父角色后，它获得更高优先级，原来自反性可证的等式被拒绝，显式选择第二个字段的定理能回放。[客户没有导入记录名](../../../src/toolchain/src/test/kotlin/lymc/toolchain/OutputParameterTest.kt)时，将 `Reader<C, A>` 的 `A` 改为输出仍会触发重查。输入相同的两个字典变成等优候选，原先用结果类型区分它们的调用被拒绝。

## 安装版复核的资源记录

使用 `d001ad2a9` 构建的检查器，安装目录摘要 `ae2c047834c6258cb161b14f32702a57be756f256cc8f20dbda60a55b2a718ca`，macOS arm64、OpenJDK 28 ea、默认 512 MiB 堆上限。用[资源脚本](../../../tools/README.md#复核阶段的资源与会话)的 `--profile --jobs 3` 在各项目独立的临时用户目录中运行。以下是单次并发运行的观察，阶段计时已开启。

客户输入按字节计。定型列只计客户模块的定型尝试次数。首次和复查列是同一 JVM 的两次检查请求。恢复列是另起进程的 `source-check`。首次保留随包 Prelude 且没有客户缓存，随后两次的客户定型尝试及契约条件生成均为零。三次结果的公开声明、内核规则、依赖摘要和信任汇总相同。

导出列是选定客户证明的导出进程总耗时，附件列只计该客户文件的字节数。复核列为补齐证明和所需实现后独立进程的总耗时，安装和证据两列为其中的 `source-check` 与 `proof-evidence`，后者含按依赖路径核对证明、实现与信任信息。时间单位均为毫秒。末列是该次完整复核的进程峰值 RSS，单位为 MiB。

| 目标 | 输入 | 定型 | 首次 | 复查 | 恢复 | 导出 | 附件 | 复核 | 安装 | 证据 | 峰值 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `client.transAssoc` | 5313 | 15 | 1666 | 4 | 1414 | 1460 | 52675 | 2308 | 2084 | 31 | 454.7 |
| `client.reconsider` | 682 | 5 | 1452 | 2 | 1368 | 1896 | 11156 | 2535 | 2314 | 23 | 465.3 |
| `thirdparty.sameEntryAndGrowth` | 385 | 1 | 1581 | 3 | 1394 | 1627 | 20966 | 2826 | 2509 | 89 | 415.2 |
| `client.insertCommutes` | 5566 | 20 | 1428 | 6 | 1443 | 1685 | 69693 | 2491 | 2193 | 100 | 473.8 |
| `client.automatedSquare` | 5087 | 27 | 2120 | 5 | 1674 | 2011 | 81662 | 2405 | 2083 | 136 | 446.9 |
| `client.limitExecution` | 829 | 4 | 1281 | 3 | 1074 | 1445 | 19222 | 2051 | 1893 | 18 | 413.2 |
| `client.longSaved` | 2151 | 13 | 1314 | 2 | 1174 | 1366 | 18928 | 2002 | 1833 | 13 | 457.2 |
| `client.imageAdd` | 1922 | 8 | 1648 | 4 | 1555 | 1738 | 72067 | 2283 | 2045 | 40 | 468.2 |
| `fixture.quotient.client.useSwap` | 323 | 1 | 1605 | 2 | 1409 | 2154 | 21774 | 2790 | 2530 | 25 | 465.0 |
| `customer.preservedSize` | 2262 | 7 | 1623 | 4 | 1654 | 1729 | 23520 | 2157 | 1951 | 31 | 457.8 |
| `customer.explicitUniverse` | 2480 | 9 | 1572 | 3 | 1530 | 1735 | 22970 | 2771 | 2525 | 31 | 458.7 |

复核进程的大部分时间用于装入并检查基础声明和接口。以自然变换结合律为例，复核进程用时 2,308 毫秒，其中装入和检查环境 2,084 毫秒，目标证据核对 31 毫秒。客户跨进程恢复也要重新装入随包 Prelude，该例的解码与安装分别为 196 和 1,060 毫秒。小于一毫秒的阶段可能显示为零。各组并发负载不同，不能用表中时间排序比较项目复杂度。

另两组以同样的阶段口径分批测量。`client.useBoth` 与索引项目并发，安装目录摘要 `7d5d81a0d091e1c85eaf4d75afdbcfc7124f49c34bd3214b7aee27792374014d`。更新结构替换和分支诊断后，单独复查索引项目，摘要 `087747dd6dca04bd03fc2e8ed8cd79dde489aa7857fc5ed16c9d9429bbd9e5e0`。两组复查与恢复均未重新定型客户模块。

| 目标 | 输入 | 定型 | 首次 | 复查 | 恢复 | 导出 | 附件 | 复核 | 安装 | 证据 | 峰值 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `client.useBoth` | 1003 | 5 | 1174 | 2 | 1139 | 1430 | 17112 | 2368 | 2162 | 31 | 466.3 |
| `client.generated` | 2653 | 10 | 989 | 2 | 871 | 1196 | 20131 | 1949 | 1788 | 21 | 482.5 |

支持多索引后，用 `--case grid --case indexed --profile --jobs 2` 检查十五份证明附件，墙钟 63.04 秒，安装目录摘要 `76eefc6472366c1c15521c6410440cc6cd370045e9de9eff43aa64bcbf33b3e4`。复查和恢复均未重新定型客户模块。

| 目标 | 输入 | 定型 | 首次 | 复查 | 恢复 | 导出 | 附件 | 复核 | 安装 | 证据 | 峰值 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `client.inside` | 1856 | 10 | 1122 | 3 | 1007 | 1346 | 27262 | 5755 | 5347 | 50 | 290.2 |
| `client.generated` | 2653 | 10 | 1156 | 2 | 1027 | 1400 | 20015 | 3836 | 3502 | 37 | 425.6 |

## 发行与性能证据

- 对每组用例记录输入规模、候选数、有效展开和恢复时的重复步骤、三项策略额度、证书字节数、峰值内存及阶段耗时。分别列出冷查、热查、独立进程恢复、生成和复核，附失败诊断与缺失证据。 [性能与资源验收](../../implementation/performance-validation.md)
- 按现行预算运行相关定向回归、完整 Prelude 和受影响的 LymStdlib 源码检查、安装版入口及发布回归。归档工具链版本、用例入口、实际接口和证书摘要、阶段耗时及退出状态。 [工程验证预算](../../../AGENTS.md#验证与完成标准) · [发行验证工具](../../../tools/README.md)
- 三组数学项目和用户自定义启发式求解器均须取得正反例、安装版调用、独立证明复核及资源验证的证据，才能按本路线图验收 v0.1.1。候选设计、仅能在内部 API 调用的实现和未执行的用例按各自状态记录。

## 带索引消息的有状态匹配

[接收器](../../../tests/installed-toolchain/worker-evidence/indexed-match/nested/Receive.lym)检查 `Message<Nat, true, Label.at(n)>`，后一索引的类型随前一个布尔值变化。判别式调用 `inspect`，递增计数器并返回消息。普通回复写入消息的值，重试写入槽号的后继。两支都证明 `m.last == result`。调用者再次匹配已存的消息，取另一个字段，并在合并后读取计数器和写回结果。各支使用外层相同的结果类型。

[执行回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmMutualMatchTest.kt)删除源码，核对 MIR 并运行 JVM。三组槽号和值分别取 `(0, 17)`、`(3, 0)` 和 `(29, 41)`。最后一组的普通回复返回 `((1, 29), (41, 41))`，重试返回 `((1, 41), (30, 30))`。同一组里的两个 `Nat` 字段需要各取各的值。

`--case indexedMatch` 的[独立客户](../../../tests/installed-toolchain/worker-evidence/indexed-match/used/Receive.lymx)引用公开计算入口。与 `mutualMatch`、`families` 并行核验时，客户定理 `used.receipt` 占 13,224 字节，实现附件占 69,268 字节。仅交客户证书不能完成复核，两者一起核验耗时 1.93 秒，峰值约 460 MiB，无剩余前提或额外公理。交换客户实参、用另一个值作为槽号、改写字段或删除 `Message.retry` 分支均被拒绝。这条路径写出了全部分支。

[互归纳回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/MutualInductiveTest.kt)还从已发布的 `Step<1>` 进入另一族并核对证明字段。原主体与所选构造器的类型可能不同，需要同型等式的整体别名在此拒绝。[对应回归](../../../src/semantics/src/test/kotlin/lymc/installation/EffectBranchCorrespondenceTest.kt)检查计算投影的证明，并分别换掉选择的索引项和计算动机。两种变体都可按原类型检查，仍不符合所提交的程序。

## 带索引队列的分支覆盖

[队列](../../../tests/installed-toolchain/worker-evidence/indexed-coverage/nested/Queue.lym)有五个构造器。对 `Queue<Nat, true, State.pending(limit)>`，第一项索引排除 `idle` 和带递归字段的 `paused`。第二项索引的类型随第一项变化，`State.finished` 与 `State.pending(limit)` 的互斥性排除 `end`。只保留 `next` 和 `retry`。把 `end` 的结果改为 `State.pending(0)`，当 `limit` 未知时必须重新覆盖它。

`take` 按分支写入并证明 `c.last == result`，调用者合并另一次匹配的结果，再读取同一个对象。[JVM 回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmIndexedCoverageTest.kt)使用三对输入和两种选择。给定 `(29, 41)`，输出为 `(29, (41, 41))` 和 `(30, (42, 42))`。删除一个排除项不再覆盖全部构造器。只改排除清单的顺序，MIR 和 JVM 的对应检查也都能发现。

[快照回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/IndexedEffectProgramTest.kt)删除提供方源码后重放 `take`，另将程序中可达的 `retry` 删除并重新计算摘要。原核心项在该分支实际写入，不能作为排除证明。对前例的 `Message.empty`，索引冲突时允许省略，改成可能到达的结果时仍拒绝遗漏。

`--case indexCoverage` 与 `indexedMatch`、`transfers` 并行核验，三组耗时 41.30 秒。[客户](../../../tests/installed-toolchain/worker-evidence/indexed-coverage/used/Queue.lymx)的 `used.consumed` 附件 22,657 字节，工作体 83,759 字节。首次定型两个声明，同会话再查和新进程恢复都没有重新定型。缺失实现时不能完成复核，补齐后复核耗时 2.05 秒，峰值约 440 MiB，无剩余前提或额外公理。

## 联合层级约束

`--case category --case unitRules --profile --jobs 2` 同时复核[范畴客户](../../../tests/installed-toolchain/structures/client/FunctorCategory.lymx)和[单位律规则](../../../tests/installed-toolchain/structures/client/Units.lymx)。本轮共 49.67 秒。

- `separateBounds` 使用两个依次复合的函子。首个范畴给出两个独立层级，中间范畴给出后两个未知量各自的上界，最后一个范畴只给出二者的最大值。调换最大值的书写顺序，推断与显式写出四个层级的调用仍由 `refl` 闭合。把两上界合成同一个参数后，第 3、4 个实参均不唯一。
- `unshiftedGuard` 的对象和态射层级都是两个参数的最大值。由 `imax` 的零点推断右侧后，与指定层级的调用比较。换成 `imax(uC,vC)` 和已知左侧 `uC` 时，`vC` 与整个 `imax(uC,vC)` 均可作右侧，拒绝省略第 2 个实参。

两个附件分别为 48,560 和 48,200 字节，新进程复核分别用 1.88 和 1.93 秒。实际公理和待补定理均为空。包内仍有 `funExt`，两个证明各依赖一个只公开签名的定义，分别为 `category.through` 和 `category.guardedTarget`。这检验了在没有计算方程时选择的声明实例，不满足要求所有定义均公开的完整复核条件。原函子和自然变换结合律的独立补证仍通过。

## 同一棵树中的不同容器

[提供方](../../../tests/installed-toolchain/formalization/provider/shapes/Tree.lymx)用嵌套消去器实现 `rebuild`。它分别重建连接节点的两列孩子，对另外四种容器直接保留字段。两个容器的普通消去器次序相反。任意两列上的一步方程 `joinEquation` 以 `refl` 闭合。[客户](../../../tests/installed-toolchain/formalization/client/branching/Shapes.lymx)手写三个动机共同归纳，又从另一发布物导入[策略](../../../tests/installed-toolchain/formalization/provider/companions/Induct.lymx)重做同一证明。两条路线都对任意层级的标签和任意树证明 `rebuild(t) == t`。

安装版 `--case shapes --case nestedTree --profile --jobs 2` 共用 65.48 秒。新客户首次定型五项用时 1,145 毫秒，同会话复查与独立恢复分别为 5 和 1,008 毫秒，均未重新定型。两次策略记录逐项一致，十个分支中仅连接节点和两个非空容器各使用两次改写。给另外四种字段逐一添加孩子假设、遗漏空分支、把第二个容器的动机写成第一个、取错成对字段，都在客户处拒绝。

手写证明 30,181 字节，单独复核留下 `shapes.joinEquation`，补入其 11,686 字节的附件后完整复核用时 1.82 秒。策略直接使用透明方程，32,800 字节的证明独立复核用时 1.80 秒。对普通字段取值与以 `Type` 为标签的计算例也分别完整复核。以上证明均无公理依赖。这是逻辑计算，未给嵌套递归增加 JVM 实现。

## 嵌套消去器的公开权限

[跨包回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/NestedEliminationInterfaceTest.kt)分别覆盖同文件、同包另一文件、公开接口、本地快照，以及先发布容器再单独发布树。原来只隐藏 `Box.stop` 就会使整个模块在发布 `Tree.nestedRec` 时失败。现在普通消去器可独立使用，嵌套消去器的导出和安装同时检查真实遍历依赖。改动接口后重新计算摘要，不能用一个缺少公开 `Box.rec` 的容器发布 `Tree.nestedRec`。

独立客户只导入树就能完整应用公开的嵌套消去器。分支体直接调用 `Box.stop` 仍须导入容器。将两库换成隐藏空构造器的版本，嵌套调用失败，原普通归纳通过，重新装入原版后恢复。这里同一棵树的声明未变。安装版另用 `--case shapes --case familyReads --profile --jobs 2` 检查混合容器的归纳与互归纳库的更换，耗时 33.60 秒，六份附件均通过预定复核。

## 嵌套证明块的声明依赖

安装版 `--case branchReads --case familyReads --profile --jobs 2` 用时 34.47 秒。[混合容器的客户原文](../../../tests/installed-toolchain/formalization/client/branching/Shapes.lymx)包含四条定理和一个逻辑函数。只在定义方增加无关记录时，四条定理全部回放，函数 `pick` 按源码检查。在策略内部把原计划包装进单元素序列时，定理中只有 `planned` 重新定型。恢复进程和干净重建得到相同的目标类型和实际依赖。

把两个伴随动机交换后，手写证明仍回放，`@simplifyBoth` 在第 38 行拒绝错误的列表动机。单独隐藏 `Chain.stop` 则第 10 行的 `@induct` 已无法使用 `Tree.nestedRec`。同会话换库、独立进程和干净重建都在相同位置拒绝。客户的 `branching.rebuilt` 单独复核时待补 `shapes.joinEquation`，补齐后完整复核用时 1.63 秒，无公理依赖。

[声明级回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/NestedProofReplayTest.kt)还在 `@have` 和尾随证明块里分别改动前一个失败分支。将原先不适用的定理改成匹配当前类型，或者发布原来找不到的定理，都会使相应的 `@first` 重新选择证明。后一个分支的旧证书虽然仍然有效，不能据此跳过首次成功分支的选择。

## 局部证据与策略配置

[策略库](../../../tests/installed-toolchain/library-changes/plans/Choose.lymx)的 `choose` 同时接收当前证明项、尾随证明块和上下文中的 `Switch`。[客户](../../../tests/installed-toolchain/library-changes/client/Local.lymx)分别使用普通局部证据、显式的开关、以及在 `check` 里经由实例取得的开关。安装版 `--case planReads --profile --jobs 1` 用时 42.65 秒。

| 对同一份客户变更策略库 | 实际重新定型 | `client.configured` 的结果 |
| --- | --- | --- |
| 只将没有执行的尾随块所用的 `fallback` 改为接收布尔量 | 无 | 仍引用 `plans.direct` |
| 默认开关从真改为假 | `configured` | 转而引用 `plans.fallback` |
| 关闭默认开关后再改 `fallback` 的参数类型 | `configured` | 第 22 行第 34 列的 `@apply` 拒绝，其他两条定理回放成功 |

同会话换库、独立进程恢复与干净重建的结论一致。原客户与新客户各自发布，证明分别为 9,531 与 9,534 字节。移走生成材料，分别补入对应发布的 `direct` 或 `fallback`，完整复核用时 1.62 和 1.64 秒，均无公理依赖。另有[回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/NestedProofReplayTest.kt)检验缺失的实例构造函数后来出现时，先前失败的备选分支能被重新选中。

`--case ringReads` 现将[手写平方展开](../../../tests/installed-toolchain/polynomial/client/Checked.lymx)与[六条自动证明](../../../tests/installed-toolchain/polynomial/client/Basic.lymx)放在同一模块，逐份核对源文件摘要。只增加未用的策略时七条全部回放。把正规化深度由 16 改为 12 时，六条自动证明重查，只有用局部值逐步构造多项式的 `checkedSquare` 回放。深度为零仍在第一条自动证明处失败。此次自动平方展开的附件为 70,708 字节，补证后完整复核用时 1.95 秒。[早期的六条定理记录](#多项式策略的替换)采用单文件输入。
