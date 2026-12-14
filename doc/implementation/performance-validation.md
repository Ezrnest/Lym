# 性能与资源验收

按改动范围选择定向检查。测试运行使用 JDK 28 preview，常规堆上限 512 MiB。Gradle 将测试类分派给多个 JVM，工具链组至多四个进程，JVM 集成组至多三个进程。同一 JVM 可以依次执行多个测试类。 [验证工具](../../tools/README.md)

构建发行包时，`:toolchain:compileBundledPrelude` 从源码检查完整 Prelude 并生成含作用域和证明的发布物，单独使用 1 GiB 堆上限。冷查基准和安装版验收仍使用 512 MiB。

| 验证项 | 命令 | 范围 |
| --- | --- | --- |
| 依赖边界 | `./gradlew :foundationTest` | 检查生产源码及项目之间的依赖方向，快速验证限 1 分钟。 |
| 受影响的功能 | `./gradlew :<模块>:test --tests <类或方法>` | 编译、环境准备及选中的检查共用 3 分钟。跨库 JVM 回归用 `:backend-jvm:integrationTest`。 |
| 随附 Prelude 冷查 | `./gradlew :measureColdPrelude` | 用已安装检查器冷查构造性 Prelude，并分别保存声明证据和进程资源。 |
| 正式发行验收 | `timeout 900 ./gradlew releaseCheck --rerun-tasks --continue` | 15 分钟总墙钟，覆盖编译、测试、安装和独立客户。 |

## 完整程序成本

按实际入口测量源码检查、证明构造、kernel 首检或重放、目标生成及核验、宿主编译、链接和运行。`lymc` 的检查、应用构建、`publish`、`publish-jvm`、`link-jvm` 和 `lym-maintenance` 的 `prelude`、`replay`、`check-session`、`export-proof`、`export-worker`、`verify-proof` 支持 `--timings`。把标准错误中的[阶段计时](compiler-sessions.md)与标准输出分开保存。在 Linux 上可用 `/usr/bin/time -f '%e %U %S %M'` 分别记录每个进程的墙钟秒、用户 CPU 秒、内核 CPU 秒和峰值 RSS（KiB）。按顺序累计各命令的 CPU 时间，峰值取各命令的最大值。不要把累计分配量当成峰值驻留量。对于编译期的热点，可用 JFR 采样调用栈、分配与 GC，记录中保留机器、工具链、输入和冷热条件。采样会改变耗时，发布门槛用普通运行。

先关闭 `--timings` 测量整条命令。需要区分阶段时，再用相同输入和缓存条件开启计时。进程 CPU 包含 JIT 和 GC 等后台工作，不能按主线程耗时推算。要判断短命令对 JIT 的敏感性，可临时运行 `LYMC_OPTS=-XX:TieredStopAtLevel=1 lymc check FILE`，维护命令使用 `LYM_MAINTENANCE_OPTS`。同时对照默认 JVM 下的源码重建和连续编辑，记录各自的结果。[分层编译对照](../roadmap/v0.1.1/acceptance.md#分层编译与计时开销)

以同一个受检程序比较构造与核验时，固定实际证明、命题、声明环境和展开权限。分别记录唯一 Core 节点、证书字节、线程累计分配和实际墙钟。JVM 样例另测宿主编译及执行。逐例冷查时，每份完整输入在 180 秒内完成 Lym 检查及需要的转换核验。反例须在指定阶段命中对应义务。 [完整契约快排](../../examples/program-contracts/README.md#完整契约快排) · [基准入口](../../tools/benchmarks/README.md)

## 冷热会话

区分新进程空缓存冷查、同一会话复查、只编辑一条声明、跨进程安装工件和独立客户检查。在空白用户目录运行 `lym-maintenance check-session --timings FILE`，然后在相同目录以新进程运行 `lymc check --timings --json --work FILE`，逐次核对包、接口、信任汇总和实际重检范围。普通安装版的首次启动使用新进程和空缓存，保留随包发布物。用 `lymc check --timings --work FILE` 记录解码和安装耗时。显式 `--cold` 从源码引导，单独记录。已完整核验的构造性 Prelude 可在同一进程的源码会话之间共享。显式冷查、工作区 Prelude、独立工件和各自的读集观察按实际请求校验。对用户模块记录重做的定型、生成并核验的契约和本地发布次数。更换源码、作用域、工件或依赖后，仍在本次环境核验相关证据。 [会话回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/CompilationSessionTest.kt) · [跨进程示例](../../tests/fixtures/program-contracts/incremental-fields/README.md)

JVM 测试对同一个已核验的正向候选可复用结构断言、代码生成和执行所需的结果。MIR 与 JVM 的独立核验各自在其候选表示上拒绝错误。删源客户必须检查自己的契约，跨库链接须绑定消费者实际使用的实现。 [架构与转换核验](architecture.md#编译转换核验)

## 内存超限排查

记录线程累计分配、采样堆峰值、进程峰值 RSS、GC 次数和耗时，以及关闭会话后的保留量。累计分配包括已经释放的对象，采样峰值可能漏掉采样间隔中的尖峰。[证明附件的资源复验](../../tools/README.md#复核阶段的资源与会话)逐进程取得峰值 RSS，保留定型次数与阶段计时。定位是证明展开、重复归约、保留多轮快照还是宿主编译之后，再调整数据的复用和生命周期。对比不同版本时采用相同输入和配置，并标出任何环境变化。 [随附 Prelude 冷检查](../../tools/benchmarks/README.md#随附-prelude-冷检查)
