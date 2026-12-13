# 编译会话与模块复用

检查器和 JVM 编译器通过 [CompilationSession](../../src/toolchain/src/main/kotlin/lymc/toolchain/CompilationSession.kt) 取得受检程序。复用分为会话快照、随安装包提供的 Prelude 重放输入和本机模块工件。三者的有效期和核验工作不同。

## 会话边界

命令行按请求创建和关闭会话。进程内调用方可以在同一会话反复调用 `check(files, roots)` 或 `checkProject(plan)`。会话串行执行检查，拒绝重入。关闭会话会清空其快照并阻止新检查。切换外部库时，`replaceLibraries` 先读取整组新输入并检查提供方冲突，后续请求再按实际依赖判断能否复用。

| 路径 | 复用条件与重新执行的工作 |
| --- | --- |
| 工作区语法树 | [ModuleSources](../../src/toolchain/src/main/kotlin/lymc/toolchain/ModuleSources.kt) 重新发现可达文件并读取正文。路径、内容摘要和原生绑定许可相容时复用之前的解析结果。 |
| 会话内模块 | [ModuleChecker](../../src/toolchain/src/main/kotlin/lymc/toolchain/ModuleChecker.kt) 建立本次作用域和有序依赖。源码版本及已安装的提供方一致时可以复用受检模块。类加载器中未变的随附 Prelude 可以直接复用已安装快照。 |
| 发行版 Prelude | 构造性清单组成一个模块。构建时在整组声明之间共享相同的 Core 子项，保留绑定名和来源。新进程读取清单源码、建立作用域并核对[随包重放输入](../../src/toolchain/src/main/kotlin/lymc/toolchain/BundledPreludeReplay.kt)，逐项安装并核验。只从定义检查器的 JAR 读取重放输入。显式导入的公理模块独立处理。 |
| 本机工件 | 安装版绑定工具链、JVM、求证预算、有序源码及提供方身份。命中时重放声明、证明和程序对应关系。单个声明组还可按受支持的读取记录复用。损坏或不匹配的本机记录回退到源码检查。 |

普通进程内会话可以共享一份独立安装成功的构造性 Prelude。源码检查、源码声明查询及无源码库客户都可使用它。共享结果没有用户模块依赖和受信公理，因此后续用户声明失败不会撤销这一份引导结果。库客户仍按本次选择核对并安装提供方。工作区 Prelude 审计、显式冷查和读集观察独立执行。若持久工件请求显式使用已经检查的构造性 Prelude，提供方身份仍按本次工具链、源码修订和引导检查策略计算。持久工件恢复的结果不能写入共享槽。安装后的会话快照保留资源源码的版本与符号，不再保留整套随包 Prelude 的语法树。[会话回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/CompilationSessionTest.kt) · [完整引导](logical-bootstrap.md#prelude-模块)

普通请求在提交前重新核对项目清单、包目录、源码内容、取消和会话状态。有暂存记录时，在发布锁内核对并提交输出，再逐个发布缓存文件。成功后用本次可达的源码和模块替换会话快照。检查或输出失败时保留上一次成功快照。缓存写入失败可以单独报告。[提交与恢复](logical-bootstrap.md#跨进程模块恢复) · [工件回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/ModuleReplayCacheTest.kt)

客户用可信渠道取得的摘要选择薄接口。导入时核对文件、依赖身份、公开类型和透明方程，采信发布方的公开契约和定理。薄接口省去定理证明项。查询纯函数的公理依赖会计入其后件使用的公理，隐藏声明仍不可由客户直接访问。需要独立复核时，另用 `lym-maintenance verify-proof` 检查与该次逻辑发布匹配的证明附件。[独立发布](logical-bootstrap.md#独立发布与无源码导入) · [证明附件示例](../../tools/README.md#独立复核普通定理) · [安装测试](../../src/semantics/src/test/kotlin/lymc/installation/ProgramInstallationTest.kt)

## 冷检查与复用记录

- `lymc check --cold` 从源码检查，关闭随包重放和本机持久工件读写。普通新进程仍可使用这两类重放输入。
- `lymc check --json --work` 的 `moduleChecks` 列出重新检查、会话内复用、重放恢复及本机发布情况，以及定型尝试、契约条件和证明组重放次数。恢复仍有安装与核验成本。
- `lymc goal` 与 `lymc check --reads` 以独立请求收集当前位置的目标或实际读取记录，不覆盖普通请求的模块快照。工作区目标只匹配选定文件的绝对路径，可以复用已安装的随包 Prelude，仍从源码检查用户模块。读集观察需要记录 Prelude 内部的查询，须重新定型。
- `--timings` 向标准错误报告实际进入的阶段。源码检查、降级、宿主编译和独立运行需分别测量。[检查输出](../../src/toolchain/src/main/kotlin/lymc/cli/check/CheckOutput.kt) · [性能和资源验收](performance-validation.md#冷热会话)

## 定位启动成本

在同一安装版本上比较 `lymc check --timings --json --work FILE` 与 `lymc check --cold --timings --json --work FILE`。只检查构造性 Prelude 时可用安装目录的 `libexec/lym-maintenance prelude --cold --timings --json`。将标准错误与 JSON 分开保存。

检查已发布库的客户时，`lymc check --timings --work --library FILE SHA256 CLIENT` 可以同时报告 `imported=[trees]` 和 `restored=[<prelude>]`。前者表示导入了 `trees` 的公开接口，后者表示从重放材料安装了 Prelude。`elaborationAttempts=0` 表示没有重新定型，`replayedProofGroups` 只统计单独复用的证明组。整模块重放时这两个计数都可以为零，内核仍会检查重放材料中的证明项。

| 阶段 | 记录范围 |
| --- | --- |
| `source-inputs` | 读取清单、组织输入、解析直接请求的文件。 |
| `prelude-read-parse` | 按包读取、计算文本摘要并解析清单源码。 |
| `prelude-scope` | 确定声明身份、导入、重导出和文件权限。 |
| `prelude-decode`、`prelude-cache-load` | 分别尝试读取随包重放输入和本机工件。是否成功恢复见 `moduleChecks`。 |
| `prelude-install` | 安装器在完整源码定型或重放时核验声明、程序与证明。被拒的本机工件可能导致再次安装。 |
| `prelude-reuse` | 直接复用已安装的随包模块，在当前请求登记符号。 |

这些阶段包含在 `source-check` 内。若 JVM 支持并已开启线程分配统计，`threadBytes` 为本次阶段执行线程累计分配的字节数，包含嵌套阶段。进程峰值和 GC 需另行测量。
