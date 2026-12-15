# 编译会话与模块复用

检查器和 JVM 编译器通过 [CompilationSession](../../src/toolchain/src/main/kotlin/lymc/toolchain/CompilationSession.kt) 取得受检程序。复用分为会话快照、随安装包提供的 Prelude 发布物和本机模块工件。三者的有效期和核验工作不同。

## 会话边界

命令行按请求创建和关闭会话。进程内调用方可以在同一会话反复调用 `check(files, roots)` 或 `checkProject(plan)`。会话串行执行检查，拒绝重入。关闭会话会清空其快照并阻止新检查。切换外部库时，`replaceLibraries` 先读取整组新输入并检查提供方冲突，后续请求再按实际依赖判断能否复用。

| 路径 | 复用条件与重新执行的工作 |
| --- | --- |
| 工作区语法树 | [ModuleSources](../../src/toolchain/src/main/kotlin/lymc/toolchain/ModuleSources.kt) 重新发现可达文件并读取正文。路径、内容摘要和原生绑定许可相容时复用之前的解析结果。 |
| 会话内模块 | [ModuleChecker](../../src/toolchain/src/main/kotlin/lymc/toolchain/ModuleChecker.kt) 建立本次作用域和有序依赖。源码版本及已安装的提供方一致时可以复用受检模块。类加载器中未变的随附 Prelude 可以直接复用已安装快照。 |
| 发行版 Prelude | 从定义检查器的 JAR 读取[随包发布物](../../src/toolchain/src/main/kotlin/lymc/toolchain/BundledPreludeReplay.kt)。新进程核对清单源码与载荷摘要，直接读取文件作用域和重导出。普通导入按发布签名安装定理，独立复核检查证明。显式导入的公理模块独立处理。 |
| 本机工件 | 安装版绑定工具链、JVM、求证预算、有序源码及提供方身份。命中时重放声明、证明和程序对应关系。单个声明组还可按受支持的读取记录复用。损坏或不匹配的本机记录回退到源码检查。 |

在同一进程内，源码检查、源码声明查询及无源码库客户可以共享一份已经完整核验的构造性 Prelude。只安装了定理签名的快照不能提供本地证明，也不能用于要求完整证据的请求。共享结果没有用户模块依赖和受信公理，因此后续用户声明失败不会撤销这一份引导结果。库客户仍按本次选择核对并安装提供方。工作区 Prelude 审计、显式冷查和读集观察独立执行。若持久工件请求显式使用已经检查的构造性 Prelude，提供方身份仍按本次工具链、源码修订和引导检查策略计算。持久工件恢复的结果不能写入共享槽。安装后的会话快照保留资源源码的版本与符号，不再保留整套随包 Prelude 的语法树。[会话回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/CompilationSessionTest.kt) · [完整引导](logical-bootstrap.md#prelude-模块)

普通请求在提交前重新核对项目清单、包目录、源码内容、取消和会话状态。有暂存记录时，在发布锁内核对并提交输出，再逐个发布缓存文件。成功后用本次可达的源码和模块替换会话快照。检查或输出失败时保留上一次成功快照。缓存写入失败可以单独报告。[提交与恢复](logical-bootstrap.md#跨进程模块恢复) · [工件回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/ModuleReplayCacheTest.kt)

客户用可信渠道取得的摘要选择薄接口，随附 Prelude 由所选工具链固定。两者在导入时核对发布身份、依赖和类型，按签名使用定理和契约。薄接口省去定理证明项。查询纯函数的公理依赖会计入其后件使用的公理，隐藏声明仍不可由客户直接访问。需要独立复核时，另用 `lym-maintenance verify-proof` 检查与该次逻辑发布匹配的证明附件。[独立发布](logical-bootstrap.md#独立发布与无源码导入) · [证明附件示例](../../tools/README.md#独立复核普通定理) · [安装测试](../../src/semantics/src/test/kotlin/lymc/installation/ProgramInstallationTest.kt)

顶层数据值的声明组保存受检定义及其无参程序。回放时核对依赖的阶段、值或函数的调用形式和已读取的等式，并重新检查程序对应关系。依赖改为幽灵计算后，客户的普通函数不能继续读取旧值。[值的恢复与失效](../../src/toolchain/src/test/kotlin/lymc/toolchain/TopLevelValueTest.kt)

## 冷检查与复用记录

- `lymc check --cold` 从源码检查，关闭随包发布物和本机持久工件的复用。测量安装版首次启动时，使用新进程和空用户缓存，保留默认导入。
- `lymc check --json --work` 的 `moduleChecks` 列出重新检查、会话内复用、重放恢复及本机发布情况，以及定型尝试、契约条件和证明组重放次数。恢复仍有安装与核验成本。
- `lymc goal` 与 `lymc check --reads` 以独立请求收集当前位置的目标或实际读取记录，不覆盖普通请求的模块快照。工作区目标只匹配选定文件的绝对路径。即使没有本机缓存，安装版也可从发布物导入 Prelude，用户模块仍从源码检查。读集观察需要记录 Prelude 内部的查询，须重新定型。
- `lym-maintenance check-session FILE` 在同一个检查会话中对相同的显式源文件请求检查两次。输出 JSON 的 `first` 和 `repeat` 分别给出带 `moduleChecks` 工作量的完整报告。`--timings` 另记 `session-first` 与 `session-repeat` 两次请求的耗时，包含各自的输入检查、定型或恢复和发布。不强制第一轮重建，须查看 `rebuilt`、`restored` 和 `reused`。
- `check-session` 可用一个或多个 `--next-library FILE SHA256` 指定下一次检查的**完整库集合**。在原会话中调用 `replaceLibraries`，核对每份输入的摘要，保持源码列表和策略预算不变，再检查一次。结果记入 `replaced`，计时阶段 `session-replaced` 包括读入新库。未变化的库也要列在新集合中。第一轮检查失败时没有 `repeat`，仍会尝试显式指定的替换。检查阶段的失败记录在对应报告的 `diagnostics`，任一阶段失败都以非零状态退出。
- `--proof NAME` 要求在每次检查后用该次结果回放指定的公开源码定理。报告的 `proofReplay` 保存实际声明名、长度受限的命题文字、完整核心类型编码的摘要、回放的证书数、到达的不透明定理和公理。各次回放单独计时，例如 `proof-replaced`。类型摘要用于对照同一工具链下的同一输入，发布身份仍由库摘要固定。此处复用本次检查环境，独立复核见[证明附件](../../tools/README.md#单独验收安装版证明附件)。
- `--proof` 还会输出 `declarationWork`。每项含客户源码模块、声明身份和操作。`elaborate` 表示一次定型尝试，前向依赖未就绪时同一声明可出现多次。`replay` 表示成功回放一组证明。带副作用的函数可能同时有两种记录，先重新定型函数体，再检查已保存的条件证明。整模块复用或恢复没有逐条事件。检查失败时仍保留已发生的工作，不代表这些声明已发布。记录不参与缓存选择，未指定 `--proof` 时不收集。
- `--timings` 向标准错误报告实际进入的阶段。源码检查、降级、宿主编译和独立运行需分别测量。[检查输出](../../src/toolchain/src/main/kotlin/lymc/cli/check/CheckOutput.kt) · [性能和资源验收](performance-validation.md#冷热会话)

## 定位启动成本

在同一安装版本上比较 `lymc check --timings --json --work FILE` 与 `lymc check --cold --timings --json --work FILE`。只检查构造性 Prelude 时可用安装目录的 `libexec/lym-maintenance prelude --cold --timings --json`。将标准错误与 JSON 分开保存。

检查已发布库的客户时，`lymc check --timings --work --library FILE SHA256 CLIENT` 可以同时报告 `imported=[trees]` 和 `restored=[<prelude>]`。前者表示导入了 `trees` 的公开接口，后者表示本次恢复了 Prelude。普通安装版从随包发布物导入签名，省去内部定理的证明核验。`elaborationAttempts=0` 表示没有重新定型，`replayedProofGroups` 只统计单独复用的证明组。恢复本机源码工件时这两个计数也可以为零，此时内核仍会核验证明。

| 阶段 | 记录范围 |
| --- | --- |
| `source-inputs` | 读取或复用安装清单、组织输入、解析直接请求的文件。 |
| `prelude-read-parse` | 源码路径按包读取、计算文本摘要并解析清单源码。 |
| `prelude-scope` | 源码路径确定声明身份、导入、重导出和文件权限。 |
| `prelude-decode` | 核对清单源码及完整载荷摘要，解码随包的文件作用域和声明。只有独立复核会解码定理及纯程序后件的证明图。 |
| `prelude-cache-load` | 尝试读取本机工件。是否成功恢复见 `moduleChecks`。 |
| `prelude-install` | 同包文件共用只读的包内可见名，各自保留导入和已成功安装的本地声明。安装器据此检查引用并核对发布签名。源码检查、本机工件恢复和独立复核还会核验证明。 |
| `prelude-reuse` | 复用已安装的随包模块。仅当本次请求需要源码定型时，才从可达包收集泛型参数数量和主构造器信息。 |

上表各阶段包含在 `source-check` 内。检查结果按需生成 JVM 链接所需的来源、参数分组和成员索引。保留检查结果时，也会保留可达包的导出和符号信息。多次检查共用同一类加载器的资源清单，每次仍核对当前源码和提供方是否冲突。

## 发布、重放与独立复核

[程序完成证明](../../src/semantics/src/main/kotlin/lymc/installation/EffectCompletionProof.kt)在构造后续计算的证明时保留首个可独立封闭的片段，之后每遇到八个可分割位置再封闭一次。中间各步直接进入外层证明，避免逐层重复封闭相近的局部上下文。具名调用的外层绑定和分支末尾直接复用相应证据。每处显式堆断言仍保留独立证据，包括未被后件使用的断言。重放按相同次序重建各处目标与根证明，逐个核对。[证明点替换反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectTerminationTest.kt)

判断一次调用能否保持某个读数时，[读写范围检查](../../src/semantics/src/main/kotlin/lymc/installation/LinkedHeapFrame.kt)先从接收者范围取得实际地址。若地址相同，不能用对象分离证明保持。否则先查本次调用堆的分配描述，再按需搜索已证的不等式。各条成功路径都须交付 kernel 可复核的证据。[同址和分离用例](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalObservationTest.kt)

| 阶段 | 记录范围 |
| --- | --- |
| `cache-publish` | 启用本机工件时，核对输入并提交输出及暂存记录。是否实际写入见 `moduleChecks`。 |
| `publication` | 准备并写入逻辑库、证明附件或 JVM 发布物。可能包含宿主编译、输出和提交。 |
| `proof-replay` | 对选定源码定理执行重放，可跟踪依赖。 |
| `proof-read` | 一次统计根附件和所有补证的摘要核对与解码。补证的逻辑接口须与根附件逐字节相同。 |
| `proof-interfaces` | 从根附件解码逻辑接口。独立复核所需的环境安装另计入 `source-check`。 |
| `proof-evidence` | 一次统计依赖遍历、各份证据及私有引理的独立核验和完整性检查。 |

`--timings` 在阶段结束或失败时报告墙钟毫秒。若 JVM 支持且已启用相应计数，还会报告当前线程累计分配字节数 `threadBytes`、当前线程 CPU 纳秒 `threadCpuNs` 和进程 CPU 纳秒 `processCpuNs`。进程数值包含即时编译和 GC 等其他线程，短阶段可能因采样粒度显示为零。父阶段包含子阶段，不宜相加。整条命令的 CPU 时间、峰值 RSS 和 GC 需另行测量。
