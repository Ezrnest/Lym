# 逻辑检查器与模块安装

轻量发行包 `lymc-checker` 提供 `lymc` 命令，用于检查与发布逻辑模块，并查询声明和证明目标。完整 JVM 发行包的 `lymc` 共用这些命令。独立检查器依赖 kernel、semantics、frontend 和 toolchain。逻辑声明由 kernel 核验，普通程序还需要 SIR 与受检核心定义的对应检查。 [编译与执行架构](architecture.md)

v0.1.0 通过实际 JVM 产物核验程序的运行表现。下文中的参考执行与单次运行认证记录属于暂停前的实测。`src/reference` 保留源码与测试，退出发行项目与验收。源码证明、契约、模块签发、对应检查和独立转换核验仍属本版范围。 [版本边界](../language-reference/capabilities.md)

## 构建和使用

在仓库根目录执行 `./gradlew :toolchain:installDist`。启动器位于 `src/toolchain/build/install/lymc-checker/bin/lymc`。例如将以下两行保存为 `Same.lymx`。

```lym
package demo
public theorem same<A: Type>(x: A): x == x by proof { @exact(refl) }
```

```sh
src/toolchain/build/install/lymc-checker/bin/lymc check Same.lymx
src/toolchain/build/install/lymc-checker/bin/lymc lookup demo.same Same.lymx
src/toolchain/build/install/lymc-checker/bin/lymc goal 2 58 Same.lymx
src/toolchain/build/install/lymc-checker/bin/lymc check --reads Same.lymx
```

`check` 给出包的公开声明和显式公理。`lookup` 给出声明身份、类型、来源和该声明传递依赖的公理。`goal` 按从 1 起算的行列查询当前位置所进入的最内层证明块或动作，显示实际目标和局部绑定。证明构造失败时仍可读取已经形成的目标。`check --reads` 记录候选查询与实际展开的等式。以 JSON 输出时，这些记录位于 `dependencyReads`。普通输入错误与用法错误的退出码分别为 1 与 2。导入其他源码包时通过 `--source-root DIR` 指定根目录，包名须对应文件的相对目录。`lym.*` 的 Prelude 源码由工具链内的维护入口检查。 [本地证明复验](../../tools/README.md#维护入口)

### 项目检查与编译

在项目目录或其子目录执行 `lymc check` 时，工具链向上查找最近的 `lym.project`。也可用 `--project DIR` 指定查找起点。检查和编译共用会话及模块安装规则。每个源包的显式导入以它所属项目的可达依赖为范围。运行目标绑定清单指定文件中的受检函数，只有一个目标时允许省略目标名。项目可选择已安装的 LymStdlib 版本，检查使用其薄接口，JVM 链接按实际调用和布局需求装入相应库。项目可用 `use-native` 显式选择宿主实现。 [已发布的 LymStdlib](../stdlib/README.md#扩展库) · [项目入口回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/ProjectEntryTest.kt)

`lymc lookup NAME --project DIR` 从同一项目的受检公开接口查找声明，适用于只有逻辑声明的项目。重导出返回原声明的类型、来源与信任摘要。 [项目查询回归](../../src/toolchain/src/test/kotlin/lymc/cli/check/LogicCheckTest.kt)

`lymc lookup NAME FILE` 按该源码文件的词法作用域查找，支持该文件的导入别名和私有声明。来自其他文件的声明须在该作用域可见。

`lymc goal LINE COLUMN FILE --project DIR` 按项目的源码范围与依赖查找指定位置的证明目标。`FILE` 可使用绝对路径或相对于 `DIR` 的路径。查询可以读取未完成证明中已经形成的目标与局部绑定。

`lymc check --project DIR --reads` 沿同一项目范围记录本次定型查询的候选及实际展开的等式。观察请求检查实际源码，暂停本机快照的读取和发布。`check --work` 可以单独查询正常检查的增量复用计数。

`lymc publish --project DIR --output api.lymlib` 发布清单检查范围内的根项目源码包。`lymc publish-jvm --project DIR --interface api.lymlib --jar api.jar` 同时发布 JVM 实现。可用 `--module NAME` 指定模块名，默认使用按名称排序的首个发布包。库发布选择公开声明作为运行入口，清单中的 `run` 继续用于应用编译。

源码项目依赖可以参与提供方检查，例如为将被擦除的证明提供引理。公开签名、显式透明的计算方程、重导出或 JVM 实现需要依赖时，发布须改用该依赖单独签发的工件。清单所选的 LymStdlib 通过已安装的薄接口和 JVM 库进入同一流程。客户可以用 `--library` 和 `--jvm-library` 独立消费提供方工件，并由自己的清单选定 LymStdlib 版本。

~~~sh
lymc check --project . --work
lymc start --project . --jar start.jar
~~~

### Prelude 模块

```sh
./gradlew buildPrelude
src/toolchain/build/install/lymc-checker/libexec/lym-maintenance prelude --source-root prelude --work
src/toolchain/build/install/lymc-checker/libexec/lym-maintenance prelude --source lym/math/nat/Arithmetic.lymx --json
```

`buildPrelude` 安装检查器，再调用其内置维护入口检查安装包内的源码。指定 `--source-root` 时，工作区检查沿用安装包内的有序发行清单，只读取其中列出的相对路径。清单文件缺失、包名不符或符号链接指向根目录之外都会报错。`--cold` 可从同一份源码重新核验。本地构建的源码身份和复用由编译器管理。

`--source` 按清单中的完整相对路径选取一个文件，`--package` 按完整包名选取一个包。两者只筛选显示范围。检查仍在同一次 `<prelude>` 模块构建或恢复中完成。使用 `--json` 可读取结构化报告，省略选择器时报告清单中的全部文件。每条记录保留源码归属及受检的 Core 声明身份、种类、类型、是否留有本地证明及依赖的显式公理。未关联到 Core 声明的源符号记为 `core: null`。`localProofAvailable` 表示本次受检模块持有证明项，生成报告不额外发起证明重放。`manifestSourceCount` 是本工具链清单的文件数，`kernelRules` 列出本次 Prelude 环境已登记的计算规则，包括 `quotient.lift-mk.v1`。

构造性 Prelude 包含 `Fact`、`Nonempty`、命题等价与反置的证明，以及从给定 `Decidable` 构造结果的定义与定理。`dec_em` 使用调用者传入的判定。`Exists` 和 `Nonempty` 的主构造器可以照常调用，见证只能通过该族允许的命题消去使用。 [Kernel 消去与投影规则](../kernel-rule-spec.md)

`UInt8` 使用带范围证明的普通数据定义，文本原语沿用 UTF-16 码元索引。LymStdlib 的 `lym.text.laws` 提供判空与切片定理，`lym.program.files` 提供文件读写结果类型。 [定向重放与签发](../../src/toolchain/src/test/kotlin/lymc/toolchain/CompilationSessionTest.kt)

Prelude 提供带异常类别计数的 `ExceptionCallbackResult` 及其结果投影。逻辑代码可用 `interpretNoThrow` 将公开无异常计算嵌入另一异常载体，也可用 `SupportedNative` 中的关系和界限引理描述实际回调结果。 [异常回调结果](../../prelude/lym/program/exception/Basic.lymx) · [计算嵌入](../../prelude/lym/program/linking/ExceptionCarriers.lymx) · [回调关系与界限](../../prelude/lym/program/semantics/callable/SupportedNative.lymx)

良基递归的 `ghost` 可访问性见证位于 `Type`，按受检的实际索引规则擦除。 [良基递归定义](../../prelude/lym/logic/wellfounded/Accessibility.lymx) · [擦除规则](#单索引递归的擦除)

随附 Prelude 原样签发证明计划及其组合函数、结构化工作体条件和带调用守卫的递归组定理。`checkedStructuralWorker` 和 `guardedGroupWlp` 可重放，公理摘要为空。源码策略调用将使用这份受检计划定义。 [证明计划](../../prelude/lym/proof/plan/Basic.lymx) · [结构化条件](../../prelude/lym/program/semantics/WorkerConditions.lymx) · [递归组定理](../../prelude/lym/program/semantics/GuardedCalls.lymx)

集合库沿用受检记录和函数调用。`Subtype.value<A, P>` 作为函数值时，前端定型为只接收一个记录的函数，函数体投影实际受检的字段。擦除和 JVM 使用已有闭包及字段读取机制。`resultForgetProof` 通过 `Result.map` 调用这一投影，复用同一个 `Result` 的构造器及错误载荷。`ListBounds` 提供数值上界、布尔判定和列表索引证明之间的转换。 [Result 源码](../../prelude/lym/collections/Result.lymx) · [列表索引界限](../../prelude/lym/collections/ListBounds.lymx)

需要推断应用头时，整次匹配成功后才提交由它推得的实参和层级。失败后可以按归约后的目标重新匹配。这让 `resultForgetsProofOnSuccess` 在分支里直接调用 `Subtype.property(item)`，由实际记录确定泛型与谓词。 [应用推断](../../src/frontend/src/main/kotlin/lymc/elab/TelescopeInference.kt)

`resultSuccess` 的错误分支从实际结果的安全证明导出 `False`。对应核验确认空消去使用受检空归纳族及其实际主体。运行特化判定主体为可擦除的 `Prop` 证明后，只保留结果布局，在 MIR 中记录不可达表达式。已饱和的显式消去器在前缀实参也可擦除时共用这一规则。JVM 若到达该表达式，会产生宿主断言失败。空数据族的运行主体需要独立保留求值。 [运行准入](../../src/semantics/src/main/kotlin/lymc/installation/PureExecutionEntry.kt) · [MIR 核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedMir.kt)

逻辑、纯函数与效果程序的受检源码签名都记录 `context` 参数的位置，公开接口和本机构建快照保留这一信息。省略实参时，定型按所需类型从最近的适用词法层选择实际值。同层优先精确匹配，定义相等的值合并。LymStdlib 中 `lym.collections.list` 的 `List.contains` 以此选择比较器。具名效果调用、递归组调用和方法调用沿用同一词法选择规则。源码写出的实参按源码顺序求值，随后与已选上下文实参一同按签名顺序用于所选调用和它的前提。绑定方法沿用原接收者。 [重载定型](daily-elaboration.md#集合与接收者)

`withContext` 的普通值条目从左到右在块入口各求值一次。别名及上下文候选在后续条目和块体可见，属于同一个词法层。纯函数和逻辑定义使用已有的 `Let`。效果程序通过现有的顺序求值与续体，将实际回复绑定到块的词法作用域。接口值的字段可通过显式投影加入上下文。实例构造和目标类型尚未确定时的候选驱动推断见数学库路线。 [词法选择](../../src/frontend/src/main/kotlin/lymc/elab/ContextArguments.kt) · [数学库路线](../roadmap/v0.1.1/math-library.md)

独立检查器从发行清单中的源码一次构建构造性 Prelude。工具链先索引各包声明、公开重导出和文件作用域，再将已解析但尚未核验的声明推迟到其依赖就绪后检查。这个顺序允许 `lym.core` 的基础类型、`lym.math.nat` 的运算与 `lym.core` 的 `Size` 运算交错核验。`Nat` 和 `Int` 在各自的归纳族及构造器核验后登记紧凑字面量规则，重放沿用同一提交次序。所有文件通过后一次签发，包接口保留声明原来的名字、作用域和重导出目标。`--work` 用 `<prelude>` 标记这次模块构建或恢复。 [工具链设计](module-artifacts.md) · [作用域组装](../../src/toolchain/src/main/kotlin/lymc/toolchain/LogicModuleScope.kt)

工具链另外随附五个纯逻辑受信包，每个包独立签发。检查器从源码的显式导入解析实际所需的包，薄接口携带签发时记录的依赖身份和公理摘要。构造性 Prelude 独占原语登记资格，维护入口按它的发行清单报告证据。受信包的装入和传递公理通过普通 `check --json` 查看。 [受信包清单](../../src/toolchain/src/main/resources/META-INF/lym-opt-in-sources) · [随附的受信模块](../stdlib/logic-axioms.md)

固定宽度的 `Int32` 和 `Int64` 以源定义提供回绕运算及其定理。启用固定宽度原语还需核验参考定义和其传递依赖与原语要求一致。 [Int32 源码](../../prelude/lym/core/Int32.lymx) · [Int64 源码](../../prelude/lym/core/Int64.lymx) · [原语登记](../../src/kernel/src/main/kotlin/lymc/core/CoreScalarPrimitives.kt)

两个入口都使用 `<prelude>` 模块和同一套声明调度与恢复规则。工作区源码以绝对路径和内容摘要参与缓存键，所以同一工作区未变的源码可以恢复，源码变化会重新检查模块。即使内容相同，工作区与安装包内的源码也不会共用缓存记录。诊断和声明来源保留本次选用的源码路径。

跨包调度接通时，安装版从 50 份源码核验了 14 个包，首次检查发布一个 `<prelude>` 工件，独立新进程随即恢复该工件。移走提供方源码后，早期回归通过保留证明项的构建快照重放 `Computation` 的定理及 `Size` 比较的证明，公理摘要均为空。客户的普通函数也从同一快照编译为独立 JVM 应用，运行返回 9。随后纳入了原样的不可变数组、列表位置与相等性证明及 `LinkedCode`，仍通过同一模块入口签发。[当前源码清单](../../src/toolchain/src/main/resources/META-INF/lym-prelude-sources)

纳入数组下标相等定理后，安装版从工作区一次核验清单中的 140 份源码与 22 个包，用时 3.04 秒。第二个进程用 1.46 秒恢复同一个 `<prelude>`，源码重新定型与工件写入次数均为零。

工作区中[浮点分类](../../prelude/lym/core/Float64.lymx)的连续条件涉及很大的自然数。原来每进一个分支就把之前所有反射证明的条件与本次条件做定义相等比较，即使分支不使用这些证明，也可能耗尽 512 MiB 堆。现在[布尔分支](../../src/frontend/src/main/kotlin/lymc/elab/BooleanReflection.kt)先保留原作用域和分支等式，查询证据时再推导相应结论。同一分支复用推导结果。跨作用域保留和特化这些证据时，仍按[实际绑定位置](../../src/frontend/src/test/kotlin/lymc/elab/LogicProofScriptsTest.kt)替换或丢弃。工作区源码没有因此获得随附 Prelude 的原生算术绑定。

在 342 份源码的清单上，安装版以 512 MiB 堆和空用户目录运行 `prelude --source-root prelude --work --timings`，一次用时 6.14 秒，定型尝试 6,287 次，发布一次。第二个进程用时 2.17 秒，恢复同一模块，定型和发布均为零。两次的 30 个包、导出与公理报告相同。

### 会话内模块复用

轻量检查器和 JVM 编译器共用 `CompilationSession`。命令行每次启动一个会话，进程内调用方可以在同一会话反复调用 `check(files, roots)`，并从成功结果选择运行入口。结果的 `rebuiltModules` 记录重新定型并安装的模块，`reusedModules` 记录会话内复用的模块。 [会话入口](../../src/toolchain/src/main/kotlin/lymc/toolchain/CompilationSession.kt)

会话的调用方可用 `SourceModule(name, packages)` 配置多包库。检查或发布其中一个包时，同一模块内列出的其他源码包也必须齐备。`lymc` 的 `check`、`lookup`、`goal`、`publish` 和源码应用导出都接受 `--module NAME`，把位置参数列出的文件所属包编入同一模块。`--source-root` 可补齐这些包的其他文件，并发现所依赖的包。`goal` 的行列始终指向第一个位置参数指定的文件，其余文件用于确定模块成员包。省略 `--module` 时，`goal` 只接受一个文件，普通源码按包组织模块。公开接口按模块记录各包的签名、公开别名和具名调用所用的形参名，导入其中任一个包时共同安装接口。旧格式发行物须重新发布。 [多包归档测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/LogicLibraryTest.kt)

```sh
lymc publish --module metrics --source-root src --output metrics.lymlib src/metrics/api/Api.lymx src/metrics/store/Store.lymx
lymc --module metrics --source-root src --main metrics.api.main --jar metrics.jar src/metrics/api/Api.lymx src/metrics/store/Store.lymx
```

每次请求重新发现可达源码并读取内容。路径与源码摘要一致时复用语法树。模块的有序文件版本与本次解析得到的有序依赖发布均一致时，安装器确认依赖闭包身份并复用同一个 `CheckedModule`。会话只在整个请求成功后更换快照，移除本次已不可达的条目。失败或取消保留上次成功快照，关闭会话释放其保留项。`goal` 和 `reads` 在私有请求内重新采集诊断信息。[复用与失败回退测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/CompilationSessionTest.kt)

检查和发布共用同一个受检模块。源码与导入身份匹配时，`publish` 从该模块生成公开接口，`publish-jvm` 同时把选中的受检实现交给后端。两个入口都按本次发布检查外部依赖，并支持 `--cold` 从源码重新检查。JVM 构建成功后提交对应的公开接口。后端或接口写入失败时保留上次成功的会话快照。 [发布复用与回滚](../../src/toolchain/src/test/kotlin/lymc/toolchain/ThinLibraryInterfaceTest.kt)

`reads` 输出词法候选，并按源码声明列出内核在定型和安装期间实际读取的可跨文件展开的等式。同一条记录中的等式按首次读取的顺序排列。客户端通过重导出或依赖中的定义间接展开提供方等式时，记录使用实际声明身份。 [读取记录](../../src/toolchain/src/main/kotlin/lymc/toolchain/LogicObservations.kt) · [源码变更回归](../../src/toolchain/src/test/kotlin/lymc/cli/check/LogicCheckTest.kt)

### 跨进程模块恢复

发行构建从清单源码完整核验构造性 Prelude，检查声明位置及递归组，确认公理集合为空。工具链 JAR 保存包与文件作用域、重导出、计算规则、声明、程序和证明。作用域与普通库共用包编码器。随包发布物把各文件重复导入的名字写成同一张表中的索引，每个文件仍保留自己的可见范围。构建时共享重复的 Core 子项，保留绑定名和来源。

普通导入只接受定义检查器的 JAR 中的 Prelude 发布物。检查器核对有序源码和载荷的摘要、文件归属、声明位置、导出与计算规则。摘要用于检测内容不一致，发布来源由所选工具链确定。安装器核对定义和程序对应关系，对定理与契约使用和公开接口相同的内核签名规则。普通导入跳过源码解析和内部定理的证明核验。随包定理和纯程序后件的证明项单独编码，与声明一起受载荷摘要保护。普通导入跳过这段证明图的解码。独立复核按声明顺序读取每份证明，缺失或多余的证明都会导致拒绝。定义体和效果程序证据仍随声明解码。发布物损坏直接报错。开发环境缺少发布物时走源码或受检的本机工件。

`lym-maintenance prelude`、`replay` 和 `verify-proof` 需要本地证据，会检查随包证明。`export-proof` 只导出目标所在模块的证据，对已发布依赖沿用普通导入。核验请求不能沿用只导入签名的快照。工作区 Prelude 和显式 `--cold` 从源码引导。[发行引导](../../src/toolchain/src/main/kotlin/lymc/toolchain/BundledPreludeReplay.kt) · [安装验收](../../tools/check_installed_toolchain.py)

安装版在 `~/.cache/lym/modules` 保存本地重放工件，自动使用用户目录中的签发密钥进行完整性核验。整模块缓存键包含实际安装的有序 JAR 及其内容、JVM 版本、模块的有序源码路径和内容摘要，以及实际解析到的有序依赖身份。缓存不可用时从源码检查。Prelude 仍按整个模块失效。[增量设计](module-artifacts.md)

在同一会话或已启用持久缓存的安装版中，可以按单个声明复用。工具链先匹配声明源码、物理文件和该文件的词法设置，前置声明的插入只改变当前重放位置。每次重放都在本次的文件权限下进行，失败或取消保留上次成功快照。[声明组测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/ModuleReplayCacheTest.kt)

命中后使用当前源码确定模块导入和文件可见性，按已记录的提交次序重放 Core 声明、证明及 SIR。安装器重新核验文件作用域、证明和程序对应，签发新的 `CheckedModule`，省去重新定型和重新求证。整个源码请求成功后，逐个原子发布完整工件。认证、解码或安装失败的工件触发同一入口的源码检查。[恢复与拒绝测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/ModuleReplayCacheTest.kt)

修改显式 `#nothrow` 的不透明独立效果工作体时，安装版重新检查提供方。兼容恢复键比较工作体之外的有序源码、依赖身份、受检接口及公理依赖。带有额外异常载体、索引操作、回调正常退出约定、名义类型调用前提或虚派发访问前提的工作体采用完整源码身份。兼容恢复在本次提供方环境中重新核验客户证据，JVM 降级使用重新绑定的工作体。方程、契约、候选或信任变化参与失效判断，声明组按各自的读集复用。[恢复资格和重放](../../src/toolchain/src/main/kotlin/lymc/toolchain/ModuleChecker.kt) · [双模块复现](../../tests/fixtures/program-contracts/incremental-fields/README.md)

目标绑定完成后，提交守卫核对本次读取的源码内容、项目清单、包目录、请求取消状态及会话状态。有暂存缓存工件时，守卫在取得进程间发布锁后运行。过时请求返回重试诊断，过时或取消的请求丢弃暂存记录。成功的请求才更新会话快照，本地缓存工件逐个原子替换，写入失败会记录诊断。[会话提交](../../src/toolchain/src/main/kotlin/lymc/toolchain/CompilationSession.kt) · [缓存发布](../../src/toolchain/src/main/kotlin/lymc/toolchain/ModuleReplayCache.kt)

`publish-jvm` 先准备新 JAR，通过提交守卫后替换公开接口，再发布缓存工件。若守卫发现编辑或取消，CLI 清理本次新建的 JAR，上一份接口及其已发布 JAR 仍可使用。重试从本次源码和成功保存的缓存工件开始。[发行入口](../../src/toolchain/src/jvm/kotlin/lymc/cli/jvm/Main.kt) · [并发发布回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/ModuleReplayCacheTest.kt)

对直接词法查找的定理、逻辑值和类型别名，工具链核对有序词法候选、已读签名、透明方程与传递信任，再向当前安装器提交声明。对单独声明的普通效果函数，前端重新解析当前调用与契约，安装器在本次的 SIR 和工作体上核验保存的证据。此时可以同时看到 `elaborationAttempts` 和 `replayedProofGroups` 增加。成员和互递归组仍按整组检查；整模块命中时可免去上述定型。[声明读集](../../src/toolchain/src/main/kotlin/lymc/toolchain/ProofGroupReplay.kt) · [提供方变更回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/ModuleReplayCacheTest.kt)

效果函数的本机构建快照保存 `#nothrow`、`#reads/#modifies` 和 `#ensures` 的闭合证明项。恢复先核对同一受检工作体与 SIR，再从声明的契约和受检字段重建须核验的命题，由 kernel 检查保存的证明项。证明搜索只在源码安装时运行。缺少证明或换用另一条契约的证明会在快照安装时失败。 [效果证据安装](../../src/semantics/src/main/kotlin/lymc/installation/ModuleInstallation.kt) · [效果证据重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt)

`lymc check --work` 输出本次重新检查、会话内复用、跨进程恢复和写入工件的模块（`rebuilt`、`reused`、`restored`、`published`）。恢复被拒时，报告保留首条拒绝的分类和可用的具体原因，包括格式错误、声明位置不符或安装核验诊断。只改客户源码并保持文件大小和修改时间，新进程恢复 Prelude 与提供方，只为客户重新定型及发布工件。`buildPrelude` 的维护入口也能恢复完整的受检 Prelude 快照。 [检查结果接口](../../src/toolchain/src/main/kotlin/lymc/toolchain/CompilationSession.kt) · [恢复用例](../../src/toolchain/src/test/kotlin/lymc/toolchain/ModuleReplayCacheTest.kt)

每个模块的 `work` 行记录源码声明定型尝试数、已生成并核验的程序契约条件数及本地缓存发布次数。因依赖尚未就绪而延后的定型会计入尝试。效果函数分别计正常退出、组合读写权限和每条后件的条件，纯程序计已签发的后件。本机源码工件重放用保存的证明项重新核验命题，无需再次生成源码契约条件。导入多包归档时，计数按归档模块名报告。[计数与恢复测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/ModuleReplayCacheTest.kt)

多个分支汇合时，完成证明可以在实际返回值、后堆和必要的对象存活条件上独立证明一次公共后继。各分支仍须证明到达时满足这些前提；若后件依赖分支特有的堆事实，则保留精确路径。堆断言在其到达点核验，已成功的公共后继连同必要的断言证据进入私有重放工件。权限检查单独检查执行前缀的真实读写。[完成证明](../../src/semantics/src/main/kotlin/lymc/installation/EffectCompletionProof.kt) · [分支重放与拒绝例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectTerminationTest.kt)

汇合候选沿受检程序点的控制边查找。请求进入其实际回复的续体，分支进入受检分支体，处理器和清理只进入所属区域。可访问的独立工作体由各自的对应核验处理。[受检控制边](../../src/semantics/src/main/kotlin/lymc/installation/CheckedEffectPoints.kt)

带 `Nat` 度量的效果自调用沿普通调用流程确定实参及静态前提。对应核验用同一个受检参数包计算子调用度量，并与当前调用的入口度量核对下降证据。完成证明在实际调用到达的注册表内核对所选工作体，用实际入口堆的位置证据解释旧值，再以子调用的返回值、后件和后态进入公共续体。读写权限独立核验每个可达有限前缀，并在调用点检查子调用的读写范围分别包含于父调用的冻结范围。度量、快照和证明都在运行前擦除。[互递归的声明次序](../../src/semantics/src/main/kotlin/lymc/sir/EffectRecursionOrder.kt)决定每条边要证明严格下降还是不增加。对应核验从完整登记顺序重算关系。完成证明再用[两个通用引理](../../prelude/lym/math/nat/recursion/Phase.lymx)把实参上的证据提升到自然数阶段秩，并由 kernel 核验表示阶段的常数不等式。跨成员的冻结字段权限仍待接入。[完成归纳](../../prelude/lym/program/semantics/callable/LinkedWorkerCompletion.lymx) · [权限归纳](../../prelude/lym/program/semantics/callable/LinkedWorkerAccess.lymx) · [原地排序](../../examples/program-contracts/quicksort/sortengine/Sort.lym)

[末尾的构造器匹配](../../src/frontend/src/main/kotlin/lymc/elab/EffectProgramElaboration.kt)可以同时观察原始实参与返回依赖于它的值。消去动机先以当前构造器实例化返回类型，再引入原始实参与该构造器的等式。[对应核验](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt)从实际工作体重建这两部分。[条件证明](../../src/semantics/src/main/kotlin/lymc/installation/EffectConditionProof.kt)同时替换被选中的计算及结果类型，保留入口实参和关于它的证据。运行时只传递构造器数据字段。[验证记录](../roadmap/v0.1.1/acceptance.md#带度量分支的依赖返回)

### 独立发布与无源码导入

`lymc publish` 从具名模块的源码生成 `.lymlib` 公开接口并报告 SHA-256。接口包括公开声明的类型、契约、定理命题、选定的透明方程、公开重导出及依赖接口身份。签发定理的证明项、未选入发布物的内部工作体与 SIR 留在提供方构建环境。外部导入核对摘要和公开类型的良构性，按发布签名使用契约和定理。普通信任摘要保留显式公理和传递信任依赖，外部库按模块列出发布身份。`replay --dependencies` 只沿目标证明追踪尚缺证据的依赖。独立复核提供方定理时，向 `verify-proof` 提供匹配的证明附件。

```sh
lymc publish --output Demo.lymlib Same.lymx
lymc lookup demo.same --library Demo.lymlib "$digest"
lymc check --work --library Demo.lymlib "$digest" Client.lymx
```

上例的 `digest` 是 `sha256` 报告的完整文件摘要。客户端可以在自己的证明中引用发行的定理。本机增量工件独立保存构建所需的待重放材料，发行输入只接受公开接口格式。[导入与复用用例](../../src/toolchain/src/test/kotlin/lymc/toolchain/ThinLibraryInterfaceTest.kt)

[核心项编码](../../src/semantics/src/main/kotlin/lymc/artifact/CoreTermCodec.kt)先按对象身份检查输入节点与引用预算，再按构造子和有序子节点编号分别共享层级与项。`max`、`imax`、常量的层级实参次序、绑定名和源码位置均保留。外层[声明表](../../src/toolchain/src/main/kotlin/lymc/toolchain/ModuleReplayCodec.kt)按引用出现顺序写入根编号。首次定型、缓存恢复和读回后再次编码由此可以使用同一份字节表示。解码格式保持不变，换用新编码重新发布时须同步更新发生变化的摘要和配套附件。见[核心项编码回归](../../src/semantics/src/test/kotlin/lymc/artifact/CoreTermCodecTest.kt)和[按原发布摘要导出证明](../../src/toolchain/src/test/kotlin/lymc/toolchain/ModuleReplayCacheTest.kt)。

公开接口使用 `0x4C594D35`，本地快照沿用 `0x4C594D33`，内部重放负载使用版本 75。合并规则组、回调契约和对象观察的编码后，旧重放负载须从源码重建。公开接口中的访问路径现在区分字段本身和字段值指向的对象，逻辑属性也记录从字段选出的数组快照。旧版 `0x4C594D34` 缺少这些绑定信息。两个开发分支曾用相同的格式号 `0x4C594D30` 和 `0x4C594D32` 表示不同内容，涉及调用分组、归纳族消去权限、编译期策略实现及 JVM 名称。工具链拒绝旧接口。请从源码按依赖顺序重新检查和发布，更新客户固定的 SHA-256，并重新导出证明附件。配套的 JVM 归档用同一次 `publish-jvm` 的输出。 [普通函数身份迁移](module-artifacts.md#普通函数身份迁移) · [编码与格式检查](../../src/toolchain/src/main/kotlin/lymc/toolchain/LogicLibraryCodec.kt) · [旧格式拒绝用例](../../src/toolchain/src/test/kotlin/lymc/cli/check/LogicCheckTest.kt)

`publish` 和 `publish-jvm` 都用 `publication` 标识本次逻辑发布。摘要覆盖整个库的公开接口、引导依赖、外部逻辑发布身份及编译期策略实现。公开证明依赖具体计算入口时，接口还固定[该入口的实现摘要](declaration-evidence.md#工作体与公开证明附件)。仅通过公开契约使用的不透明实现仍可在接口和 ABI 相同的条件下替换。普通 `publish` 输出的文件正是这份内容，所以 `publication` 与 `sha256` 相等。`publish-jvm` 在上述逻辑内容之后按需追加所选模块的 JVM 名称表。名称表只参与完整文件的摘要。该命令用 `interface-sha256` 固定接口文件，用 `sha256` 固定 JAR。JVM 链接按每个导入模块的接口身份及实际 ABI 核对入口。独立复核所用的 [证明附件](../../tools/README.md#独立复核普通定理) 绑定原逻辑发布身份，移除策略实现后另行核对附件摘要。

普通证明附件格式为 `0x4C595003`。每项含本步之前要检查的私有归纳声明组，以及一条定理证明或私有计算定义。归纳组按原顺序携带各族及构造器的类型、层级、参数个数和记录字段名。接收方重新生成消去器和投影。旧版附件需重新导出并更新附件摘要，重新签发的附件必须与当前逻辑发布身份匹配。私有定义体由附件摘要固定，核验器按普通声明规则检查它们，不能借此改变公开逻辑接口。见[私有计算定义](../roadmap/v0.1.1/proof-audit.md#私有计算定义)。

发布模块时，已独立发行的依赖以所导入的包和逻辑发布摘要记录。签发公开接口时，引导依赖和各模块导入包按包名排序，`lym.core` 优先。同一依赖在私有实现中首次出现的位置不影响摘要。依赖集合、外部发布身份和公开契约仍参与摘要。本地构建快照保留原检查顺序，读取已有工件时仍核对原始字节。同次构建的源码模块继续进入本次发行物。客户逐一选择所需的外部接口，缺少依赖或选中同名异版接口时在安装前给出诊断。

薄接口保存本模块导入的公开包。为恢复原始声明而加载的重导出提供方仍保留原声明身份。公开签名、契约与方程的直接外部引用依这些包的公开导出核验。Kernel 保留完整的依赖环境，可展开已授权方程所需的隐藏支持，并传递公理摘要。公理摘要不会赋予客户对隐藏名字的源码访问权。[跨包导入与信任回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/ThinLibraryInterfaceTest.kt)

公开的顶层 `@decisionFor` 声明在薄接口扩展第 4 版中记录判定函数与命题的声明身份。安装器从受检函数签名重新计算参数位置，再按定义包和公开重导出核验登记权限。客户只导入命题或授权的直接名义类型时也能使用判定。登记变更参与接口摘要和缓存失效。旧接口没有该节时不会从函数返回类型猜测默认判定，提供方重新发布后才会带上登记。[判定、换库和独立复核回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/PublishedDecisionTest.kt)

发布物可附带分开编码的编译期策略实现。每个需要私有实现的公开策略保留其受检 Core 闭包。安装器先装入普通逻辑接口，再在独立作用域内检查实现及与原签名的一致性。签发摘要及依赖失效身份包含编译期策略实现，调用时按已安装的声明及依赖身份打开受预算限制的求值作用域。证书生成后按普通逻辑接口核验和重放。 [发布策略测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/SourceTacticTest.kt)

安装时区分策略在项、证据和消去信息中引用的声明，以及解释字面量所需的底层布局。前者要通过可见性检查，两者在重新使用时都须匹配原声明的身份。例如，报告失败的字符串可以依赖字符编码用到的受检布局。若同一个实现还在任一子项中显式调用私有构造器，仍须拒绝。[布局依赖回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/TacticLayoutDependencyTest.kt)

## 构建与信任边界

| 所有者 | 职责 |
|---|---|
| kernel | 拥有核心项与层级，按 LCC 规则检查声明、转换、严格正性和消去，保存定理检查所用的透明性作用域。 |
| frontend | 管理解析、导入绑定和定型。将逻辑声明与程序翻译为候选，按已接入的证明动作构造普通核心项。 |
| semantics | 拥有 SIR，独占 `CheckedModule` 签发。检查文件获准引用的符号、公开签名、显式公理和证明项。逐声明信任查询遍历实际类型、定义体和证明依赖。 |
| toolchain | 从源码根装入导入闭包，组织声明调度与工件恢复，输出只读视图。CLI 映射命令与结果。 |

引导用到的 Eq、Nat、Size、Bool、Unit、True、False、Option、Sigma、Subtype 来自仓库的 Prelude 源码。发行资源和读取次序由同一份模块清单指定。`Size` 的定义和依赖自然数算术的运算均在本次模块内核验。构造器、消去器和 kernel 记录投影由 kernel 核验生成。等式、自反性证明、布尔字面量和 `unit` 引用已经检查的引导声明。自然数字面量使用 kernel 对受检 Nat 归纳组核准的紧凑表示。其余跨包引用受当前文件的导入约束。根工程迁移期复用同一份基础字节码，旧源码检查器、执行器和 Kotlin 编译器的调用方由后续迁移阶段逐项接管。[资源清单](../../src/toolchain/src/main/resources/META-INF/lym-prelude-sources) · [Size 声明](../../prelude/lym/core/Size.lymx) · [Size 运算](../../prelude/lym/core/SizeOperations.lymx)

迁移期的新旧检查器共用核心默认名称表。新检查器从本次受检的 `lym.core` 导出中选择表内名称，显式导入和局部声明按原有优先级解析。构造表达式中的 `Nat.Zero` 可从该表解析，短名 `Zero` 由显式导入引入。模式中的短构造器名可由已知的归纳族解析。[默认名称](../../src/frontend/src/main/kotlin/lymc/frontend/CoreScope.kt) · [导入规则](../language-reference/04-source-files-packages.md)

每个模块的检查使用私有事务。文件可跨包交错提交声明，每次仅恢复本文件有权展开的定义。符号和证书在整个模块通过时一次公开。归纳组在生成构造器后、安装消去器前可取消。失败或取消保留原先公开的模块，可重新检查。同一模块的并发更新和已被替换的依赖快照在发布前再次核对。[安装器与事务](../../src/semantics/src/main/kotlin/lymc/installation/ModuleInstallation.kt)

构造器定型可在私有查询中使用尚未安装的归纳族签名，因此后续字段和结果索引可以在包含递归字段的上下文中求解。安装器仍提交完整的归纳组，由 kernel 核验构造器、严格正性与消去器。逻辑 `when` 可对单个归纳族使用显式返回族，也可从预期类型抽象独立的局部索引。分支按受检消去器实例化返回族，结构递归在实际较小字段的索引下检查其余实参。[只读类型查询](../../src/kernel/src/main/kotlin/lymc/core/CoreTypeQueries.kt) · [带索引的匹配用例](../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt)

## 阶段 2 的纯函数检查

`check` 接收普通全函数及可选的 `#ensures` 后件。SIR 记录调用的声明身份、泛型实参和有序的源码实参。安装器独立核对实际返回值与调用绑定。声明后件时，SIR 保存相应命题，安装器确认随附证书的 `result` 绑定到实际函数应用，再由 kernel 检查证明。证明随声明事务发布，可用 `replay` 按函数名重放。[可运行示例](../../examples/README.md)

普通全函数的带索引匹配、lambda 和函数值应用均进入 SIR。匹配保留实际被匹配值、索引、返回族以及各构造器的分支绑定。SIR 的递归调用记录较小字段及本次调用的其余实参，并保留其声明顺序。对应检查器对照受检消去器核对归纳假设的绑定及其应用。同类型字段或归纳假设换位时，核心项即使仍可通过类型检查，也无法取得对应回执。[程序对应测试](../../src/semantics/src/test/kotlin/lymc/installation/ProgramInstallationTest.kt)

安装版检查并重放了普通泛型恒等函数，公理列表为空。将返回值声明为另一个同类型形参的错误后件，kernel 在对应 `#ensures` 处拒绝证书。安装测试分别核对了同类型 Core 主体替换和证书调用实参换序，两者各自可通过核心检查，但无法取得程序对应。基础、语法、kernel、安装与 CLI 的定向结果合计 145 项通过，其中语法与 kernel 沿用阶段 1 复验结果。

无源码归档测试分别发布并重放 `identity(7)` 和 `identity(8)` 的同签名包装，两份归档各自通过后件核验。将返回 8 的 Core 定义与证书一起换入返回 7 的归档，并保留原 SIR 与后件，安装器在核对调用实参的自然数字面量时拒绝发布。 [归档核验用例](../../src/toolchain/src/test/kotlin/lymc/toolchain/LogicLibraryTest.kt)

已发布的纯函数按实际提供的封闭层级和泛型实参取得受检特化。参考执行和擦除共用这份特化。宿主提供的逻辑实参按公开签名和实际索引核验，再沿受检构造器签名检查数据字段。参考归约、结果认证和运行布局检查读取同一次发布的受检实现。实现中的类型计算可参与布局选择，客户的逻辑转换继续使用公开方程。单次结果证书绑定这次入口应用、实际结果及其实现。[参考认证用例](../../src/reference/src/test/kotlin/lymc/reference/PureReferenceTest.kt) · [公开透明性](../language-reference/04-source-files-packages.md#43-可见性)

擦除生成包含入口和所需被调函数的 MIR。受检逻辑签名中类型为命题的形参及对应实参在运行调用中擦除，剩余实参沿用源顺序。参考调用保留并检查实际证据，结果等式绑定到带证据的完整调用。独立核验器核对签名、参数映射、字面量、构造器及本次调用对应的特化。即使物理签名相同，合并两个不同特化或调换同类型调用实参也无法取得擦除回执。[参考执行用例](../../src/reference/src/test/kotlin/lymc/reference/PureReferenceTest.kt) · [MIR 擦除核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedMir.kt)

带全称后件的同一个普通泛型恒等函数，分别由包装入口传入自然数 7 和布尔值 `false`。两个参考结果证书各自绑定本次入口和实际结果，公理摘要均为空。JVM 后端为入口和可达的内部特化生成静态方法，独立核对布局、物理签名、直接调用和操作数。两个导出的 JAR 分别返回 `BigInteger` 的 7 和 JVM `boolean` 的 `false`，内部特化只接收一个对应的运行值。 [参考测试](../../src/reference/src/test/kotlin/lymc/reference/PureReferenceTest.kt) · [JVM 后端测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmReturnIntegrationTest.kt)

### 布尔条件与局部证明

具有预期结果类型的布尔 `if` 复用受检消去器与 SIR 匹配。分支依靠本次条件值与构造器之间的等式获得局部证据。选择结果传入基于实际条件的自反证据，运行时擦除证明实参，只求值一次条件并执行选中的分支。前端仍逐一检查两个分支，嵌套匹配按细化后的绑定转交局部证据。[条件定型](../../src/frontend/src/main/kotlin/lymc/elab/LogicElimination.kt)

`check` 在当前块内检查显式证明，或尝试已有局部证据和等式自反性。`@assumption` 读取当前可见的局部证据。成功的检查形成 Core 局部绑定与 SIR 证明操作数。安装版分别核验了两个分支的证明，JVM 导出入口用两个布尔输入取得对应结果。无预期类型时的分支类型推断及提前返回的路径合流仍待接入。[局部检查](../../src/frontend/src/main/kotlin/lymc/elab/LogicTerms.kt) · [条件的正反例](../../src/toolchain/src/test/kotlin/lymc/cli/check/LogicCheckTest.kt)

### 静态调用前提

纯函数的 `#requires` 按声明顺序成为受检签名尾部的证明形参。调用端先用本次实参实例化首条前提，后续前提还可引用本次调用已经取得的证据。可用 `using` 显式提供证明，也可使用当前作用域的证据或经 kernel 核验的自反性。程序调用、证明中的调用和结构递归均使用本次调用的前提。安装器核对签名及调用中的证明位置，运行时擦除对应实参。[前端定型](../../src/frontend/src/main/kotlin/lymc/elab/PureProgramElaboration.kt) · [调用与对应检查](../../src/semantics/src/main/kotlin/lymc/installation/ProgramCorrespondence.kt)

这条路径支持 `.lym` 显式声明的 `#requires static`，也支持 `.lymx` 中调用者必须静态建立的普通 `#requires`。在允许异常的 `.lym` 程序中，普通 `#requires` 缺少静态证据时，按声明顺序运行已绑定的判定，失败就构造异常。[语言规则](../language-reference/10-contracts.md#101-requires)

调用全函数时，静态证明可直接实例化已签发的值证书。经过运行判定时，在最后一个成功分支内把正常结果和证据一同装入 `Subtype`。对于 `p : P`、`q : Q(p)` 和后件 `R(p, q, result)`，携带的是 `P`、`(p : P) → Q(p)` 和 `(p : P, q : Q(p)) → R(p, q, result)` 的合取。证明无关性允许在相同命题的不同证据下使用原证明。独立条件省略不需要的量词。正常返回后按顺序实例化各项，`gives` 只能命名最后的值后件。异常边无此证据，擦除后只传递结果。 [返回证据](../../src/frontend/src/main/kotlin/lymc/elab/GuardedCallFacts.kt) · [作用域与依赖前提](../../src/toolchain/src/test/kotlin/lymc/toolchain/CallEvidenceTest.kt) · [两次判定与独立 JVM 客户](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmCallEvidenceTest.kt)

普通效果函数也可声明依赖入口实参的 `#requires static`。源码调用复用前提证据的查找和 `using`，登记调用携带依次检查的实参和证明。工件重放核对工作体中的前提类型、数据实参和实际注册目标。参考入口接收数据实参及其证明，目标降低擦除内部调用的证明槽。直接导出受静态前提约束的裸执行入口须先经提供证明的 Lym 调用。 [源码与归档用例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallReplayTest.kt)

原样的自然数除余实现与余数上界证明已列入引导资源。安装版重放了通过 `natDivRemValues` 检查 8 除以 3 余 2 的客户端定理，以及调用 `natRemainderBounded` 的符号上界定理。两个重放的公理列表均为空。生成证明中用到的归纳消去器必须随可见归纳族公开，内部消去器仍受声明可见性约束。[自然数除余](../../prelude/lym/math/nat/divrem/Basic.lymx) · [余数上界](../../prelude/lym/math/nat/divrem/Bounds.lymx)

### 编译期函数的调用前提

`ghost fun` 的 `#requires` 共用前提定型和调用证据核对，所有前提均按静态规则建立。受检逻辑定义发布形参次序、前提名称和调用阶段，导入或重导出按原声明身份读取。安装器检查前提对应的 Core 形参确为命题。普通函数可在契约、依赖类型和 `using` 证据中调用 `ghost fun`，在运行值位置调用会报告阶段错误。带前提的函数值及部分应用仍待接入。[受检调用签名](../../src/semantics/src/main/kotlin/lymc/signature/CallableSignature.kt) · [语言规则](../language-reference/18-erasure-semantics.md#ghost-fun)

既有 `GhostFunctionTest` 的源码在 `.lymx` 模式下通过检查，重放 `checkedRank` 的公理列表为空。其中普通入口以 `rankType()` 为返回类型，并在编译期调用 `ghost fun` 为 `keep` 传证。新链对该入口取得无公理依赖的单次参考证书，独立 JVM 产物也返回 1。

### 引用与函数句柄

显式 universe 实参和尖括号内的实参在同一次应用中定型。引导资源包含原样的 `List`、`Ref`、`Fn` 及句柄的 universe 扩张函数。安装版分别重放了 `referenceFor` 和 `callbackFor` 保持原身份的客户端定理，两次的公理列表均为空。[引用与函数句柄](../../prelude/lym/program/identity/Handles.lymx) · [应用定型测试](../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt)

普通纯函数体可以向唯一可见的全函数按位置提供实参前缀。编译器由前缀和预期的剩余函数类型推断泛型，使用已有闭包应用保存按源码顺序求值的实参，调用该闭包时再补齐其余参数。含 `context`、`ghost` 形参或前提的声明沿用完整调用的规则。 [函数值定型](../../src/frontend/src/main/kotlin/lymc/elab/LogicTerms.kt) · [JVM 回归](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt)

Prelude 的 `FreshSwap` 使用同一条部分应用路径，将指定的两个新名字交给交换函数，保留其余参数供回调调用。随附的 `FreshObservation` 给出已捕获地址保持不变所需的界限证明。`swapFreshMoves` 和 `freshObservationFromRenamings` 随两份源码一同核验。 [新地址交换](../../prelude/lym/program/semantics/callable/FreshSwap.lymx) · [新地址观察](../../prelude/lym/program/semantics/callable/FreshObservation.lymx)

随附 Prelude 原样核验 `ExitPrefixFrame` 和 `FreshFieldFrame`。前者在实际出口及后态接续调用栈。后者用入口堆的下一个引用标识新对象，在对象出现后约束指定投影的值，并凭实际正常出口建立完成证据。纯续体映射返回值时，可以保留同一地址和字段观察。 [出口前缀](../../prelude/lym/program/semantics/ExitPrefixFrame.lymx) · [新对象字段保持](../../prelude/lym/program/semantics/FreshFieldFrame.lymx)

原样 `Computation.lymx` 和它经 `String`、`Char`、`UInt16` 引用的依赖已纳入 Prelude 模块。客户端可导入原声明并重放以 `Computation` 为参数的定理，公理摘要为空。为检查原始依赖，顶层值已可在逻辑位置使用，嵌套构造器的不相等由 kernel 核验，结构递归可以显式传入与当前实例定义等价的类型实参。[计算语法](../../prelude/lym/program/computation/Computation.lymx) · [跨包构建用例](../../src/toolchain/src/test/kotlin/lymc/toolchain/CompilationSessionTest.kt) · [程序契约示例](../../examples/program-contracts/README.md#异常事务泛型容器与环形链表)

`LinkedCode`、`Registry` 和 `RegistrationBatch` 已按原样纳入发行资源。类型位置把相邻的层级、类型实参和值实参交给同一次调用定型，因此可由 `linkedSpec<S,E,K>(image)` 的实际 `image` 确定宇宙层级。`Registry` 的局部数据绑定在依赖类型中可化简到实际初始化项，运行仍只读取已求值的词法槽位。分组调用保留先执行当前调用、再传入后续实参的次序。已检查定理的应用若仍得到证明类型，后续实参在证明阶段继续检查。原函数的权限、运行轨迹和异常后堆仍待接通。[代码与工作体绑定](../../prelude/lym/program/computation/LinkedCode.lymx) · [登记表](../../prelude/lym/program/semantics/Registry.lymx#L76) · [计算共享](checked-source-sharing.md)

Prelude 的同一模块已核验原样 `Program.lymx` 和 `SmallStep.lymx`，公开 `Runs`、`Step` 和 `Prefix`。`Runs.handleFailed` 要求处理器取得原异常和受保护计算失败后的堆，`Step.catchError` 在同一个状态中进入处理器。为核对这些定义的源码依赖，函数的尾位置可以进入 `when`、`if` 的分支，普通二元组解构保留一次初始化和两个按位置核对的投影。`ObjectFieldRegistry` 显式导入分支类型所需的 `Not`。实际堆解释、运行认证和源码权限核验仍在推进。[完成关系](../../prelude/lym/program/semantics/Program.lymx#L64) · [单步关系](../../prelude/lym/program/semantics/SmallStep.lymx#L33) · [对象路径](../../prelude/lym/program/heap/ObjectAccess.lymx#L57) · [一次求值的二元组](../../prelude/lym/program/heap/StoreReferences.lymx#L91)

安装版重放了使用失败后态的处理器定理，公理摘要为空。将处理器前提中的失败后态换成入口状态后，同一个规则在证据实参处拒绝。对象分配、句柄世界与异常载荷的受检定义以及代码表扩张已纳入发行。原样登记表增长证明通过后，可以从一条真实的 `Runs` 或 `Prefix` 证据推得登记表增长。[错误旧态反例](../../tests/fixtures/program-contracts/rejected/rolledback/RolledBackHandler.lymx) · [对象计算](../../prelude/lym/program/heap/ObjectComputation.lymx) · [登记表增长](../../prelude/lym/program/semantics/RegistryGrowth.lymx)

同一模块装入 `HeapStep`、`heapMachine` 以及带登记表的入口语义 `EntryRuns`。一次直接以 `Computation` 描述的程序在空堆分配初值 9，写入 37，抛出异常后由处理器读回 37。手工构造的 `Runs` 证明使用实际堆规则，经构建快照重放通过，公理摘要为空。把其中的读证据换成对应写前堆的证据后，内核在该 `HeapStep` 实参处拒绝。[实际堆规则](../../prelude/lym/program/semantics/Heap.lymx#L93) · [入口执行关系](../../prelude/lym/program/semantics/EntryExecution.lymx)

受检规则还能从名义分配确定字段所属的实际对象，并为同一个堆请求核对唯一的回复与后态。客户端定向重放了同一个对象与字段的证据，调换对象、字段键或实际请求均在证据类型处拒绝。[名义字段证据](../../prelude/lym/program/semantics/NominalHeapViews.lymx) · [堆步骤唯一性](../../prelude/lym/program/semantics/HeapDeterminism.lymx)

`ExecutionPrefixes`、`PrefixCompletion`、`RequestFrames` 和 `ProjectionFrames` 已随 Prelude 核验。`ExecutionPrefixes` 从 `Runs` 构造实际续体栈上的前缀，`PrefixCompletion` 从同一机器上的完成前缀得到 `Runs`，`RequestFrames` 将按请求给出的保持条件传递到前缀。`ProjectionFrames` 给出投影写后读和不相交投影的保持条件。构造 `readUpdatedPart` 的重写证据时，前端定位待改写的调用，保留其余公开引用，再由内核验证替换。[前缀完成](../../prelude/lym/program/semantics/PrefixCompletion.lymx) · [请求保持](../../prelude/lym/program/semantics/RequestFrames.lymx#L59) · [投影保持](../../prelude/lym/program/semantics/ProjectionFrames.lymx#L45)

同一次构建还核验了 `EntryPrefix`、`NativeFieldLayouts` 和 `NominalFieldReadBack`。固定索引的依赖消去以同一构造子细化索引和被匹配值。布局证明在递归分支显式量化所需的存储位置与归纳假设，公开定理保持原命题。`EntryEvery` 使用定义在小步可达关系旁的 `AtEveryPrefix`。[入口前缀](../../prelude/lym/program/semantics/EntryPrefix.lymx) · [名义布局证明](../../prelude/lym/program/semantics/NativeFieldLayouts.lymx) · [名义字段读回](../../prelude/lym/program/semantics/NominalFieldReadBack.lymx)

发行清单已包含入口访问和出口证明所用的通用进展、确定性、续体和调用者证明。`EntrySafety` 核对每个可达前缀的进展及允许条件。`EntryAccess` 将观察到的访问和退出绑定到对应的入口，`FiniteHeapExits` 从实际执行推导正常或异常后件。独立重放时，把处理器用到的堆换成写入前的堆会在执行见证处被拒绝。普通源码的自动契约生成仍待接入这些定理。[入口安全](../../prelude/lym/program/semantics/EntrySafety.lymx) · [观察与访问](../../prelude/lym/program/semantics/EntryAccess.lymx) · [有限堆退出](../../prelude/lym/program/semantics/FiniteHeapExits.lymx)

`WorkerHeapPost` 的组合定理已随 Prelude 核验。请求定理把实际回复与后堆交给续体。处理器定理把同一次保护体执行的异常及后堆交给处理器。编译器可以在工作体的失败出口后件中要求 `False` 来核验无逸出异常，正常出口仍使用实际返回值与后堆。[工作体出口组合](../../prelude/lym/program/semantics/WorkerHeapPost.lymx) · [执行见证的消去](../../prelude/lym/program/semantics/RunObservations.lymx)

`workerRequestReplyExit` 将依赖实际请求回复的后堆事实传给续体。`entryWorkerAtExit` 在入口的初态堆上使用前提，并对同一次 `EntryRuns` 应用工作体的出口证明。这样可以表达处理器读回的返回值与出口堆中字段的关系。[请求与续体的出口](../../prelude/lym/program/semantics/WorkerHeapPost.lymx) · [带前提的入口出口](../../prelude/lym/program/semantics/EntryExitLaw.lymx)

`checkedWorkerNormalExits` 将结构条件提升为对同一受检工作体的证明。它量化实际 `Runs` 见证并排除失败出口，因此允许已捕获的内部异常。当前结构条件要求覆盖每个原生请求回复以及每个可能进入处理器的异常。未处于保护体内的调用另需实际已登记工作体的出口证明。[工作体正常出口](../../prelude/lym/program/semantics/NormalExits.lymx)

`checkedWorkerDataAccess` 将工作体的结构权限条件提升为对任一实际前缀的证明。字段请求在等待回复的游标处就须满足冻结的读写范围，因此后续恢复原值无法使越权请求通过检查。结构条件覆盖保护体及其处理器。名义字段布局与数据权限复用同一前缀定理。[请求权限与保持](../../prelude/lym/program/semantics/RequestFrames.lymx) · [名义字段布局](../../prelude/lym/program/semantics/NativeFieldLayouts.lymx)

`observeInvocation` 从同一次调用的 `Runs` 取出句柄在调用时登记表中的有效性见证，以及 `resolveBody` 选中工作体的运行证据。`selectedInvocationNormal` 通过选中工作体的等式复用正常出口证明，保留原实参及前后状态。[调用见证](../../prelude/lym/program/semantics/RunObservations.lymx) · [登记表扩张下的工作体选择](../../prelude/lym/program/semantics/RegisteredExecution.lymx)

`CheckedModule` 可打开返回 `Computation` 的受检入口。`ComputationReference` 沿该定义的绑定、返回、抛出和处理器推进。从受检 `Heap` 开始时，分配、引用读写和名义字段读写的回复及后堆都取自实际的 `HeapStep` 见证。名义读写从当前堆取得接收对象的实际分配描述符，按字段所有者和字段名选择唯一成员，再核对字段类型。执行器把写后的堆交给原异常的处理器。普通源码效果函数使用同一份计算语义。[受检堆转移](../../src/semantics/src/main/kotlin/lymc/installation/CheckedHeap.kt) · [计算参考执行](../../src/reference/src/main/kotlin/lymc/reference/ComputationReference.kt)

为单次执行提供受检 `Machine` 时，参考执行器从实际请求、回复、调用和续体转移组装 `Step`。`ComputationReference.prefix()` 核验当前有限前缀，也可传入步数查询已走过的任一截点。内核在原安装环境中核对入口、机器、起止游标和堆。`advance(maxSteps)` 仍按 Core 构造步暂停，一次退出可经过多个小步。只有抵达空栈出口时，才从同一前缀经 `prefixCompletion` 核验 `Runs` 或 `EntryRuns`。定向测试核对了抛出和进入处理器时的实际异常对象与写后堆。错误字段请求和超出已观察步数的查询被拒绝，最近一次受检状态保持不变。 [有限前缀与整次执行证据](../../src/semantics/src/main/kotlin/lymc/installation/ComputationExecution.kt) · [源码异常前缀](../../src/reference/src/test/kotlin/lymc/reference/EffectProgramReferenceTest.kt) · [堆请求前缀](../../src/reference/src/test/kotlin/lymc/reference/HeapReferenceTest.kt)

`Computation.invoke` 从本次调用堆读取机器的登记表，验证原句柄的位置和依赖签名，再通过 `resolveBody` 进入含实际捕获量的已登记工作体。核验 `Runs.invoke` 时，工作体证据与同一个句柄、实参和调用前堆对应。同签名的两个登记行可保留不同捕获量，未登记的句柄及不相符的签名在进入工作体前拒绝。[登记表与工作体](../../prelude/lym/program/semantics/Registry.lymx) · [参考调用测试](../../src/reference/src/test/kotlin/lymc/reference/InvocationReferenceTest.kt)

将上述名义字段计算保存为构建快照，移走提供方源码后，新进程从客户模块恢复依赖并执行两条路径，核验的 `Runs` 证据同时包含登记调用、实际字段请求和对应的处理器分支，公理摘要为空。本次验证使用直接编写的 `Computation` 和显式机器。[调用证据构造](../../src/semantics/src/main/kotlin/lymc/installation/ComputationExecution.kt)

`CheckedModule.linkedComputationOf` 接收已安装的 `LinkedComputation` 和依赖于其代码表的初始 `EntryState`。工具链从该入口取得 `entryMachine`，按初态登记表的大小展开 `entryProgram`。参考执行用 `LiveStep.create` 在该表登记实际捕获量，把签发的依赖类型句柄交给原续体，并用 `LiveStep.heap` 保留堆操作前后的同一登记表。返回或抛出后核验的是该入口的 `EntryRuns`。定向用例从含一条旧记录的初态签发新句柄，进入实际选定的工作体，把捕获量 37 写入堆。处理器收到原异常，从写入后的 `EntryState` 读回 37。遗漏代码槽、错误捕获类型及裸堆初态均被拒绝。[链接机器与原子规则](../../src/semantics/src/main/kotlin/lymc/installation/ComputationMachine.kt) · [入口认证回归](../../src/reference/src/test/kotlin/lymc/reference/LinkedComputationReferenceTest.kt)

省略初态时使用 Prelude 的 `emptyEntryState`。单个和整批闭包登记分别重用受检的 `entryCreateStep` 和 `entryInstallGroup`。整批登记先核对每个槽与实际捕获类型，再一步提交新登记表；任何槽核对失败时保留原状态。反序登记两项同签名的工作体仍沿各自的实际捕获量调用。[入口登记规则](../../prelude/lym/program/semantics/EntryCreation.lymx) · [批量登记回归](../../src/reference/src/test/kotlin/lymc/reference/LinkedComputationReferenceTest.kt)

对已安装的普通字段程序，`CheckedCompilation.effectRun` 通过原声明准备参考入口，重导出也沿用同一工作体。当前分配和字段读写片段用 `Unit` 与 `Nothing` 实例化工作体的系统和错误类型，从空代码表和 `emptyEntryState` 开始执行。验证用例从客户包选择重导出的 `.lym` 函数，运行两次分配、一次字段写入和一次读取，取得绑定提供方工作体的 `EntryRuns`。移走提供方源码后，回归用例从构建快照恢复同一入口并认证这次执行，返回 37，公理摘要为空。[源码入口回归](../../src/reference/src/test/kotlin/lymc/reference/EffectProgramReferenceTest.kt)

### 显式消去器与等式引导

显式调用从 kernel 已安装的消去器签名确定实参类型和层级。SIR 在同一个调用中记录返回族、分支、索引、主体和继续传给结果的实参。类型及返回类型的函数作为类型操作数，安装器根据实际 Core 类型核实其阶段，并逐项核对调用实参。交换同类型数据实参或把实际数据标成类型操作数，均无法取得程序对应回执。显式消去器的 JVM 降低仍待接入，申请导出时由运行准入检查报告。[前端定型](../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt) · [安装测试](../../src/semantics/src/test/kotlin/lymc/installation/ProgramInstallationTest.kt)

原样的 `EqualityElimination.lymx` 已列入引导资源，`eqElim` 对包外仍是内部声明。对 `2^260` 取后继，显式 `Eq.rec` 与调用原始 `eqElim` 的包装分别通过参考认证，包装后件也可重放，公理摘要为空。返回命题的普通全函数可用现有证明端口检查 `by proof` 工作体。[等式消去](../../prelude/lym/core/EqualityElimination.lymx)

### 等式目标重写

现有脚本的 `@rewrite` 和 `@rewriteBack` 接受具体 Eq、Iff 证据或具有相应结论的规则。规则实例化保留声明写出的匹配位置，并可尝试透明归约后的目标与规则。参数推断复用普通调用的约束收集。实例使用当前作用域，未确定的实参或前提须显式给出。 [规则实例化](../../src/frontend/src/main/kotlin/lymc/elab/proof/RuleRewrite.kt)

改写分支目标时，前端先将全部索引和主体同时代入返回族，消去未使用的依赖绑定。这样可以在透明函数算出结果之前匹配分支中的原调用。[三索引历史](../roadmap/v0.1.1/acceptance.md#三个相依索引上的递归)同时核对命名规则的实参推断和显式给出的证据。若目标出现隐藏在多层透明包装下，前端沿调用头展开并保留无关实参的原项；保留进一步展开的结果前核对新引入的引用。内核仍独立核验得到的等式传输项，安装器检查其引用的可见性。 [等式改写](../../src/frontend/src/main/kotlin/lymc/elab/proof/EqualityRewrite.kt) · [定向核验](../../src/frontend/src/test/kotlin/lymc/elab/proof/EqualityRewriteTest.kt)

等式重写用 `Eq.rec` 构造从新目标回到原目标的证明函数。`import lym.logic.*` 提供构造 Iff 重写证书所需的已核验逻辑函数。证书按 `And`、`Or`、蕴含和量词的结构组合双向蕴含。替换真正依赖的定义域或任意谓词的 `Prop` 实参需要等式。`@simp()` 可关闭两端定义相等的 Eq 或 Iff。显式后件的 `result` 指向本次返回的受检工作体，完整证书由安装器提交给 kernel。 [等式重写](../../src/frontend/src/main/kotlin/lymc/elab/proof/EqualityRewrite.kt) · [逻辑重写](../../src/frontend/src/main/kotlin/lymc/elab/proof/LogicalRewrite.kt) · [构造性映射](../../prelude/lym/logic/CheckedRewrite.lymx)

`@simpOnly` 按列出的具名规则和局部证据循环简化，每一步都针对更新后的目标重新匹配，并将每一步的证明合成完整证书。规则无匹配时继续，未解前提、目标循环和超出 128 步会指出当前规则。原样 `Conjunction.lymx` 由同一 Prelude 模块检查，发布 `Iff.and` 等定理。 [简化实现](../../src/frontend/src/main/kotlin/lymc/elab/proof/RuleSimplification.kt) · [合取定理](../../prelude/lym/logic/Conjunction.lymx)

原样的 `OperationLaws.lymx` 已列入引导资源，其中的定理连续执行反向和正向重写。安装版重放通过并报告空公理列表。前端单测覆盖量词下的局部引用、归约后出现的多个匹配位置，以及抽象会使依赖见证类型失配时的拒绝。[运算律](../../prelude/lym/logic/OperationLaws.lymx)

原样的自然数基础算术已列入引导资源。安装版重放了引用 `plusComm` 和 `timesAssoc` 的客户端定理，公理列表均为空。[自然数算术](../../prelude/lym/math/nat/Arithmetic.lymx)

迁移期的旧检查器仍用受检的 `eqElim` 定义生成重写证书。旧基础库构建将该定义列入证明依赖。用等式核心源码定向检查时，`EqualityElimination.lymx` 在原样的 `EqTools.lymx` 之前通过检查。

### 分支中的依赖局部绑定

`when` 细化独立的局部索引和被匹配值时，按原声明顺序抽象类型依赖它们的局部绑定及后续依赖。值分支直接使用新绑定，证明 `when` 中的对应前提由 `@intro(name)` 引入。消去结果应用原作用域的实际绑定。SIR 把值分支抽象为受检函数，再按同一顺序传入相应操作数。[前端定型](../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt)

嵌套分支只重新引入源码可见或仍被引用的依赖绑定。消去器提供的无名假设若既未被目标引用，也未被类型、别名或结构递归使用，就留在原消去器的分支绑定中。后续的 `@intro` 因而取得真正的分支前提。

原样的 `EqTools.lymx` 已列入引导资源。`transport` 的分支可使用依赖左端点的值，`transportFrom` 使用随库检查的 `unit` 构造器，`transportSymm` 和 `transportTrans` 在原证明分支中引入变换后的前提。以证明为匹配主体的运行时消去仍待接入。[等式工具](../../prelude/lym/core/EqTools.lymx#L62)

### 证明解构

`@destruct` 用受检的单构造器消去器检查余下的证明，可按构造器字段名自动绑定，也可给出显式模式。`@intro(Pattern)` 先引入前提，再走同一条消去路径。连续或嵌套解构随分支恢复泛化的局部绑定，整体别名指向当前分支重建的值。自动解构同样检查构造器可见性。多构造器族的嵌套覆盖仍待迁移。[前端定型](../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt)

原样的 `lym/logic/Basic.lymx` 已列入引导资源。安装版重放了引用合取投影、合取和析取交换律及存在量词映射的客户端定理，公理列表为空。[逻辑基础](../../prelude/lym/logic/Basic.lymx)

### 普通运算符调用

普通全函数的运算符声明使用现有符号和结合方式规则，导入及重导出随同函数传递运算符元数据。候选按操作数定型，选定后生成对该受检函数的普通调用。算术上下文可为数字字面量提供类型。值位置的 `==` 检查比较函数的 Bool 结果，命题位置的 `==` 构造核心等式。命题中已经确定的 Bool 操作数可约束另一侧的嵌套比较。[运算符声明](../language-reference/05-declarations.md#52-函数与契约) · [值比较与命题](../language-reference/07-expressions-statements.md#日常比较与布尔值)

安装版重放了跨包运算符调用的后件，并用 JVM 入口分别取得自然数和布尔结果。纯程序的 `&&` 与 `||` 复用受检布尔 `if`。检查右操作数时可以使用左操作数的实际分支等式，JVM 仅在需要时求值右操作数。词法 `context` 运算符和跨文件自定义符号的语法收集仍待接入新链。 [JVM 短路](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmReturnIntegrationTest.kt)

### 证明中的归纳假设

`@induct` 使用同一个受检归纳消去器构造分支。`with` 中的名字按构造器的递归字段次序绑定到消去器提供的前提。归纳假设的完整依赖类型来自消去器的分支签名。前端单测在含两个递归字段的构造器上核对不同的假设，调换假设或在零递归字段处分配假设时均拒绝。[归纳定型](../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt)

JVM 入口使用原样的 `natEqual` 对相同及相邻的自然数分别返回 `true`、`false`。[自然数比较](../../prelude/lym/math/nat/compare/Basic.lymx)

### 不同构造器之间等式的空分支

空 `when` 匹配等式证据时，若两个端点归约至同一归纳族的不同构造器，前端可用该族的可见消去器构造一个谓词，使它在一端成立，在另一端返回 `False`。前端用 `Eq.rec` 沿等式运输已有的证明，得到由 kernel 检查的 `False` 证据。核心项与 SIR 都消去该证据。无法构造上述谓词或识别端点构造器时，沿用常规覆盖检查。[不相交证书](../../src/frontend/src/main/kotlin/lymc/elab/proof/ConstructorDisjointness.kt)

单个固定构造器索引的字段各为不同局部项时，前端可以将返回类型中用到的独立字段抽象为对实际索引的受检投影。消去器在每个分支按实际索引实例化返回类型，并携带实际索引等于固定索引的前提。省略的分支由不相交证据和 `False.rec` 闭合，原调用在固定索引上使用自反证据。定向核验覆盖 `Store` 的依赖值与前序存储，以及同一固定索引仍有额外可达构造器时的拒绝。多索引细化与目标运行降低仍待接入。[返回族构造](../../src/frontend/src/main/kotlin/lymc/elab/FixedIndexResult.kt) · [依赖数据核验](../../src/toolchain/src/test/kotlin/lymc/cli/check/DependentDataTest.kt)

原样的 `heap/Typed.lymx`、`Address.lymx` 和 `ObjectArrayBody.lymx` 已纳入发行资源。结构递归可以显式传入与整条定义的受检层级顺序等价的层级实参。局部嵌套匹配按匿名绑定的归约类型判断依赖，保持归纳假设和实际运行字段的区分。调用定型先比较保留别名的类型，使 `extendLocated` 可从参数的 `Located` 类型推断索引。[固定索引的存储选择](../../prelude/lym/program/heap/Typed.lymx#L212) · [位置查找](../../prelude/lym/program/heap/Address.lymx#L74) · [对象数组工作体](../../prelude/lym/program/heap/ObjectArrayBody.lymx)

### 局部证明

`@have(name, proposition) { ... }` 先在当前作用域检查命题及其子证明。证据核验后，后续动作才可以使用新名字。子证明自己的局部绑定随子证明结束。前端用 Core 的局部绑定将证据连到后续证明，安装时仍核验完整证书。[前端定型](../../src/frontend/src/main/kotlin/lymc/elab/LogicProofScripts.kt)

原样的布尔分类定理与基础自然数比较源码已列入引导资源。安装版重放了分别引用 `natEqualSound` 和 `natEqualFalseIff` 的客户端定理，公理列表均为空。[布尔分类](../../prelude/lym/logic/Bool.lymx) · [自然数比较](../../prelude/lym/math/nat/compare/Basic.lymx)

### 显式判定值

`Decidable<P>` 作为已检查的归纳数据使用，分支证据由构造器提供。原样的判定值定义、析取消去和基础判定函数已列入引导资源。安装版重放引用 `decideOfBool` 的客户端定理，公理列表为空。[判定值](../../prelude/lym/logic/Decidable.lymx) · [显式判定函数](../../prelude/lym/logic/decidable/Basic.lymx)

前端把 `@decisionFor` 的关联命题解析成声明身份。安装器检查实际程序、参数顺序和 `Decidable` 返回类型，再核对定义包或同模块内公开重导出的包对命题或直接名义类型有权登记。已登记的候选随命题或直接名义类型可见。工具链可以推迟调用者的核验，等待同模块内可能匹配的注册，已知的名义类型实参不匹配时可提前排除。选择时逐项检查原命题实参及完整调用类型。安装与无源码重放均核对隐式引用是否用于获准的判定消去。按名称调用判定函数仍遵循普通导入与可见性规则。 [判定登记](../../src/semantics/src/main/kotlin/lymc/installation/DecisionBinding.kt) · [多包归档测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/LogicLibraryTest.kt) · [判定查找规则](../language-reference/10-contracts.md#命题判定)

纯程序的 `if (P)` 在最近的适用词法层选择 `context Decidable<P>`。词法查找缺少候选时，才考虑与原命题匹配的默认判定。默认判定读取一次求值后的原实参，具名实参先按书写顺序求值，再按判定的形参位置传递。两个分支分别取得实际的证明与反证。没有可用判定或最佳候选存在歧义时，诊断定位到条件。值位置仍按布尔运算规则解释比较运算符。 [词法查找测试](../../src/toolchain/src/test/kotlin/lymc/cli/check/LogicCheckTest.kt) · [JVM 判定测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmVariantLayoutIntegrationTest.kt)

显式调用 Prelude 的 `boolDecidableEq(left, right)` 可以在 JVM 中执行。非索引、非递归的归纳值依据实际受检构造器的字段计算布局。字段均可擦除时，开放的命题参数无需进入运行表示，JVM 只保留构造器标签。分支中的源码证明仍由各自的标签绑定。布尔相等和不相等分别执行返回 `9` 和 `4` 的分支，调换候选目标中的分支被独立核验拒绝。 [语义布局测试](../../src/semantics/src/test/kotlin/lymc/installation/RuntimeVariantTest.kt) · [JVM 判定测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmVariantLayoutIntegrationTest.kt)

原样的自然数顺序及减法定理已列入引导资源。安装版检查了对 `natLeDecision` 的实际调用，并重放引用 `natMinusAntitone` 的客户端定理，公理列表为空。[自然数顺序](../../prelude/lym/math/nat/order/Basic.lymx#L105) · [减法定理](../../prelude/lym/math/nat/order/Subtraction.lymx#L124)

原样的等式公开接口已进入发行清单。`lym.core` 的 Bool、Nat 和 Int 判定重导出保留了各自的声明身份，客户端通过 `lym.core.boolDecidableEq` 调用时仍使用 `lym.logic.bool.boolDecidableEq`。[等式公开接口](../../prelude/lym/core/EqualityInterfaces.lymx)

### 依赖记录的构造与访问

普通全函数的 SIR 记录构造器、静态实参、有序字段操作数和具体字段访问。证明操作数保留在 Core 中，安装器核对它确实证明一个命题。构造器的实际形参与依赖证据一起由 kernel 检查。以 `Size` 为期望类型的非负字面量构造受检的 `Size` 值，依赖类型中的 `Size(1)` 和同类型的 `1` 沿同一构造路径处理。

字符和字符串表达式保留 UTF-16 码元。字符通过受检的 `uint16FromIntWrapping` 构造，紧凑字符串字面量从源码定型传入 Core 和 SIR，重放编码按原码元保存补充字符和孤立代理项。`String(units)`、`.units` 和模式匹配沿用受检 `List<Char>` 定义。[文本类型](../language-reference/06-types-and-propositions.md#62-基本类型) · [源码核验](../../src/toolchain/src/test/kotlin/lymc/cli/check/LogicCheckTest.kt)

源码成员访问引用基于记录消去器构造的受检访问函数。安装时独立核对它在构造实例上取得对应字段，并将访问函数与字段身份绑定。限定调用、接收者字段语法及导入后的字段访问使用同一份定义。kernel 的记录 η 继续适用于 LCC 的不透明投影。[字段访问函数设计](interface-accessors.md) · [新链安装](../../src/semantics/src/main/kotlin/lymc/installation/RecordAccessors.kt)

擦除从受检构造器类型确定运行字段的顺序及类型，MIR 保留记录构造、字段读取和实际运行槽。独立核验逐项核对保留的字段与源码对应。类型实参及证明字段仍参与逻辑核验，运行记录只保存实际数据。[MIR 擦除核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedMir.kt)

构造器 `ghost` 字段的位置随受检声明发布。前端按逻辑表达式检查其实际操作数。独立对应检查核对构造实参的实际位置与 Core 项，并拒绝在数据位置使用 `ghost` 投影或模式绑定。布局按同一组位置跳过字段。跨包测试核对构造、逻辑投影和运行期拒绝，JVM 测试核对超出容量的 `Size` 可留在 `ghost` 字段，普通字段照常构造和读取。显式消去器的运行转换仍待接入。[源码用例](../../src/toolchain/src/test/kotlin/lymc/cli/check/LogicCheckTest.kt) · [JVM 布局](../../src/backend-jvm/src/test/kotlin/lymc/backend/jvm/JvmRecordLayoutTest.kt)

普通纯全函数的直接调用按受检签名检查 `ghost` 实参，Core 保留该实参，运行调用布局擦除相应槽位。独立对应核验检查每个擦除位置的实际 Core 项，薄接口与本地工件记录同一形参阶段。 [形参签名](../../src/semantics/src/main/kotlin/lymc/signature/CallableSignature.kt) · [安装测试](../../src/semantics/src/test/kotlin/lymc/installation/ProgramInstallationTest.kt)

纯全函数的 `ghost val` 保留实际 Core 初始化项，后续依赖类型和证明可以引用该绑定。对应核验核对初始化项并拒绝从普通运行操作数引用该绑定。擦除跳过初始化和运行槽分配，后续普通局部值沿用其声明顺序。 [定型](../../src/frontend/src/main/kotlin/lymc/elab/LogicTerms.kt) · [擦除回归](../../src/compiler/src/test/kotlin/lymc/translation/validation/CheckedMirTest.kt)

效果工作体用相同的逻辑规则检查不可变 `ghost val`。词法别名保留实际初始化项及阶段，命题类型的绑定可供 `@assumption()` 使用。普通实参和运行目标读取别名时执行阶段检查。仅添加这种绑定和局部证明时，效果图的操作数、执行步骤和局部槽保持原样。安装版可检查原样 `GhostLedger.lym`，其中逻辑列表引用本次已完成的字段读取。 [定向前端回归](../../src/frontend/src/test/kotlin/lymc/elab/ProofLocalElaborationTest.kt) · [源码实例](../../tests/fixtures/program-contracts/surface/GhostLedger.lym)

### 单索引递归的擦除

单构造器的索引族可以擦除消去器的 ghost 主项。当唯一数据字段对应实际索引且递归字段的子索引正是回调收到的后继时，独立对应核验从实际 Core 应用确认这两项关系。原递归字段只进入逻辑作用域，递归假设接收实际后继及经 kernel 核验的命题证据。返回族须独立于见证，并在抽象索引下具有与本次结果一致的运行布局。 [结构识别](../../src/semantics/src/main/kotlin/lymc/sir/ErasedIndexRecursion.kt) · [对应核验](../../src/semantics/src/main/kotlin/lymc/installation/ProgramCorrespondence.kt)

擦除生成普通工作体与递归闭包。闭包先绑定实际后继，下降证明对应的无实参应用才执行自调用。MIR 独立核验实际索引、分支、递归目标和证明应用层。由此保留了只部分应用回调的程序行为，JVM 沿用普通闭包和调用。 [MIR 核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedMir.kt) · [JVM 回归](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmReturnIntegrationTest.kt)

JVM 将 `Size` 表示为 `int`。从 `Nat` 构造 `Size` 时检查容量，读取 `toNat` 时恢复自然数。单数据字段记录复用该字段的物理表示，构造与访问保留字段计算的次数和顺序。后端测试实际执行了包装入口，确认超过 JVM 容量的擦除上界不参与运行，并核对从 `Nat` 构造 `Size` 后再投影仍报告容量错误。[JVM 布局测试](../../src/backend-jvm/src/test/kotlin/lymc/backend/jvm/JvmRecordLayoutTest.kt)

新检查器加载 Prelude 的 `Index<n>` 和它依赖的 `Lt`。定义 `natLe` 中的 `when` 采用受检消去器，递归调用引用实际较小字段的归纳假设。对 `Index<2>` 构造位置 0 和 1 并读取 `value`，可分别重放两个返回值的后件。位置 2 的构造在严格小于证据处被拒绝。[Index](../../prelude/lym/collections/array/Index.lymx) · [自然数顺序](../../prelude/lym/math/nat/order/Relation.lymx)

### 普通扩展成员

导入和重导出按源码成员名发布重载的候选集合。精确导入接收者类型带入其可见成员，扩展函数和扩展属性沿用各自的显式导入、别名或包导入。普通扩展调用按可见的成员名、接收者和实参类型选定声明，将实际接收者作为普通调用的第一个值实参。逻辑表达式和程序定型使用同一个候选作用域及应用定型规则。字段优先于扩展属性。继承的 `val` 使用接收者类的受检投影，经同地址父视图读取实际字段。公开规格可引用可见类的公开稳定字段，私有字段沿用其声明类的访问范围。 [接收者解析测试](../../src/toolchain/src/test/kotlin/lymc/cli/check/ReceiverMembersTest.kt) · [薄接口继承用例](../../src/toolchain/src/test/kotlin/lymc/toolchain/ThinLibraryInterfaceTest.kt)

### 不可变局部绑定

纯函数支持带尾值的块和函数体末尾的显式 `return`。`val` 的初始化值在外层作用域定型，剩余表达式在其类型扩展的作用域定型。SIR 的绑定与 Core 的 `let` 逐一对应。已核验的命题证明可以擦除。运行数据的初值及被丢弃的表达式保留严格求值，即使后续没有引用其值。MIR 和 JVM 降低分别核对初值、值槽与作用域。定向验证中，删除未使用的 `Size` 初始化会被转换核验拒绝，实际 JVM 入口遇到超容量的初值仍报错。[源码检查](../../src/toolchain/src/test/kotlin/lymc/cli/check/LogicCheckTest.kt) · [JVM 布局测试](../../src/backend-jvm/src/test/kotlin/lymc/backend/jvm/JvmRecordLayoutTest.kt)

逻辑块中的局部名称通过普通 `let` 引用实际初值，因此依赖类型可经 ζ 归约取得对应证据。此处仍按已有 Core 规则检查外层绑定。可执行 SIR 块继续记录一次初始化和实际局部槽，运行局部值进入依赖类型的对应检查另需接通。[Core 规则](../kernel-rule-spec.md#2-typing-rules) · [局部代换用例](../../src/frontend/src/test/kotlin/lymc/elab/LogicProofScriptsTest.kt) · [既有局部绑定设计](checked-source-sharing.md)

### 元组与列表字面量

元组和列表字面量使用 Prelude 中已检查的 `Pair.intro`、`List.nil` 和 `List.cons` 构造器。定型根据期望类型补全类型实参和层级，列表也可从能定型的元素取得类型。普通程序的 SIR 保留原顺序的元素及构造器绑定。嵌套复合结果的多字段 JVM 布局和普通递归归纳数据布局仍待接入。

### 函数值与严格调用

闭包的逻辑签名来自已核对的 Core 定义。擦除按每层函数类型确定实参和返回载体，证明形参不占运行槽，应用仍调用对应的无参步骤。运行函数值可以作为普通实参、局部值或返回值。嵌套闭包在调用时读取创建处的实际捕获。MIR 和 JVM 核验分别核对其签名、作用域及每个引用的值槽。[闭包捕获核验](../../src/compiler/src/test/kotlin/lymc/translation/validation/CheckedMirTest.kt)

无前置条件且有值形参的具名全函数可作为运行函数值。前端以受检声明身份解析类型实参和宇宙实参，生成在其声明值形参全部就绪后执行的调用。定义返回的函数由后续应用单独调用。Prelude 的 `textEqual` 通过这条路径将 `charEqual` 传给 `listEqualBy`。[文本比较](../../prelude/lym/text/Basic.lymx#L21)

一次 `f(a, b)` 先求值函数和该组实参，再执行应用。写成 `f(a)(b)` 时，第一次调用在 `b` 求值前执行。用两个不同的超容量初值验证了这两个入口的失败顺序。分次应用可保存并调用剩余闭包。JVM 为每个物理签名生成专用接口，原生 `Int`、`Boolean` 实参和结果沿接口直接传递。命令行适配器仍只公开标量实参和结果。[批量与分次调用核验](../../src/backend-jvm/src/test/kotlin/lymc/backend/jvm/JvmRecordLayoutTest.kt)

### 模式匹配的运行分支

MIR 保留受检构造器身份、各分支运行字段的类型及分支体。匹配只求值一次主体，进入所选分支时绑定同一主体及该分支的字段。现在可降低 `Bool`、`Nat` 与单存储字段记录的匹配。`Nat` 使用自然数载体判断零，在后继分支需要字段时才取得前驱。匹配记录时，逻辑参数和证明字段擦除，`Size` 的存储值可恢复为自然数。未使用的归纳假设不触发运行调用。[转换核验](../../src/compiler/src/test/kotlin/lymc/translation/validation/CheckedMirTest.kt) · [JVM 前驱绑定](../../src/backend-jvm/src/test/kotlin/lymc/backend/jvm/JvmReturnTest.kt)

实测在大自然数上直接取得前驱，并在嵌套匹配中分别返回外层主体和内层字段。若容量转换只出现在一个布尔分支，选择另一分支时可以返回同一个超容量自然数，执行该转换的分支才报告容量错误。

### 归纳构造的运行字段

构造与匹配使用从受检构造器取得的同一份字段签名。签名保留实际运行字段的顺序和类型，证明及类型字段在这里擦除。MIR 检查构造操作数的类型，独立擦除核验还逐项核对源码中的实际实参。删去字段后伪造签名，或换成另一个同类型实参，都会被拒绝。JVM 标量适配另核对原构造器的全部字段，只有能完整提供这些字段的布局才获准接收宿主传值。[构造器擦除测试](../../src/compiler/src/test/kotlin/lymc/translation/validation/CheckedMirTest.kt) · [JVM 构造和入口测试](../../src/backend-jvm/src/test/kotlin/lymc/backend/jvm/JvmReturnTest.kt)

JVM 将受检的自然数后继构造降低为 `BigInteger` 上的后继运算，核验器继续核对它的实际操作数。随附 Prelude 安装时为 `plus`、`minus`、`times`、`natEqual` 和 `natLeBool` 建立 intrinsic 绑定。Kernel 直接归约具体值，符号项继续按 Prelude 定义归约。纯函数和效果程序共用同一种 MIR 运算，JVM 使用 `BigInteger` 保持任意精度，自然数减法截断到零，比较结果采用已受检的 `Bool` 构造器。[Prelude 算术](../../prelude/lym/math/nat/Arithmetic.lymx)

自然数商余使用受检调用所返回的 `Pair<Nat, Nat>`。`natDivRemValues` 在普通调用定型中取得除数非零的证据，擦除时只保留被除数和除数。`natDivRemSuccValues` 接收除数的前驱。JVM 对每次调用执行一次 `divideAndRemainder`，按商、余数的顺序构造记录。Kernel 用实际受检的 `Pair` 构造器归约具体值，开放项沿用 Prelude 方程。[Prelude 商余](../../prelude/lym/math/nat/divrem/Basic.lymx)

内核对原生运算的每个自然数实参使用同一条读取路径。例如 `Succ(Succ(plus(1, 1)))` 的外层构造器已知，内部的加法仍需计算。检查器在当前弱头归约栈上暂存两层后继，算出内部的值再合并，随后清空这一实参的计数。这样，除余与加法都能读取递归调用积累的闭合实参，保留原来的展开限制和步数预算。遇到变量、不可展开的尾部或已停住的自然数消去器时，按原始实参处理普通定义方程。这里沿用已有的受检 Prelude 规则。[操作数与递归调用测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/NaturalOperandTest.kt)

任意精度的 `Int` 由 `NonNeg(n)` 和 `NegSucc(n)` 表示，分别对应 `n` 和 `−n−1`。JVM 用有符号 `BigInteger` 承载，构造及匹配仍按这两个受检构造器核对，`Int` 和 `Nat` 保留各自的类型。`intFromDifference` 由同一 intrinsic 机制登记，Kernel 和 JVM 计算两个自然数的有符号差。整数加减乘沿用 Prelude 的组合定义。[Prelude 整数算术](../../prelude/lym/math/int/Arithmetic.lymx)

整数商余分别登记为欧几里得除法和向零截断除法。`intDivRem` 返回 `Pair<Int, Nat>`，余数满足 `0 ≤ r < |除数|`。`intTruncatingDivRem` 返回 `Pair<Int, Int>`，商向零取整，非零余数与被除数同号。两者沿普通调用规则检查非零证据，擦除时仅保留被除数和除数，JVM 每次只执行一次底层商余计算。Kernel 归约闭合值，开放项继续按 Prelude 方程计算。[欧几里得商余](../../prelude/lym/math/int/Division.lymx) · [截断商余](../../prelude/lym/math/int/TruncatingDivision.lymx)

随附 Prelude 安装 `String` 时，Kernel 使用实际受检的 `String`、`Char`、`UInt16` 与 `List` 建立 UTF-16 构造视图。文本长度、拼接、相等、索引和切片在实参具体时直接归约，符号项继续计算 Prelude 方程。JVM 用原生 `String` 承载文本，按实际构造、投影或模式绑定在文本与 `List<Char>` 之间转换。文本运算共用同一登记入口。`get` 和 `substring` 沿用受检范围前提，`getOrNone` 构造受检的 `Option<Char>`。`take`、`drop` 和可选索引在缩窄任意精度实参前按 UTF-16 长度限制范围。[文本计算方程](../../prelude/lym/text/Basic.lymx) · [文本公开方法](../../prelude/lym/text/Methods.lymx)

`UInt16`、`Int32` 和 `Int64` 共用定宽整数登记、布局以及带宽度的运算标识。JVM 使用 `char`、`int` 和 `long`，保持 `Int32` 与 `Size` 各自的受检类型。加减乘、取负、比较和精确及回绕转换直接使用目标操作。定宽字面量在前端按已确定的类型核对范围，已知的定宽常量直接由 JVM 发出。受检加减乘、取负和范围转换随 Prelude 发行，条件和 `ArithmeticException` 由普通源码定义。三种位宽的商余工作体均要求针对本次除数的非零证据。普通 `.lym` 直调有符号商余时可以复用已有证据，缺少证据时执行声明签发的判定，零除数沿失败边抛出 `ArithmeticException`。`.lymx` 调用继续静态履行前提。 [核心定宽整数](../stdlib/numbers.md#核心定宽整数)

### 结构递归的运行调用

前端标出被匹配的普通参数。它的类型可收回到静态参数作用域时，消去器的返回族先绑定该参数，再按声明顺序绑定其余普通参数及其依赖类型。结构参数可以位于声明中间，函数签名与调用顺序保持源码次序。安装器核对匹配对象及转发的实参。申请运行时重入还须满足受检消去器的参数、返回族与分支都独立于本次普通实参，递归字段属于同一族，并且递归调用传齐其余参数。可变化的索引须对应彼此不同的可擦除数据参数，不能出现在其他静态参数的类型中，也不能由统一参数、返回族或分支直接捕获。若分支捕获了本次调用的原参数，原 Core 消去仍可在逻辑中计算，运行入口拒绝将它接成直接自调用。[依赖形参定型](../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt) · [安装检查](../../src/semantics/src/test/kotlin/lymc/installation/ProgramInstallationTest.kt)

MIR 直接进入所选分支，从本次传入的值读取其参数。核验通过的递归调用把较小字段放回结构参数的位置，将其余新实参按声明顺序传给同一特化。运行时需要的静态捕获保留自己的值槽。使用同类型的原主体代替较小字段，或删除本应求值的一次递归调用，都会被独立转换核验拒绝。[擦除核验](../../src/compiler/src/test/kotlin/lymc/translation/validation/CheckedMirTest.kt)

当前 JVM 路径覆盖自然数上的纯结构递归。所有自调用都处于尾位置时，Kotlin/JVM 将它们编译成循环，递归实参在更新入口参数前求值。存在非尾自调用时保留普通 JVM 调用及其栈开销。定向运行检查了尾调用中的两个参数互换、闭包对调用前值的捕获，以及同一分支两次调用。满足上述条件且擦除后布局不变的索引族也可直接重入。[JVM 运行测试](../../src/backend-jvm/src/test/kotlin/lymc/backend/jvm/JvmReturnTest.kt)

Prelude 原样的 `minus` 在第二个参数上递归，定向验证了正常差值、截零、五万步以上的循环及无公理依赖的结果认证。把原输入或内层匹配的同类型字段传到结构参数位置时，前端在下降检查处拒绝。对分列在结构参数两侧的超容量 `Size` 实参，JVM 先报告源码左侧的失败。[Prelude 算术](../../prelude/lym/math/nat/Arithmetic.lymx)

### 依赖数组读取

随工具链构建的 Prelude 可以请求 `@intrinsic("array.read")`。安装器先检查普通全函数及其对应的 SIR，再向 kernel 核对数组的空构造、头尾构造和读取的计算规则。任意位置在空数组上的界限证明须归约成无构造器的命题。在任意头和尾上，位置零须返回该头，后继位置须返回在同一尾上读取前一位置的结果。计算规则通过后，安装器把运行操作绑定到这次安装的实际声明。参考执行仍归约该声明的 Core 主体。 [安装器检查](../../src/semantics/src/main/kotlin/lymc/installation/ArrayBinding.kt) · [Prelude 数组定义](../../prelude/lym/collections/array/Basic.lymx)

签发原生绑定时，安装器还检查受检 SIR 的可达求值步骤。零分支直接返回头元素，后继分支以原下标的前驱读取原尾部一次。在零分支构造额外的超容量 `Size` 仍可通过普通定义的核验，原生绑定会拒绝，因为替换成原生读取会略过这次容量检查。 [工作区 Prelude 回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/ModuleReplayCacheTest.kt)

MIR 的数组读取保留实际接收者和自然数下标。擦除核验分别对照这两个操作数，逻辑上界和合法性证明不占运行槽。JVM 将布尔数组表示为 `boolean[]`，连续的头尾构造可合为一次原生数组构造。若下标来自 `Size.toNat`，JVM 核验后直接使用对应的 `int`，其他自然数下标经受检容量转换。 [MIR 核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedMir.kt) · [JVM 核验](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/validation/CheckedJvmReturn.kt)

定向试验使用 Prelude 原样的 `Array`、`readAt` 和 `getIndexed` 声明。客户端通过 `xs.getIndexed(i)` 读取，空数组分支导入随工具链构建的 `falseElim`。位置 0 和 1 的参考证书和经独立运行器启动的 JVM 产物分别得到 `true`、`false`，字节码执行原生布尔数组读。接收者调用和限定形式 `Array.getIndexed(...)` 都取得定理重放结果。位置 2 在严格小于义务处拒绝。将接收者调用的候选下标或直接读取的 MIR 与 JVM 目标 IR 下标从 0 换成同类型的 1，各自通过结构检查，独立转换核验拒绝。把读取声明的后继分支改成总返回头元素，安装器在核对后继计算规则时拒绝原生绑定。[逻辑否定和空类型消去](../../prelude/lym/logic/False.lymx) · [阶段 2 冻结用例](../../examples/safe-indexing/lym.project)

编译器回归从已核验的原生数组绑定生成 `ReadArray`。将同一个长度为 2 的数组的读取下标由 0 换成同类型常量 1，候选通过 MIR 结构检查，在对照受检操作数时拒绝。JVM 后端回归保留 Prelude 包装入口和调用实参，只把实际数组读的目标操作数换成合法位置 1，目标结构检查通过，独立转换核验拒绝。 [MIR 核验测试](../../src/compiler/src/test/kotlin/lymc/translation/validation/CheckedArrayReadTest.kt) · [JVM 核验测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmArrayReadValidationTest.kt)

### 受检数组构造

`@intrinsic("array.tabulate")` 复用数组构造器的布局核验。安装器向 kernel 核对两个计算方程。请求长度为零时得到空数组。请求长度为任意后继时，头元素由原回调在位置零计算，尾部对前驱长度递归构造，每个尾部位置先加一再传给同一回调。核验用任意回调和任意前驱验证这些方程。

安装器另对照实际 SIR 核验严格求值。它沿受检调用定位展开 `Size` 后的递归定义，核对空分支直接返回，后继分支先计算头元素再计算尾部，以及位置构造只执行已核对的自然数和记录操作。零长度分支额外执行一个会超出 JVM 容量的 `Size` 构造时，即使 Core 的返回结果与空数组定义等价，也会被拒绝签发。[安装检查](../../src/semantics/src/main/kotlin/lymc/installation/ArrayTabulation.kt) · [严格求值反例](../../src/semantics/src/test/kotlin/lymc/installation/ArrayBindingTest.kt)

临时资源清单加载了 Prelude 原样的 `tabulate`、`tabulateSized` 和相关定义，保留原生标注。由 `Nat` 模式匹配的回调经公开 `tabulate` 构造布尔数组，再用原样的 `getIndexed` 读取。两个合法位置分别取得 `true`、`false` 的参考证书和独立 JVM 结果，证书均无公理依赖。位置 2 在校验 `Index<2>` 的严格小于证据处拒绝。同类型候选将读取位置从 0 换成 1 时，MIR 和 JVM 的独立核验都拒绝。[跨模块下标项目](../../examples/safe-indexing/lym.project)

另加一次未使用的头元素回调后，普通函数仍通过检查，申请原生绑定时被拒绝。

JVM 通过同一原生绑定按顺序构造数组。返回 `i.value` 的回调得到位置 0 和 1 的参考证书和 JVM 结果。捕获布尔参数的回调在两种输入下返回各自的值。布尔数组使用 `boolean[]`，以原生 `baload` 读取，下标由回调接口的原生 `int` 形参传递。请求长度为零时，求值回调实参的工厂仍会执行。将原回调换成同类型的常量闭包后，候选通过结构检查，MIR 和 JVM 的独立核验均拒绝。

### 依赖数组持久更新

`@intrinsic("array.update")` 核对相同数组族、长度与元素类型。安装器向 kernel 核对空数组上无有效下标、位置零仅替换头元素、后继位置保留头元素并递归更新原尾部。核验器同时沿受检 SIR 确认可达分支只执行这些操作，拒绝在返回前加入会被等式化简消掉的严格求值。参考执行使用原样源码的受检 Core。 [更新源码](../../prelude/lym/collections/array/Basic.lymx#L90) · [绑定核验](../../src/semantics/src/main/kotlin/lymc/installation/ArrayUpdate.kt)

证明参数充分应用后，MIR 与 JVM 独立核对原数组、自然数下标和值三个操作数。JVM 顺序计算各操作数，将已通过界限核验的索引转换为机器下标，再复制数组并替换复制结果中的一个槽位。使用包含完整 `Basic.lymx` 的临时资源核验，原数组 `[true, false]` 的位置 1 更新为 `true` 后，Core 定理重放和独立 JVM 都确认原数组仍返回 `false`，新数组的两个位置均返回 `true`。在零位分支额外计算超容量 `Size` 或误取旧元素，两者均在原生绑定处拒绝。 [MIR 核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedMir.kt) · [JVM 降级核验](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/validation/CheckedJvmReturn.kt)

### 数组长度

`@intrinsic("array.length")` 复用数组构造器的布局核验。空构造的长度为零，头尾构造的长度为尾部长度加一。安装器核对接收者的完整类型，并要求实际主体直接返回该数组的长度索引。经过定型的同签名函数若额外执行一个初始化，即使逻辑结果可归约为同一个索引，也不能申请此原生绑定。MIR 和 JVM 核验分别核对长度操作所用的实际接收者，JVM 生成 `arraylength`。[安装与索引来源用例](../../src/semantics/src/test/kotlin/lymc/installation/ArrayBindingTest.kt)

Prelude 的 `Array`、`arraySize` 和扩展属性 `size` 已进入发行资源。空数组和双元素数组的参考证书与独立 JVM 结果均为 0、2。将用于求长度的数组替换为同一运行类型的空数组，候选 MIR 与 JVM IR 各自通过结构检查，独立转换核验拒绝。

完整原样的 `Basic.lymx` 已与 `SizeOperations.lymx` 在同一个 Prelude 模块中核验。`tabulateSized` 通过局部绑定建立并应用依赖闭包，安装器核对它只转发已求值的原回调，并把拆出的自然数传给递归实现。独立安装版从源码核验完整模块，第二个进程重放工件。客户端证明更新后原数组及副本的未更新位置仍为 `false`，选中位置变为 `true`。定理重放无公理依赖，独立 JVM 返回 `true`。 [Size 运算](../../prelude/lym/core/SizeOperations.lymx) · [完整数组源码](../../prelude/lym/collections/array/Basic.lymx) · [原生绑定核验](../../src/semantics/src/main/kotlin/lymc/installation/ArrayTabulation.kt)

`lym.collections.array.index` 的下标相等定理也在同一个 Prelude 模块中核验，仍由原包公开。它把底层自然数位置相等提升为同长数组的 `Index` 相等。模块回归从公开接口定位并重放该定理。参考执行已核验封闭泛型类实例的分配和字段访问。`MutableArray` 的源码迁移还需要在泛型成员体中访问私有存储，以及按下标限定效果权限。 [下标相等定理](../../prelude/lym/collections/array/index/Equality.lymx) · [跨包构建与重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/CompilationSessionTest.kt)

`IndexedCopyFrames.lymx` 随同一清单核验。它用实际索引、读到的值和更新后的堆说明复制保持其他位置的观测，也覆盖两个参数引用同一个数组的情况。安装版用 3.30 秒构建包含该文件的 141 份源码与 23 个包，新进程用 1.46 秒恢复。通过公开重导出重放 `keepObservedAcrossIndexedCopy` 时，内核核验了实际依赖的 38 份证书，公理摘要为空。 [数组复制保持规则](../../prelude/lym/program/semantics/array/IndexedCopyFrames.lymx)

Prelude 同批核验了半开窗口权限、写后读取、调用方授权与快照回复。通过公开接口重放 `extendFrozenSlots`、`callerGrantsIndexedCall` 和 `arraySnapshotReply`，分别核验了 1、117 和 58 份证书，公理摘要及不透明定理列表均为空。 [窗口范围](../../prelude/lym/program/semantics/array/FrozenSlots.lymx) · [调用方授权](../../prelude/lym/program/semantics/CallerIndexedGrant.lymx) · [快照回复](../../prelude/lym/program/semantics/ArraySnapshotFrames.lymx)

数组观测的后续规则也进入同一清单，覆盖名义字段变更后保持投影、登记单元的访问器和调用返回的分配位置。通过公开重导出重放 `keepProjectionAcrossNominalField`、`registeredAccessors` 和 `returnedCellDescription`，分别核验了 36、3 和 31 份证书，公理摘要及不透明定理列表均为空。

同一 Prelude 清单核验了投影读取回复、写后观测和调用后的目录保持。重放 `currentProjectedReply`、`projectedWriteFact` 和 `entryRunKeepsDirectory` 时，分别核验了 3、68 和 31 份证书，公理摘要及不透明定理列表均为空。

参考执行可以直接处理由受检 `Projection` 生成的 `HeapOp.inspect` 和 `HeapOp.update`。执行器在 `rawProjection` 展开前取得原投影，核验该引用在当前堆中的位置，并检查实际请求与 `HeapStep` 的对应。对初始值为 `(9, 17)` 的数组，保存快照后写入第 0 项，实际槽位读取和旧快照分别给出 `(37, 17)` 与 `9`。已核验的前缀和 `EntryRuns` 证书保留实际读写步骤。直接构造的原始请求若没有可取得的受检投影，当前执行入口会拒绝在堆上执行。伪造下标与访问器对应关系的反例保留了上一份受检前缀。 [投影堆步骤](../../src/semantics/src/main/kotlin/lymc/installation/CheckedHeap.kt) · [参考执行](../../src/reference/src/test/kotlin/lymc/reference/HeapReferenceTest.kt)

参考执行识别 Core 的 `HeapOp.selectVirtual`。它按当前堆中的实际接收者地址和槽键恢复登记值，以 `VirtualSlotAt` 核对槽的类型与实际回复。选择沿用前缀和完成证明的普通堆步骤，堆和登记表保持原状态。续体接收该次选择的实际值。 [受检槽选择](../../src/semantics/src/main/kotlin/lymc/installation/CheckedHeap.kt) · [Prelude 堆步骤](../../prelude/lym/program/semantics/Heap.lymx)

`virtualSlotView` 将登记返回的句柄存入对象的虚槽行。`invokeVirtualSlot` 从实际接收者的分配描述中取得 `Fn`，把同一个接收者地址和已求值的实参一同交给 `Computation.invoke`。槽签名描述统一的调用载荷，工作体可用注册时捕获的初始化元数据和调用时传入的地址构造所属类视图。该表示适用于 `Type 0` 堆，分配、选槽和调用沿用同一套堆与登记规则。 [槽行](../../prelude/lym/program/heap/ObjectLineage.lymx) · [虚槽调用](../../prelude/lym/program/computation/Computation.lymx)

带虚槽的类生成可接收槽行的分配描述。它在最近类优先的普通类视图之后追加槽行，稳定元数据、对象体与成员投影仍来自同一布局。普通类描述使用空槽列表。安装器按规范槽身份选取继承链上最近的受检声明。薄接口里的覆写仍占据该槽，工作体由定义它的库保有。 [类布局](../../src/semantics/src/main/kotlin/lymc/installation/NominalClasses.kt) · [模块安装](../../src/semantics/src/main/kotlin/lymc/installation/ModuleInstallation.kt)

源码构造先求值实际构造参数。安装器根据公开槽签名与受检类布局签发 `BoundFactory`，工厂用选中的公开方法作为身份。捕获值来自这次初始化的所属类元数据，工作体在调用时才接收实际地址。独立核验核对登记凭据和捕获值，并用实际登记回复重建 Core 分配描述。SIR 沿用原有分配指令，归档保留有序公开工厂身份。只有参考部署实际登记工厂时才解析隐藏 Core 工作体，当前覆盖工作体可实例化于调用方错误类型、且无需其他登记依赖的槽。JVM 依据类 ABI 链接提供方的构造器与实例方法。 [源码降低](../../src/frontend/src/main/kotlin/lymc/elab/EffectProgramElaboration.kt) · [参考部署](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramLinking.kt) · [分配对应核验](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt)

`#nothrow` 可以证明只登记虚槽的分配。证明沿每次实际创建的句柄和登记表增长继续检查，登记步骤的证明以工厂的选择证据为前提。参考部署用实际代码绑定闭合这些前提。Prelude 也已核验虚调用的组合规则，它将正常退出的前提绑定到本次选中的句柄及携带原接收者地址的实参。源码证明仍需为该前提提供证据。 [工厂证明状态](../../src/semantics/src/main/kotlin/lymc/installation/LinkedWorkerCalls.kt) · [虚调用组合规则](../../prelude/lym/program/semantics/callable/LinkedNormalExits.lymx)

直接的源码虚调用按静态接收者视图读取公开签名和规范槽。求值先保留实际接收者，再按普通调用规则处理实参。Core 从该对象的槽中取得句柄，并将同一地址和实参交给选中的工作体。对应核验逐项检查接收者、槽键、实参包和正常后继边。 [虚调用操作](../../src/semantics/src/main/kotlin/lymc/sir/EffectCallOperands.kt) · [调用对应核验](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt)

类方法里的 `super.method(...)` 从词法父类查找方法，并以声明该方法的父类视图传递 `this`。安装时根据所属类重选允许直接调用的虚方法，再从 Core 的实参和局部定义复核接收者确实是原 `this` 的父视图。已签发的成员名用于登记和关联契约，私有工作体保留自己的名字。普通方法可以直接登记父虚方法。闭合 Core 追踪在分配虚槽时仍要求槽实现不依赖其他登记句柄，因此带 `super` 调用的非叶覆写暂不能通过该追踪入口部署。[调用登记](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramLinking.kt)

JVM 发布独立库时，MIR 核验器从公开、可继承的类布局中记录本地虚方法的声明名和已核验的实现位置。发布器为这些实现生成直接调用入口，按声明名核对物理签名和库标识。实例方法与直接调用入口复用同一个方法体。调用方的 `super` 可使用该入口，普通调用仍经过虚方法表。应用程序不能把这些私有实现选为启动入口。[跨库运行回归](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt)

MIR 在共用函数图中保留类拥有的虚槽工作体，公开静态入口仍由模块接口决定。JVM 将受检工作体生成实例方法，把本次调用的 `this` 绑定到受检接收者，并用 `invokevirtual` 调用规范槽。同一编译单元中，若虚方法同时被直接调用，JVM 生成一个静态实现，实例方法转交原接收者，直接调用也进入同一实现。库的类 ABI 记录虚方法的签名和开放性。跨 JVM 类调用所需的本库辅助方法随实现交付。 [MIR 对应核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedEffectMir.kt) · [JVM 类 ABI](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/abi/JvmNominalClassSignature.kt)

`val saved = view.choose` 在绑定点保留实际接收者。Core 当场选择登记句柄，调用 `saved(...)` 时使用该句柄和原接收者地址。相应的 MIR 局部槽保存对象引用，JVM 调用该对象的实例槽。对象的虚槽随分配确定，因此 JVM 局部绑定只需保存该引用。给 `view` 重新赋值后，`saved` 仍调用原对象。 [绑定对应核验](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt) · [捕获接收者的 MIR 核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedEffectMir.kt)

普通工作体可以经可见的定长数组字段使用受检 `getIndexed`，或把 `updatedIndexed` 的结果立即写回同一局部对象的同一字段。实参已求值时，前端核对实际调用与数组存储字典中的操作一致，再从对象的受检布局构造相应槽位请求。SIR 和归档保留实际接收者、字段声明、下标及写入值。直接工作体的 `#reads` 和 `#modifies` 可以用入口参数中的 `Index` 冻结单个槽位。将实际写入换成另一个同类型下标会在权限证书处被拒，归档重放也会拒绝只替换下标的候选。 [源操作与权限重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/IndexedEffectProgramTest.kt)

单槽权限 `box.contents[i]` 也可使用 `Nat` 或 `Size` 类型的入口参数。安装器用入口已有证据核验 `i < length`，并按同一个自然数位置冻结权限。实际槽位请求仍使用受检的 `Index`，其位置必须落在该权限内。 [数值下标权限回归](../../src/semantics/src/test/kotlin/lymc/installation/ArrayBindingTest.kt)

MIR 从受检 `Index` 布局取得运行期的 `Size` 值，保留其实际接收者，证明字段随既有擦除规则去除。中端和 JVM 分别核验数组字段、对象、下标及替换值。JVM 与普通不可变数组复用复制后更新的实现，再把副本写回原对象的同一字段。定向运行返回 `(Array(9, 17), (37, 17))`，首项为写之前读出的快照。换用同类型的另一实际下标、改写另一个对象或兄弟字段、替换写入值或整字段写入，均在对应核验处拒绝。 [MIR 对应](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedEffectMir.kt) · [JVM 定向用例](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

`#reads` 和 `#modifies` 也可冻结 `box.contents[lo..<hi]`。上下界取自入口参数或字面量，安装器核验 `lo ≤ hi ≤ length`，并按每次实际请求证明其下标位于半开区间内。调用方按实际对象和实参核验区间包含。归档同时检查区间合法性和访问权限，保持工作体原有的访问定理接口。定向用例覆盖符号下界、调用方提供较宽区间、越界写后恢复、上界超过数组长度，以及变更归档边界后复用旧证书。符号界限可使用作用域中已有的次序证据，例如 `Index` 的有效性。 [区间证据](../../src/semantics/src/main/kotlin/lymc/installation/FrozenSlotAccess.kt) · [权限与重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/IndexedEffectProgramTest.kt)

安装版用 3.01 秒将原样 quicksort 的 `sortbag`、`partitionhistory` 和 `sortorder` 发布为一个多包库。移走三份提供方源码后，新进程用 3.07 秒重放 `sortorder.joinSorted` 及其依赖，实际核验 17 份证书，公理摘要与不透明定理列表均为空。该定理合并枢轴两侧已证有序的区间。 [有序性证明](../../examples/program-contracts/quicksort/sortorder/PartitionOrder.lymx#L172)

普通纯函数写出 `#pure #terminating #nothrow` 时，也走 `#total` 的受检路径。安装版据此发布原样的快排模型 `Endpoint.lym` 和 `Pivot.lym`，用时 2.88 秒。移走两份源码后分别从归档取得 `lastOfInterval` 和 `Pivot` 的签名，公理摘要均为空。 [区间末项](../../examples/program-contracts/quicksort/sortmodel/Endpoint.lym) · [枢轴模型](../../examples/program-contracts/quicksort/sortmodel/Pivot.lym)

单独声明 `#pure` 的普通函数定型为效果工作体。`$purity` 约束实际工作体可达前缀中的请求，允许原样抛出调用者提供的异常。`#nothrow` 另行核验。具名登记调用沿用已核验的调用点、实参和登记句柄。调用方的证书要求实际被调工作体提供纯性证据，部署时在同一个代码表和当前登记表中兑现该前提。链接器为取得具名句柄而执行的登记在入口前缀中单独核验，源码工作体仍必须排除所有堆和登记请求。发布工件保留声明和证书，重放依据受检调用点重建命题。 [调用证明](../../src/semantics/src/main/kotlin/lymc/installation/PurityProof.kt) · [部署证明](../../src/semantics/src/main/kotlin/lymc/installation/EffectLinkContracts.kt) · [归档回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectPurityTest.kt)

度量循环的纯性、访问权限和正常退出使用同一份受检迭代，保留实际的回复、回边和退出。循环归纳可组合局部计算和已登记的纯性证书，静态证明对符号轮数成立。私有可变工作区需要分配来源与出口封闭性的证据，效果程序的 `#terminating` 需要覆盖合法入口的终止证据。 [循环归纳](../../prelude/lym/program/loop/MeasuredComputation.lymx) · [度量循环归档重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectPurityTest.kt)

普通效果入口的首批终止证明沿受检顺序计算、分支和处理器组合实际完成。核验接受抛出和捕获异常的有限工作体，拒绝没有完成证据的循环。薄接口签发 `#terminating`，同一公开保证下更换私有工作体保持接口身份。包含证明的本地快照在移走源码后仍可恢复，替换成另一同签名工作体的证明时在 kernel 核验处拒绝。 [终止证明回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectTerminationTest.kt)

参考执行可从已观察的入口登记签发 `RegistrationPreparation`。单个名称创建和整组原子登记共用这一证书，固定实际回复、登记后的状态以及接下来将执行的计算。调用或堆操作开始后，执行证书继续按一般前缀和真实出口构造。 [登记规则](../../prelude/lym/program/semantics/RegistrationPreparation.lymx) · [参考执行](../../src/reference/src/test/kotlin/lymc/reference/LinkedComputationReferenceTest.kt)

普通无度量 `while` 与度量循环共享 SIR 区域和 MIR 循环边。归档保留迭代体候选。安装器在原词法位置逐项核对捕获和初始状态，并在同一次事务内签发迭代体。参考执行用同一代码表登记具名工作体和循环工作体，循环回边传入实际的新状态。JVM 直接按受检循环边生成代码。 [归档重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallReplayTest.kt) · [参考执行](../../src/reference/src/test/kotlin/lymc/reference/EffectProgramReferenceTest.kt)

普通效果 `for` 和 `while` 共用上述迭代区域。前端按普通调用规则取得遍历视图，保存初始游标，并在循环体入口安排一次 `next(cursor)` 调用和对实际回复的匹配。自然耗尽走循环出口，交付分支把实际后继游标放进循环状态。正常落尾和 `continue` 都使用该游标，`break`、`return`、异常及 `finally` 使用既有控制边。当前普通遍历支持第零层闭合数据的游标、元素和位置，以及变量、通配符和二元组解构。Prelude 的 `Iterator` 通过记录的函数字段取项，`EffectTraversalView` 通过选中的扩展方法取得 `SpecifiedPull`。两者沿用通用调用和擦除。 [源码规则](../language-reference/07-expressions-statements.md#79-有限-for-与解构) · [类型化遍历](../stdlib/checked-for.md)

参考执行按受检机器复用 `resolveBody` 的依赖签名。每次调用仍从当时的注册表核对实际句柄的边界和签名，并用实际实参构造工作体。恢复续体时复用已受检的函数和回复类型，遇到新类型关系时核对实际回复。运行证书共享步进规则的固定参数和相邻前缀的长度项，由独立的 kernel 核验完整证明及其入口、退出和最终状态。 [调用求值](../../src/semantics/src/main/kotlin/lymc/installation/ComputationMachine.kt) · [运行证书](../../src/semantics/src/main/kotlin/lymc/installation/ComputationExecution.kt)

度量循环和无度量循环的 `#nothrow` 共用程序点及正常续体的证明组合。无度量循环的回边使用实际迭代回复，登记证据由运行时签发的句柄及代码选择确定。Prelude 对已完成执行的有限前缀逐步核验退出允许性，循环可以继续执行。跨库的证书可在移走源码后重放。无度量循环的 `#pure`、权限及后件仍需接入递归前缀规则。 [有限前缀证明](../../prelude/lym/program/semantics/callable/RecursiveLoopNormal.lymx) · [正常退出归档重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectNoThrowTest.kt)

### 运行位置的类型索引

SIR 保留普通表达式里使用的泛型索引。安装器核对它和 Core 中的实际绑定，并保留使用位置。参考认证和 JVM 导出在准备入口时共用来源检查，沿实际调用定位需要数据的索引。已知的封闭值可以归约成常量。随输入变化的值可以使用调用方已取得的普通参数、局部值或受检记录字段。复用值若已作为普通实参传给被调方，MIR 直接使用该实参槽。若函数已接收构造规则经核验的 `Array<A, n>`，运行中的 `n` 也可直接投影其长度。被调方能通过自己的数组实参取得长度时，调用方无需再传一份长度值。擦除核验对照常量、实参槽及数组接收者。[运行值来源检查](../../src/semantics/src/main/kotlin/lymc/installation/IndexValueSources.kt) · [MIR 核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedMir.kt)

调用的泛型索引和普通实参若绑定到同一个受检 Core 表达式，非重入的被调方可以从已求值的普通实参槽取得索引。例如 `pick<Nat.Succ(x)>(Nat.Succ(x))` 只构造一次后继，索引读取同一个实参。换成同类型的 `x` 后，缺少 `Nat.Succ(x)` 的运行来源，入口准备会拒绝。将候选 MIR 中的同类型实参槽互换也会被独立核验拒绝。 [调用对应](../../src/semantics/src/main/kotlin/lymc/installation/ProgramCorrespondence.kt) · [MIR 核验用例](../../src/compiler/src/test/kotlin/lymc/translation/validation/CheckedMirTest.kt)

返回 `n` 的定义可以在逻辑中使用。准备只有 `Index<n>` 的通用入口时，参考执行和 JVM 导出共用来源检查，都在 `n` 的运行使用处给出诊断。参考执行和 JVM 后端的回归均使用发行版 Prelude。读取同一个布尔数组的两个合法位置得到 `true`、`false`。两个位置都为 0、经普通实参给通用函数提供上界时，分别得到 1、2。参考结果逐项核验证书，JVM 结果来自实际生成和加载的应用 JAR。 [入口准备测试](../../src/toolchain/src/test/kotlin/lymc/cli/check/LogicCheckTest.kt) · [参考执行测试](../../src/reference/src/test/kotlin/lymc/reference/IndexedReferenceTest.kt) · [JVM 后端测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmArrayReadValidationTest.kt)

特化时已知上界的两次调用也得到 1 和 2。通过局部值传入上界 7 和 11，独立启动的 JVM 产物分别返回 7 和 11。通过依赖记录取得数组并传给通用函数时，参考证书得到长度 2，MIR 从实际数组投影长度并向后传递。后继分支绑定的自然数前驱也可作为另一次调用的运行索引。 [跨模块下标项目](../../examples/safe-indexing/lym.project)

### 导出并运行纯函数

在仓库根目录执行 `./gradlew :toolchain:installJvmDist :runtime-jvm:installDist`。`lymc` 从源码选择公开的普通函数，申请受检执行入口并核验擦除和 JVM 降低。`--jar`、`--classes`、`--emit-kotlin` 和 `--link-input` 共用同一入口规则。命令行入口接受零参数或一个 `List<String>`。返回值支持标量、不可变记录、不可变数组和受支持的直接自递归归纳值。数组结果按下标顺序显示。定型或调用需要显式证明时，可用 Lym 源码包装函数提供类型与证据。

将以下两行保存为 `Seven.lym`。

```lym
import lym.core.*
public fun seven(): Nat #total #ensures { result == 7 } = 7
```

```sh
src/toolchain/build/install/lymc/bin/lymc --main seven --jar seven.jar Seven.lym
src/runtime-jvm/build/install/lym/bin/lym seven.jar
```

JAR 复用运行器的入口格式。导出的 Kotlin、类目录和 JAR 随附许可证。对列表入口，`lym app.jar -- 12 "" --flag` 传入 `["12", "", "--flag"]`，省略实参时传入 `[]`。无参入口会拒绝多余实参。进程内调用通过 `publish-jvm` 发布的类型化库入口传入实际 JVM 值并接收结果。上述编译器和运行器各有独立的安装目录。只做逻辑检查时可使用 `:toolchain:installDist`。 [应用导出](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/application/GeneratedJvmApplication.kt) · [运行器](../../src/runtime-jvm/src/main/kotlin/lymc/launcher/LymRuntime.kt)

有限多字段记录和闭合、无索引的直接自递归归纳值在同一个生成方内部使用保留类型和字段次序的不可变载体。递归字段引用当前类型的有限描述。构造按源码顺序求值，匹配只计算一次主体。结果适配器核对构造器、字段位置和自引用，再使用运行器的结构化协议编码。Prelude `Pair<Nat, Pair<Nat, Nat>>` 的测试入口在安装版重放后件，公理摘要为空，独立 JAR 返回 `(73, (73, 17))`。另一个 JAR 返回 `List<Nat>` 的 `[9, 5]`，同一入口在 256 KiB JVM 线程栈下按序输出了 100,002 个元素。[跨库泛型记录](../roadmap/v0.1.1/acceptance.md#泛型折叠的-jvm-入口)和下面的互归纳组另有独立客户回归。[结果核验](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/validation/CheckedJvmCommandLine.kt) · [结果编码](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/kotlin/KotlinResultEncoding.kt)

互归纳组的[JVM 布局](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/ir/JvmValue.kt)由[受检构造器表](../../src/compiler/src/main/kotlin/lymc/mir/VariantCases.kt)按族取得。[安装器](../../src/semantics/src/main/kotlin/lymc/installation/RuntimeDataType.kt)先根据静态参数前缀确定保留字段。表内记录实际字段次序和递归目标。递归字段只记录指向本族或另一族的边。访问另一族保留同一组类型实参，再以目标族的构造器顺序检查分支。泛型参数即使只出现在其他族中，其实际类型也须一并实例化。各成员使用自己的类名，存储和返回适配都按组核对。[跨包及三族回归](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmMutualMatchTest.kt)覆盖不同索引、类型参数擦除、直接递归和命令行结果。把跨族边换成本族边会在[布局及结果核验](../../src/backend-jvm/src/test/kotlin/lymc/backend/jvm/JvmVariantLayoutTest.kt)中失败。

### 导出含可变对象的应用

应用导出入口也可选取普通效果函数。安装器向中端提供同一工作体的受检 SIR、构造器参数与字段对应、名义字段身份。中端将分配、读写和返回按序降低为带类型的 MIR，再独立核对接收者、字段、初始化实参和返回操作数。JVM 将名义分配落实为普通对象，按已核验的布局访问可变字段。生成源码、类目录和 JAR 共用应用导出路径。当前覆盖分配、字段读写、嵌套条件分支、直接调用和精确类型的异常处理。应用与库工作体复用受检参数签名。纯函数和效果程序使用同一命令行适配器。可变字段可以保存受检对象的引用，效果入口可返回 `Unit`。独立库入口在核验时允许受支持的名义参数。 [受检入口](../../src/semantics/src/main/kotlin/lymc/installation/CheckedEffectExecutionEntry.kt) · [JVM 应用导出](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/application/GeneratedJvmApplication.kt)

纯函数和效果程序使用同一受检名义布局。`#total` 函数可接收、绑定和返回封闭类的引用，并对实际接收者读取 `val`。稳定投影沿用同一 Core getter 和 MIR 字段操作，无需堆读权限。普通 JVM 调用直接传递和返回原对象，效果调用方通过返回的引用写入后可从原引用读回更新。JVM 按源码参数顺序初始化 `val` 和 `var`，转换核验核对实际接收者和字段槽。命令行仍以可编码的数据为入口参数和结果。[受检名义布局](../../src/semantics/src/main/kotlin/lymc/installation/RuntimeNominalType.kt) · [稳定字段对应](../../src/semantics/src/main/kotlin/lymc/installation/NominalClasses.kt) · [JVM 字段与构造顺序测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

普通继承沿用同一布局。安装器在核对父构造参数后签发有序计划，注明转发的子构造参数及受检的字面量。JVM 调用实际父构造器，每一层只声明本类的字段。读取继承的 `val` 时，MIR 和 JVM 核验实际接收者、声明类和字段槽，运行时直接读取原对象。开放根类及普通非泛型派生类可随薄接口和 JVM 归档发布。 [构造计划](../../src/semantics/src/main/kotlin/lymc/installation/RuntimeNominalType.kt) · [父构造核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/NominalLayoutVerification.kt)

预期类型为非泛型祖先类时，普通表达式在原值上建立受检父视图。重载优先选择实参类型直接匹配的候选。逻辑表达式和两类程序使用同一条父视图链。效果程序先求值接收者，再以同一种 MIR 值操作传递父视图，分支沿用已有的结果槽。对应核验检查实际接收者及起止类型，JVM 以父类型传递原对象。薄接口为客户提供建立该视图所需的公开父类型。 [受检父视图](../../src/semantics/src/main/kotlin/lymc/installation/NominalClasses.kt) · [MIR 值操作](../../src/compiler/src/main/kotlin/lymc/mir/MirFunction.kt)

纯表达式和效果控制流的 JVM 核验共用 `Size`、不可变记录、数组和变体的布局规则。纯表达式从受检定义读取标量构造器，效果控制流按 Prelude 的标量约定核对 `Nat` 和 `Bool`。效果工作体的参数、返回值和名义字段都依此检查。将 `Bool` 整体改为整数载体，或颠倒 `true` 与 `false` 的构造器映射，即使候选的物理签名一致也会被拒绝。 [公共布局核验](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/ir/JvmLayoutValidation.kt) · [JVM 效果核验测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

应用的调用图从已签发入口出发，沿已核对的实际调用边纳入所达工作体，也可从逻辑归档恢复提供方。名义对象实参使用应用内共享的原生类，内部工作体编译为私有静态方法。转换核验逐条检查被调工作体、源码实参的顺序及返回值绑定的续体槽位。 [受检调用图](../../src/semantics/src/main/kotlin/lymc/installation/ModuleInstallation.kt) · [中端调用核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedEffectMir.kt) · [JVM 调用核验](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/validation/CheckedJvmEffect.kt)

普通命名调用、具名登记调用和名义分配共用词法候选的保序去重和局部遮蔽。效果区域中的 具名登记调用、全函数直调和全函数扩展重载按源码顺序求值实参。扩展调用先取得接收者。重载候选在同一个入口分别试探，选中后接入该候选的受检步骤和注册槽。某个实参抛出时，处理器取得当时的堆，后续实参及外层调用均未执行。全函数的泛型参数可由实际回复的类型推断。较后直调的声明返回类型也能约束较前空列表的类型，求值顺序保持。已求值的纯实参可沿实际槽位保留初始化项的定义等价性，供索引约束与静态前提使用。独立核验逐项检查槽位及初始化项。 [混合实参与重载定型](../../src/frontend/src/test/kotlin/lymc/elab/NamedCallElaborationTest.kt) · [空列表推断与求值顺序](../../src/frontend/src/test/kotlin/lymc/elab/AggregateLiteralElaborationTest.kt) · [局部值核验](../../src/semantics/src/test/kotlin/lymc/installation/EffectBranchCorrespondenceTest.kt)

具名效果调用和绑定方法调用在选定目标后共用有序实参的定型、调用失败时的局部状态和实际回复绑定。Core 对应核验分别确认具名登记能力或绑定点签发的句柄，再用同一规则核对实参包、正常回复和异常续体。证明器从同一种调用程序点取得实际目标与实参。MIR 降低与独立核验各自为两种目标共用操作数、异常边和回复槽规则。源工件和 MIR 中的同型实参换位都可独立拒绝。 [调用对应核验](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt) · [无源码重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallReplayTest.kt) · [运行与变异核验](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

效果区域可先从全函数工厂或效果工厂取得普通闭包，再按顺序求值应用实参。效果工厂沿实际正常返回边交付该闭包，条件和处理器会合也使用同样的函数值表示。语义对应核验检查 Core 应用所引用的函数槽、实际实参和回复类型，中端从同一份受检函数签名取得保留实参，JVM 复用已有的函数值调用与闭包 ABI。同一工作体中的两个同型闭包保留各自的捕获，MIR 和 JVM 独立拒绝将调用改到另一闭包槽。 [工厂与效果实参的顺序](../../src/frontend/src/test/kotlin/lymc/elab/NamedCallElaborationTest.kt) · [会合值核验](../../src/compiler/src/test/kotlin/lymc/translation/validation/CheckedEffectConstructionTest.kt) · [闭包调用与变异核验](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

效果区域中的普通运算符沿用具名全函数调用的实参检查与顺序求值。重载试探保存各候选的步骤，只提交选中候选的步骤和登记槽。已知的操作数回复类型可以约束相邻数字字面量，实际调用仍使用该次求值取得的回复。短路连接继续按选中的控制边求值。 [运算符定型回归](../../src/frontend/src/test/kotlin/lymc/elab/OperatorElaborationTest.kt)

效果体的初始化式和调用实参支持独立值块。块尾交出本次实际值，退出时恢复外层词法绑定和证明事实，已求值的回复槽继续供后继使用。独立值块可读外层局部变量，只能改写本次值块求值中声明的局部变量。分支、异常处理、清理和循环继承所在执行区域的写入范围，内部另起的独立值块有自己的范围。堆更新沿用请求规则，异常沿当前处理器传播。 [块作用域和求值顺序](../../src/frontend/src/test/kotlin/lymc/elab/ValueBlockElaborationTest.kt) · [局部状态规则](../language-reference/09-state-heap-snapshots.md#局部绑定与显式堆)

值块中的直接 `throw` 沿现有异常边传递实际载荷，保留抛出前已发生的读写。后续源码在临时的定型上下文中完成实参检查与重载选择。只把到达抛出点的程序前缀和实际用到的登记写入受检程序。 [抛出与重载回归](../../src/frontend/src/test/kotlin/lymc/elab/AbruptArgumentElaborationTest.kt) · [异常传播回归](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

条件两臂都抛出时，SIR 用终结选择记录实际守卫和两臂的退出。MIR 和 JVM 沿两臂各自的异常边进入外层处理器。Core 消去式取所在区域的结果类型，因此没有类型标注的 `try` 可以从正常恢复的 `catch` 推断结果。归档重放仍逐臂核对实际抛出的载荷。 [条件定型](../../src/frontend/src/test/kotlin/lymc/elab/TerminalConditionalElaborationTest.kt) · [去源码重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectExceptionReplayTest.kt)

`try` 的保护体和处理器都抛出时，SIR 记录终结处理器，Core 使用外层计算的结果类型。内层处理器仍绑定保护体抛出的实际对象，其再次抛出沿外层异常边传播。编译转换逐项核对这些边，正常恢复的外层仍可交付实际结果。 [处理器定型](../../src/frontend/src/test/kotlin/lymc/elab/AbruptArgumentElaborationTest.kt) · [JVM 异常传播回归](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

Prelude 的 `continueAfterCleanupWith` 用实际出口选择清理计算，从该出口的后态开始执行，再把原出口和清理回复交给恢复续体。`withCleanup` 使用固定清理，随后恢复原载荷。完成反演从任意外层 `Runs` 取出实际保护体与清理子轨迹，支持组合出口后件和不抛错证明。已知请求条件的程序还可组合保护体、清理和续体各自的条件，用于检查每个可达请求前缀。 [完成定理](../../prelude/lym/program/semantics/CallOutcomeExecution.lymx) · [请求条件](../../prelude/lym/program/semantics/RequestFrames.lymx)

源码 `try … finally` 和带单一精确 `catch` 的 `try … catch … finally` 通过 `continueAfterCleanupWith` 把实际出口交给同一清理续体。权限、正常退出与字段后件从受检程序点进入该续体。受检区域区分普通完成与函数级 `return`，Core 复用循环已使用的两分支载荷类型，运行层用同一张捕获表绑定端口、已求值的载荷和恢复目的地。清理正常完成后，返回交给下一层清理或函数出口。清理自己的返回或异常覆盖保存的出口。宿主容量错误遵循宿主失败路径。 [清理对应核验](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt) · [JVM 退出测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

源码 `break` 和 `continue` 可穿过一层或多层 `finally`。定型、对应核验及中端共用 SIR 的区域退出分析。清理捕获记录退出目的地及恢复投影，零槽时仍保留捕获并使用空投影。中间清理沿实际出口传递完成后的局部值，清理自身的跳转可以替换待恢复的出口。回到循环头时，Core 对应核验检查最后一次清理正常完成的投影及适用的下降证据。MIR 与 JVM 沿用普通返回与异常的清理捕获表，以及同一个循环出口和回边表示。零槽用例在 JVM 上观测到 `break` 检查守卫一次、`continue` 检查两次，两条路径均执行一次清理。交换捕获目的块会被独立核验拒绝。 [清理对应核验](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt) · [源码编译与状态投影回归](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt) · [去源码归档重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectExceptionReplayTest.kt)

当前下降证明在最后一次清理的正常完成点签发。该点须有能应用于完成状态的证明事实。若下降仅由保存的出口与局部值之间的关系推出，前端仍可能因会合处缺少这项关系而拒绝恢复。清理中以 `break`、`return` 或异常覆盖原出口的分支可以直接结束。

带 `#decreases` 的 `while` 可以从迭代中返回整个函数。回边仍携带实际迭代状态和下降证据。离开循环时，Core 区分交给后续语句的状态与交给函数出口的已求值载荷。只有普通循环出口解包局部状态并进入循环后的代码。MIR 和 JVM 检查并沿用现有循环边与清理端口。 [实现中的循环出口核验](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt) · [测度循环与清理回归](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

每个可变局部声明有自己的编译期身份。同一个初始 SSA 值可以用于多个声明，局部遮蔽只改变名字解析。条件分支的普通边按声明顺序传递表达式结果和在该会合发生变化的局部值。Core 的打包与独立解包核验复用循环的机制。MIR 把这些值交给同一组块参数，JVM 在赋值前求出整条边的实参。函数级返回沿自身目的地离开，后续语句仅从普通边取得状态。 [分支定型](../../src/frontend/src/main/kotlin/lymc/elab/EffectProgramElaboration.kt) · [运行层状态会合](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

普通完成、函数返回和异常边把实际局部值交给 `finally`。直接抛出使用抛出点的局部值。调用失败使用实参求值完成后的调用方局部值，从被调方留下的堆和登记表开始清理。Core 在清理区域的出口携带这些值，工作体的公开异常类型保持原样。清理正常完成时恢复保存的结果或异常，并沿实际恢复边逐槽传递清理后的局部值。普通续体沿用确实未变的局部绑定，保留其已有的定义等价性与循环下降证据。 [清理对应核验](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt) · [工件重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectExceptionReplayTest.kt)

普通 `catch` 也沿异常边接收实际局部值，并把原异常绑定为异常参数。同名异常参数只遮蔽外层名字，外层变量随边保留其声明身份和实际值。保护体和处理器的正常边使用相同的结果和局部值布局，后续代码读取实际到达该会合的值。终端处理器直接沿实际退出边离开。证明和归档重放共用对应核验签发的解包顺序与续体。 [恢复与会合](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt) · [状态归档](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectExceptionReplayTest.kt)

MIR 与 JVM 目标复用带参数的控制边。捕获入口的首个块参数绑定原异常，余下参数接收该边的局部值。调用失败边只能读取调用回复产生前已定义的局部值，清理完成后的异常恢复只能从完成端口选择局部槽位。JVM 核对边和槽位后生成同一异常类型的捕获，清理正常完成时仍抛出原异常。 [MIR 类型检查](../../src/compiler/src/main/kotlin/lymc/mir/MirEffectProgram.kt) · [JVM 定向回归](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

证明器共用对应核验签发的保护体、清理体和恢复续体。`#nothrow` 组合实际退出，联结时使用到达清理入口前的登记增长。`#reads/#modifies` 约束所有请求前缀，包括抛出或发散之前的请求。清理使用同一份冻结权限，从实际后堆执行。若清理需要保护体留下的堆观察，还须证明观察在保护体各出口上保持。字段 `#ensures` 使用清理后的观测。联结的字段后件和已签发的 `#nothrow` 证据都绑定同一次实际调用，核验器据此排除该调用的失败出口。 [联结不抛错](../../prelude/lym/program/semantics/callable/LinkedNormalExits.lymx) · [清理权限](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt) · [字段后件](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectFieldPostTest.kt)

同一个混合应用可在一张调用图中链接独立发布的纯函数和效果工作体。纯入口和混合入口共用库回执核验，已安装的逻辑库身份与本次调用的受检物理签名均须匹配。移走提供方源码后，受检循环仍调用两个独立 JAR 中的实际静态方法。 [库绑定](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/application/GeneratedJvmLibrary.kt) · [混合应用](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

应用和库从 `CheckedModule` 一次选定公开工作体。归档重放后仍使用该声明的实际身份与签名。纯入口、效果入口与混合程序共用 MIR 和 JVM 的函数表、基本块和链接裁剪。裁剪保留实际调用的原索引，多个受检索引可以指向同一已核验的库方法。纯表达式体降低为入口块的显式返回，即使结果为 `Unit` 也保留求值。MIR 用 `Local` 表达词法绑定，用 `BlockLocal` 表达块参数或指令定义的槽位。核验器按受检来源检查调用约定、返回表达式和实际控制边。Kotlin 方法共用生成入口，单块表达式保留原有的源码写法及尾递归处理。两类应用入口共用宿主实参和结果编码核验，可用同一个 `--main` 导出。 [中端函数表](../../src/compiler/src/main/kotlin/lymc/mir/MirFunction.kt) · [目标函数表](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/ir/JvmProgram.kt) · [入口适配核验](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/validation/CheckedJvmCommandLine.kt)

安装器保存对应检查签发的直接调用目标及其顺序，参考部署和中端共同读取这份记录。执行入口先固定成员槽，再按实际调用边查找同一成员。MIR 的结构核验允许从入口可达的自调用及互调用，拒绝游离成员和类型不匹配的调用。 [受检调用图](../../src/semantics/src/main/kotlin/lymc/installation/CheckedEffectExecutionEntry.kt) · [MIR 正反例](../../src/compiler/src/test/kotlin/lymc/mir/MirEffectProgramTest.kt)

Prelude 引导资源包含 `RecursiveGroup`。一次原子请求登记两个异签名同伴，现有 `callRegistered` 按原成员的代码身份使用实际发出的句柄。参考执行从非空登记表启动，经过两成员互调再调用已有工作体，返回 `37`。这次运行证书的公理摘要为空，替换登记槽位会在代码绑定处被拒绝。普通源码递归组的整组定型、签发与归档重放仍待接入。 [同伴登记](../../prelude/lym/program/linking/RecursiveGroup.lymx) · [同一受检调用接口](../../prelude/lym/program/linking/RegisteredName.lymx) · [实际执行](../../src/reference/src/test/kotlin/lymc/reference/LinkedComputationReferenceTest.kt)

效果体也可直接调用已安装的全函数。Core 计算先完成此次纯求值，再把实际结果交给后续字段访问、条件或返回。纯入口与混合入口都使用 `MirValue.Call` 从同一张可执行函数表引用实际特化，JVM 沿用同一值降低和对应核验。效果块可绑定回复，也可严格求值并擦除 `Unit` 回复槽，保留这次调用及其宿主容量检查。登记调用使用能记录实际异常后继的指令。独立核验逐点核对 SIR 选中的声明、保留实参和回复，拒绝互换同签名目标。 [受检纯调用](../../src/semantics/src/main/kotlin/lymc/installation/CheckedEffectExecutionEntry.kt) · [运行与拒绝证据](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

纯函数和效果体共用构造器的 MIR 降低规则。经安装核验的原生数组在两种函数体内都使用空数组与头尾构造节点，长度索引按其已核验的布局擦除。独立的构造核验共用布局和构造身份检查，并逐项与各自的实际源槽位比较。同类型的头部值互换会被拒绝。 [构造降低](../../src/compiler/src/main/kotlin/lymc/erasure/LowerConstruction.kt) · [定向核验](../../src/compiler/src/test/kotlin/lymc/translation/validation/CheckedArrayReadTest.kt)

效果体内的普通值初始化、局部赋值和纯调用共用受检值求值入口。语义对应核验将实际求值项及结果槽与 Core 计算的续体对应。擦除和 JVM 核验据此保留值与局部绑定的顺序。即使后续未读初始化结果，实际执行的初始化仍须进行相应的宿主容量检查。 [归档重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallReplayTest.kt) · [JVM 绑定核验](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

普通源码的 `while #decreases` 可用多个有类型的局部值贯穿迭代，实际回边须取得严格下降证据。Prelude 的 `measuredComputation` 按 Core 计算语义组合真实的条件、请求、调用和退出。运行层以有序的循环边传递值，JVM 将其生成为直接循环，并在更新任何状态槽前先求值整条边的实参。正常 `break` 携带当前状态，异常处理器从抛出后的堆继续。 [跨库示例](../../tests/fixtures/program-contracts/measured-linked-loop/client/client/Main.lym) · [循环 Core 定义](../../prelude/lym/program/loop/MeasuredComputation.lymx)

循环边可以传递具有受检布局的闭合名义引用。引用重绑定及字段写入保留原对象身份，实例实参不同的同类对象仍有各自的受检槽位。中端独立核验所传对象的来源和顺序，JVM 独立核验实际引用槽及控制边。 [运行与拒绝证据](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

有登记调用和无登记前提的度量循环共享同一条正常退出归纳规则，均按受检的条件、迭代和真实退出组合 `#nothrow`。登记调用消费被调方证书；无登记前提的证明可用于任意满足其入口条件的机器。 [正常退出归档重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectNoThrowTest.kt)

循环的 `#reads/#modifies` 按入口冻结的范围逐轮约束实际请求和被调方。若权限写作 `head.next.value`，可在入环前通过受检读取保存选中的对象，并将该引用传给每轮的调用。迭代中改连后把另一个对象交给被调方，即使退出前恢复字段，权限核验也会拒绝。分配等请求先核验当次权限，再以实际回复继续证明。

链接循环的写范围能证明排除被观察对象时，权限证明从实际正常返回的堆恢复入口观察。每轮及出环后都可重新读取选择器。无源码的只读跨库用例重放了这一保持证明。写同一对象的不同字段仍需证明实际存储分离。改变携带的引用或索引仍需沿实际回边证明它满足冻结范围，依赖堆的循环后件和异常处理器也需要各自的退出证据。 [循环权限与重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt)

权限证明把纯求值前的堆事实传给采用实际返回值的续体，普通和链接工作体共用同一条机器引理。跨调用的 `#nothrow` 也可在纯求值之后使用被调方的已签发证明。独立 JVM 库可保留提供方的私有纯方法，客户端仍调用已核对的提供方方法。链接到使用容量检查的提供方时，启动器共享宿主容量异常。 [权限引理](../../prelude/lym/program/semantics/RequestFrames.lymx#L46) · [权限与重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt) · [独立 JVM 库](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt)

安装版按依赖重放了 `linkedWorkerDoneBindAccess` 及其证明闭包，共 68 个证书，其中包括共享的 `requestSafeDoneBind`。公理和不透明接口假设列表均为空。 [链接权限证明](../../prelude/lym/program/semantics/callable/LinkedWorkerAccess.lymx#L64)

移走提供方源码后，回归用例从提供方构建快照恢复两个公开函数及实际调用的私有工作体。参考执行核对了三次真实写入及所选对象，证书的公理摘要为空。同一客户端导出的独立 JVM 应用保留了应用内的静态调用，返回值与参考执行一致。两级转换核验分别拒绝了同签名调用目标、同类对象实参及同类型调用回复的替换。

具有主构造器存储、无继承和成员方法的最终泛型类可以签发类型和布局模板。类型参数与依赖索引按源码顺序进入同一 Core 作用域。安装器分别生成引用、稳定元数据和可变存储的参数化记录，用字段类型的宇宙上界核验对象描述、读写镜头及字段分离证明。归档保存类的参数域与层级，导入时重新核验该模板。安装版移走 `Buffer<A, n>` 提供方后，分别重放了 `Buffer<Nat, 2>` 和 `Buffer<Type, 3>` 的恒等定理，并在试图把长度 2 的实例当成长度 3 时拒绝。 [名义布局安装](../../src/semantics/src/main/kotlin/lymc/installation/NominalClasses.kt) · [归档回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/ModuleReplayCacheTest.kt)

主构造的 `private var` 和 `private val` 参与实际布局和初始化，字段可见性随类配方保存在归档中。同包普通函数直接访问私有可变字段时，前端和归档安装器均按该字段的声明归属拒绝。派生类继承稳定元数据时只取得可继承字段的投影。 [字段可见性](../../src/semantics/src/main/kotlin/lymc/installation/NominalClasses.kt)

闭合类的普通非虚方法与类布局在同一源码声明事务中签发，开放类和派生类也可声明这类方法。查找沿受检父类链选中实际声明，调用沿用声明类的签名和契约。声明类在使用点可见时，继承调用把已求值的接收者通过同一父视图传入，绑定的效果方法保存该接收者。安装器仅在检查所属类的方法体时允许访问私有字段。归档和薄接口恢复核对方法归属和继承名称冲突。通过公开契约表达私有存储的访问范围仍待接入。 [联合安装](../../src/semantics/src/main/kotlin/lymc/installation/ModuleInstallation.kt) · [源码与重放测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalEffectProgramTest.kt)

最终类的第零层类型参数可用于非虚效果方法。定型从实际接收者推断属主参数，安装器按实际作用域核对方法的接收者及可变字段。提供方可在方法内读写本类私有字段。公开构造存储的类可以经薄接口独立发布，客户对不同实际类型调用同一个 JVM 入口，保留原接收者及其别名。 [私有字段定向检查](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalEffectProgramTest.kt) · [JVM 独立链接检查](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt)

无父类且主构造存储均为私有可变字段的最终类，已可单独签发公开构造入口，覆盖具体类及具有第零层类型形参的泛型类。提供方在构造工作体的实际作用域内分配。薄接口恢复类的引用类型和公开调用，客户的待链接工件只引用该类，实际类由链接器从提供方装入。定向用例从同一份客户工件链接两份兼容实现，并检查原对象的别名和私有字段的访问边界。 [逻辑接口复验](../../src/toolchain/src/test/kotlin/lymc/toolchain/ThinLibraryInterfaceTest.kt) · [JVM 重链接复验](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt)

公开的效果签名也可保留 `n: Size` 这类擦除值索引。定型从受检数组类型推断索引，也可以显式传入索引或从调用方的擦除形参转发。对应核验保留每次调用及名义实例的实际索引。移走提供方源码后，客户用同一组 JVM 入口操作 `Buffer<Bool,1>` 和 `Buffer<Token,2>`，其中 `Token` 由客户声明。构造及快照传递原数组引用，长度来自实际数组。一次索引替换保持原生数组组件类型，并让所有别名看到新数组，替换前的不可变快照保持原值。 [调用定型复验](../../src/toolchain/src/test/kotlin/lymc/toolchain/IndexedEffectProgramTest.kt) · [JVM 独立链接复验](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt)

具体、非泛型的公开 `#nothrow` 效果方法可声明和覆写虚槽。当前签发接受独立于接收者的形参、结果及普通实参上的前提。覆写按原槽的参数顺序接收证据，具名与绑定调用按普通规则使用已有证据，或在实参求值后使用根槽签发的运行判定。薄接口保留原槽身份和最近的父声明，默认和覆盖工作体留在定义方。工作体分配带虚槽的对象时，`#reads` 和 `#modifies` 沿实际分配与登记回复检查后续堆请求。登记需要本次工厂选择的证据。依赖入口堆的前提、开放虚调用的正常退出，以及虚调用的权限与后置条件组合仍待接入。 [虚槽签发](../../src/semantics/src/main/kotlin/lymc/installation/ModuleInstallation.kt) · [薄接口复验](../../src/toolchain/src/test/kotlin/lymc/toolchain/ThinLibraryInterfaceTest.kt)

最终泛型类的全函数成员可以随类模板联合签发。接收者的类实参由调用定型求解，显式方法实参应用于方法自己的形参。安装器在完整泛型上下文中核对接收者应用原类的层级和形参。独立归档可重放这类方法的纯程序体和逻辑调用，并按公开透明性在证明中归约。名义接收者的纯运行布局仍待接入。 [泛型成员重放用例](../../src/toolchain/src/test/kotlin/lymc/toolchain/LogicLibraryTest.kt)

名义模板的应用在调用者的 Core 上下文中核验，替换域里的层级、类型和索引后保留对象体的存储层级。源码效果工作体和 JVM 执行分别核对 `Type 0` 堆实例的准入。开放实例的运行布局依据受检静态形参和声明的共享存储。 [模板实例化](../../src/semantics/src/main/kotlin/lymc/installation/NominalClasses.kt) · [上下文核验](../../src/semantics/src/test/kotlin/lymc/installation/NominalInstanceTest.kt)

闭合显式实例已接入 `Type 0` 堆的分配及字段读写。分配的 SIR 保存完整类类型，对应检查核对实际对象描述、初始化内容和分配回复绑定。字段身份仍来自声明，地址投影与字段类型从当前接收者实际类型实例化。字段权限、后件和跨调用契约使用同一解析。定向参考执行在一个工作体中分配 `Box<Nat, 2>` 和 `Box<Bool, 3>`，核对不同的描述及对象地址，执行读写后取得 `(37, true)`，完成证书的公理摘要为空。无源码重放拒绝仅改第一个分配类型索引的候选。 [对应核验](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt) · [归档与契约](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalEffectProgramTest.kt) · [参考执行](../../src/reference/src/test/kotlin/lymc/reference/EffectProgramReferenceTest.kt)

受检执行图为定义等价的闭合类类型分配同一布局标识，字段请求保留对应检查取得的接收者类型。MIR 用这些标识核对分配、读写、引用字段和内部调用的对应关系。JVM 独立核对布局槽和字段槽。两种 `Box` 实例用各自的自然数和布尔字段布局。对字段表示相同的 `Stamp<0>` 和 `Stamp<1>`，替换分配或读写布局槽仍会被核验拒绝。图内实例标识仅用于此次编译。 [受检实例](../../src/semantics/src/main/kotlin/lymc/installation/CheckedEffectExecutionEntry.kt) · [MIR 对应](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedEffectMir.kt) · [JVM 定向核验](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

主构造器存储独立于类实参的泛型类可以使用定义方发布的共享 JVM 载体。MIR 和目标核验分别核对声明的存储条件及实际的布局槽。共享类以声明身份命名，对该声明的各个实例逐一核对类字节，确保字段顺序、物理类型与类身份一致。移走提供方源码后，客户端可以传入 `Stamp<0>` 与 `Stamp<1>`，二者的独立受检签名继续约束调用。 [共享布局](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/abi/JvmNominalAbi.kt) · [独立链接测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt)

当可变字段直接使用类的类型形参时，受检模板记录字段对应的形参位置。共享 JVM 类用 `Object` 存储此槽，在类、字段和构造器的泛型签名中保留形参。调用和字段读写依据受检实例使用具体类型，装箱与拆箱由生成的宿主代码完成。发布和链接核对公开方法的实际泛型签名以及共享类字节。独立库可接收同一 `Box` 声明的自然数和布尔实例，并在原对象上执行。字段是依赖形参的复合类型时，仍需独立可共享的开放布局。 [直接形参布局](../../src/semantics/src/main/kotlin/lymc/installation/RuntimeNominalType.kt) · [独立链接测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt)

访问 `head.next.value` 时，前端先发出对 `head.next` 的读取，随后用该次真实回复作为 `value` 的接收者。构造器和调用实参中的字段读取按从左到右执行，赋值先选择目标接收者，再求值右侧。受检布局递归保留引用字段所指的名义类。JVM 把同一个对象引用存入字段并在读取时交给续体。 [效果定型](../../src/frontend/src/main/kotlin/lymc/elab/EffectProgramElaboration.kt) · [字段对应核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedEffectMir.kt)

在未声明访问范围的双包运行探针中，移走提供方源码后，回归用例从提供方构建快照恢复 `child` 和 `peek`，再导出独立 JAR。未改指针时参考执行和 JVM 均返回 `(9, (9, 5))`，改指针后均返回 `(9, (3, 9))`。参考轨迹核对了选中的写入位置，公理摘要为空。替换为另一个同类型引用的候选被两级转换核验拒绝。

直接工作体的访问证明也沿受检程序点和分支推进。对用户定义的归纳类型执行 `when` 时，证明进入对应核验签发的构造器分支，并逐条检查实际读写。把其中一支的写入换到同对象的另一个同型字段，仍在权限处拒绝。 [直接访问证明](../../src/semantics/src/main/kotlin/lymc/installation/FrozenFieldAccess.kt) · [源码回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt)

独立工作体的嵌套名义字段范围可签发和重放。`#modifies {head.next.value}` 的前缀证明以同一入口堆上的 `head.next` 观察为前提，固定最后一段的接收者。工作体实际执行的每次读取都须有读权限。实际读步骤保持当前堆，读到已观察的字段时，唯一回复就是观察得到的值。名义写入的许可使用入口冻结的范围，实际写步骤建立续体所在堆上的新字段事实。其他旧事实需要独立的保持证据。改指针后，仍可写在入口保存的对象。若写回原引用，也可重新读取该字段后写入。通过改写后的指针写入未获准的对象时，在实际写请求的权限处拒绝。无源码重放按路径中每段的受检字段身份重建命题。 [名义字段读回](../../prelude/lym/program/semantics/NominalFieldReadBack.lymx) · [请求前缀和实际回复](../../prelude/lym/program/semantics/ProgramLogic.lymx) · [定向重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt)

`entryEveryInstallLinkedName` 把真实登记回复包装成续体接收的名字。该次登记结果及后续登记表的增长约束名字所选中的工作体。`linkedWorkerInvokeBindAccess` 用实际选中的工作体和实参组合访问契约。它要求当前堆满足被调方的观察前提，分别核验读写范围包含于调用方入口冻结的范围。被调方实际返回时，证明向正常续体提供当时的堆和登记表增长见证。异常沿原调用栈展开。 [具名登记前缀](../../prelude/lym/program/linking/RegisteredName.lymx) · [选体与权限组合](../../prelude/lym/program/semantics/callable/LinkedWorkerAccess.lymx)

源码检查器依照被调方已签发的契约，为该次具名调用建立证明前提。权限证明以实际实参和调用时的字段事实实例化这个前提。若 `head.next` 已改为另一引用，被调方的冻结范围按改写后的堆计算，调用方的许可仍按自身入口堆计算。续体只使用实际返回值，后堆字段事实需要另有证据。正常退出证明同样使用具名调用的已签发契约，约束已完成运行的出口。调用方按直接目标形成证明前提，被调方工作体的捕获由链接器兑现。归档重放重新核验原命题与证明。 [权限证明](../../src/semantics/src/main/kotlin/lymc/installation/LinkedFieldAccess.kt) · [正常退出证明](../../src/semantics/src/main/kotlin/lymc/installation/LinkedNormalExitProof.kt)

链接器用实际代码表和登记回复构造具名调用的证明。每个登记行沿自身捕获的句柄取得下游调用证明，再用该行已签发的契约和选体证明兑现它自己的前提。较早的登记选择可以沿实际登记表增长用于较晚的状态。入口权限证书覆盖从第一次登记开始的可达请求前缀，保留冻结字段在入场堆上的观察前提。无访问范围而声明了跨调用 `#nothrow` 的入口，其有访问范围的登记行也在同一链接作用域核验。 [链接证书](../../src/semantics/src/main/kotlin/lymc/installation/EffectLinkContracts.kt) · [登记行契约](../../src/semantics/src/main/kotlin/lymc/installation/EffectRegisteredContracts.kt)

直接工作体的已签发访问权限和 `#nothrow` 也可生成入口链接证书。没有登记步骤时，证明从实际入场状态读取登记表，并保留对入场堆的字段前提。只在 `try` 保护体中调用工作体时，入口先按实际顺序完成登记，再用保护体和处理器共同证明正常出口。 [权限链接用例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt) · [正常出口链接用例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectNoThrowTest.kt)

冻结的双包 `main → parent → child` 用例从构建快照恢复提供方。参考轨迹覆盖两次登记、两层调用及唯一一次字段写入，返回 `[9, 5]`，实际完成证书的公理摘要为空。移走提供方源码后，安装版导出应用 JAR，由独立运行器取得 `[9, 5]` 和只改返回顺序后的 `[5, 9]`。客户改序的跨进程检查恢复了 `<prelude>` 与 `model`，只重建和发布 `client`。先改写 `head.next` 的变体在冷查和恢复时均因子调用写范围越界被拒。提供方增加一次获准读取后，已保存的客户证书可用更新后的构建快照重放。以更新后的快照生成的 JVM 工作体保留两次读取，运行仍返回 `[9, 5]`。 [参考轨迹](../../src/reference/src/test/kotlin/lymc/reference/EffectProgramReferenceTest.kt) · [快照重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt)

定向复验用空缓存检查原样双包，再在新进程只交换客户返回顺序。按定型尝试、生成契约条件、缓存发布的顺序，提供方冷查记录为 `(3, 2, 1)`，恢复时为 `(0, 0, 0)`，客户改序时为 `(2, 3, 1)`。只交付逻辑归档和独立发布的 JVM 库时，改序的客户仍取得 `[5, 9]`。恢复原客户后，链接额外读取一次的修订提供方取得 `[9, 5]`，字节码核对了实际静态调用和提供方保留的两次读取。

`Unit` 调用保留执行顺序和异常边，正常回复在 MIR 中不分配值槽。JVM 将工作体编译为 `void` 方法，命令行适配在调用完成后输出 `unit`，结构化宿主结果使用既有的无载荷 `UNIT` 格式。安装版对照了两层调用的写入顺序，并核对返回类型为 `Unit` 的工作体抛出异常时仍进入原处理器。删除调用或伪造回复槽的候选均被拒绝。 [MIR 调用核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedEffectMir.kt) · [JVM 调用核验](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/validation/CheckedJvmEffect.kt)

返回 `Unit` 的普通闭包应用也保留为执行指令。JVM 使用同一个 `Invoke` 表达实际调用，闭包 ABI 的 `invoke` 描述符以 `V` 表示无载荷结果。定向用例在效果工作体中丢弃该回复，JVM 仍执行闭包内的 `Size` 容量检查。独立核验拒绝省略应用、换用同型闭包或伪造回复槽。 [MIR 无回复核验](../../src/compiler/src/test/kotlin/lymc/translation/validation/CheckedEffectConstructionTest.kt) · [JVM 容量检查](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

局部绑定 `val f = cell.put` 在受检计算中按本次求值的接收者登记实例，绑定结果就是此次登记返回的句柄。可在局部复制该值，调用核验沿实际词法槽追到原绑定点。绑定调用和直调共用前提建立与擦除规则。接收者依赖的前提代入实际捕获对象，证据只传给 Core 工作体。MIR 保留句柄和实际接收者的对应。句柄限于局部复制和调用，JVM 使用捕获的对象引用及同一函数表中的目标生成调用，保留实际回复和异常边。当前绑定目标须是没有登记依赖的最终实例方法。 [接收者、句柄及异常边替换核验](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

局部绑定的 `#nothrow` 沿用具名调用的正常退出证明。登记组合引理把实际回复、登记后的注册表及工作体选择证明交给续体。注册表继续增长时，同一句柄仍选中原工作体和捕获。薄接口客户依据提供方签发的 `#nothrow` 契约核验已选工作体的调用。递归组的成员和循环工作体通过同一份证明前提取得该保证。调用前提判定失败仍由调用方处理。 [登记与正常退出规则](../../prelude/lym/program/semantics/callable/LinkedNormalExits.lymx) · [归档还原和跨调用证书](../../src/reference/src/test/kotlin/lymc/reference/EffectProgramReferenceTest.kt)

局部绑定的 `#reads/#modifies` 与 `#nothrow` 共用句柄选择和注册表增长证据。创建只登记实例，堆保持原样，续体可以继续使用已有的字段观测。调用把捕获的接收者和实际实参代入被调方法的契约，并在调用时的堆上核对字段路径及其读写范围。调用方的授权范围仍由入口值冻结。绑定 `head.put` 后改写 `head.next` 的归档回归证实，授予新目标的写权限时可签发证书，只授权原目标时在调用处拒绝。 [访问组合步骤](../../src/semantics/src/main/kotlin/lymc/installation/LinkedFieldAccess.kt) · [改写后调用的归档回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt)

异常访问证明核对保护体的所有可达前缀，包括抛出前的写入。处理器接收实际异常和抛出后的状态，沿用调用者冻结的权限及已核验的注册表增长。正常返回和异常退出共用字段保持规则。写权限与观测对象可证隔离时，处理器可沿实际失败运行获得保留的观测。处理器内的写入可建立新的字段观测。分别撤掉保护体或处理器所需的写权限时，签发都在对应调用处拒绝。当前的隔离证明以整个接收对象为单位。 [实际退出上的字段保持](../../prelude/lym/program/semantics/callable/ReturnedObjectFrame.lymx) · [权限与过时字段观测回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt)

具名调用和局部绑定调用共用字段 `#ensures` 核验。核验用实际接收者和实参匹配字段地址、键和类型。`result` 关联该次调用的实际回复。`old` 用调用当时已证的观测实例化，外层后件仍与外层入口值比较。签发同时核验内存布局保持，使后续读取在实际退出堆上有可用前提。处理器可从失败后的堆建立自己的正常后件。 [链接后的退出规则](../../prelude/lym/program/semantics/callable/LinkedWorkerPost.lymx)

具名调用从受检目标已发布的字段后件中建立调用前提组，按声明顺序重放，并以包含静态 `#requires` 证明的完整实参实例化。符号部署沿实际名字登记及注册表增长，递归取得对应工作体的字段证书和局部工厂凭证。归档回归覆盖同时含静态前提及绑定方法的跨模块调用，替换接收者或移除所需后件都会拒绝。带测度循环的字段后件仍待接入。 [入口登记规则](../../prelude/lym/program/linking/RegisteredName.lymx) · [归档、符号部署与拒绝回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectFieldPostTest.kt)

薄接口保留公开字段后件的顺序和字段身份。具名调用与绑定方法可以仅依据签发的后件，将字段事实带到实际正常后继。绑定方法沿已受检的句柄选择取得捕获的接收者。`result` 取实际回复，`old` 取此次调用进入工作体时的字段观察。在同一构建内，符号部署仍可用实际提供方证明显式兑现这些契约。 [调用后件证明](../../src/semantics/src/main/kotlin/lymc/installation/LinkedFieldPostCalls.kt) · [接口安装](../../src/semantics/src/main/kotlin/lymc/installation/ModuleInstallation.kt)

精确类型 `catch` 保留实际抛出的名义对象、最近的异常目标和正常会合块。保护体和处理器各有独立的控制流，处理器再次抛出时交给外层。JVM 运行时在同一个对象上抛出和捕获。受检构造器及稳定字段投影确定继承消息是常量或哪个 `String` 实参。构造参数保留源码顺序，可变字段保留独立的存储编号。应用入口要求受检结果排除异常逸出。 [异常中端核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedEffectMir.kt) · [异常目标核验](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/validation/CheckedJvmEffect.kt)

公开调用上的窄类型 `catch` 在接到异常和局部状态后执行一次名义类视图筛选。Core 对应核验确认命中分支用实际返回的元数据和原地址构造子类引用，未命中分支把原异常交给现有异常边。JVM 对同一对象执行类型判断。筛选沿用只读堆请求的保留规则，已有堆观察可以跨过这一步用于审查读写范围和字段后件。 [对应核验](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt) · [只读堆规则](../../prelude/lym/program/semantics/WorkerHeapPost.lymx)

目标转换反例复用带字段后件的受检工作体。移除抛出块到原处理器的异常边，独立核验在异常边处拒绝。另从原目标出发，保护体前记录同一对象的字段值，处理器从抛出后的堆重新读取。将处理器送往会合点的值换成旧读取所得的同类型槽位，作用域和类型均合法，独立目标核验仍在该跳转处拒绝。 [JVM 定向反例](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

被调工作体抛出原对象时，安装版的参考执行和独立 JVM 均从捕获对象读回异常前的写入。另一个独立 JVM 用例核对了处理器再次抛出给外层。交换同类型的异常对象或让调用绕过原处理器的候选被拒绝。原样 `setCaught` 用例通过了跨调用的 `#nothrow` 检查，模块签发时因公开 `main` 的 Core 类型引用私有 `Failure` 而拒绝。仅公开 `Cell` 和 `Failure` 的隔离探针保留了原有契约和 `main` 的 `#nothrow`，独立 JVM 两条路径分别返回 `(37, (37, 17))` 和 `(73, (73, 17))`。  · [错误类型规则](../language-reference/08-effects-purity-termination.md#83-错误类型与调用)

签发检查受检源码签名和公开契约中的可见性。原样匿名 `setCaught` 已通过签发。仅加包声明后即可保存构建快照，回归用例删除提供方源码后重放了公开入口及 `setCaught` 的两个字段后件。私有 `Cell` 的用例也可发布并由无源码客户调用，公开接口给出 `main` 的 `Nat` 参数和结果。直接将 `Cell` 写入公开参数类型仍在签发时拒绝。 [工件的发布与恢复](module-artifacts.md#恢复边界) · [快照重放复验](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectInterfaceReplayTest.kt)

重放拒绝在普通定理证明中直接引用效果工作体，也拒绝归档调换两个同类型参数的源码标签。词法范围内处理的异常经控制区域携带实际异常对象和已到达的局部值。对应核验检查异常的对象、处理器和续体。原样 `setCaught` 只补包声明即可签发，删除提供方源码后，新客户可以在 `#nothrow` 函数中直接调用公开入口，其受检 Core 计算的异常参数是 `Nothing`。另有两个独立发布的库各自捕获不同的私有异常，同一客户在共享对象上顺序调用两库。组合入口的 Core 正常退出证书通过核验，JVM 实际运行读回了捕获前的写入。 [归档拒绝测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectWorkerReferenceReplayTest.kt) · [公开入口重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectInterfaceReplayTest.kt) · [跨库 JVM 复验](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

宿主侧的显式 Core 入口拒绝打开普通源码函数的内部工作体。跨模块定型从签发接口读取调用阶段、前提和公开异常集合。`#total` 和普通效果函数的具名直调用同一规则建立前提。实参求值后，调用直接使用可得的静态证据，并为其余运行前提执行一次已签发的判定。`#nothrow` 工作体只有正常出口，入口前提判定失败由调用方的异常边处理。普通入口默认允许 `RuntimeException`，`#throws` 可以签发额外的业务异常子树。对应核验签发实际调用点，MIR 降低和独立转换核验共用该调用点及其目标。转换核验独立检查候选 MIR 的目标、操作数和控制边。本机构建快照还保留工作体及其内部异常载体。具名调用组合不同异常载体时，登记结果携带被调方的 `Exit`，续体使用该次调用的实际回复及后态。 [源码与显式 Core 入口](../../src/semantics/src/main/kotlin/lymc/installation/ModuleInstallation.kt) · [MIR 调用核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedEffectMir.kt) · [跨模块设计](../roadmap/module-interfaces.md#跨模块消费边界)

条件分支的 MIR 显式记录守卫、两条入口边和会合块。分支路径通过跳转传递实际退出值，`Unit` 会合不携带运行值。结构核验按路径检查值的定义范围，转换核验进一步核对实际守卫、两臂和进入会合块的参数。生成的 Kotlin 用普通 `if` 表达式承接有值会合，用 `if` 语句承接 `Unit` 会合，后续代码在会合后继续执行。 [MIR 控制流](../../src/compiler/src/main/kotlin/lymc/mir/MirEffectProgram.kt) · [目标核验](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/validation/CheckedJvmEffect.kt)

效果 `when` 在判别值求值完成后按受检构造器选择分支。主体可为 `Nat` 和 `List` 这类直接自递归的类型、互归纳组中的成员或带索引的数据。构造器的普通数据字段按声明顺序进入分支和证明。对于递归字段，Core 消去器附带的递归结果由对应核验确认未被分支引用。参考执行沿用 Core 的弱头归约，一次匹配只观察一层。各分支沿用同一套结果、局部状态和清理规则。MIR 和 JVM 分别核对判别值、构造器与分支的对应及其入口参数。 [Core 对应](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt) · [目标核验](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/validation/CheckedJvmEffect.kt)

主体带索引时，消去动机依次绑定索引和主体，各分支返回类型固定。对应检查核对主体的全部实际索引、每个字段和动机。证明层在目标中找出整次选择，成组抽象其末尾的索引和主体，保留其余计算对原值的引用。这样，同一个 `n` 可作为消息的槽号，也可独立用于另一次写入。投影出公开计算时，投影前后的选择一起变化。不能假设索引不同的原主体和构造器有同型等式。[消息接收](../roadmap/v0.1.1/acceptance.md#带索引消息的有状态匹配)

省略分支时，前端与纯匹配共用[固定索引前提](../../src/frontend/src/main/kotlin/lymc/elab/FixedIndexGuards.kt)。消去动机在索引和主体之后要求这些前提，实际应用时逐项给出证明。[分支构造](../../src/semantics/src/main/kotlin/lymc/sir/IndexedFieldMatch.kt)在未写出的构造器下消去 `False`。[对应检查](../../src/semantics/src/main/kotlin/lymc/installation/IndexedMatchCoverage.kt)确认附加前提都是命题，核对每个省略分支消去矛盾的目标类型，移去隐含递归结果，在实际字段和前提下重新检查矛盾。前提之间可以依赖，实际执行的分支不读取这些证明。核验访问权限和退出时，在各自的结果类型上再次使用这些矛盾。

检查成功的构造器清单与仍有程序的分支一起覆盖原类型。MIR 和 JVM 各自核对前一步的清单以及每条保留分支的跳转、字段和标签。实际运行不检查索引，若收到被排除的构造器则报错。[核验样例](../roadmap/v0.1.1/acceptance.md#带索引队列的分支覆盖)

[构造分支](../../src/semantics/src/main/kotlin/lymc/sir/FieldMatch.kt)按整组消去器的签名插入伴随动机和未使用的递归结果。工作体和[效果证明](../../src/semantics/src/main/kotlin/lymc/installation/EffectConditionProof.kt)各自在原构造器字段的作用域生成分支，再按各自动机补齐核心绑定器。公开计算和它的对应证明可复用同一次分支分析。独立检查时读取原消去器应用，按声明位置核对伴随动机、恒等证明及主体的计算动机。只给实际选中的族建立效果分支，检查所有隐式递归结果均未被引用。[对应检查回归](../../src/semantics/src/test/kotlin/lymc/installation/EffectBranchCorrespondenceTest.kt)

效果条件可以使用布尔字面量、字段读取、具名调用或嵌套条件的实际回复。`&&` 与 `||` 沿用纯程序的条件求值规则。右操作数的读写和调用只出现在需要求值的分支，先取得该分支的布尔回复，再据此继续。Core 对应核验及 MIR 转换核验都检查实际守卫，无源码重放也会拒绝同类型替换。 [效果定型](../../src/frontend/src/main/kotlin/lymc/elab/EffectProgramElaboration.kt) · [JVM 短路](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

效果程序中的 `if (P)` 沿用纯程序的判定值选择规则，优先使用作用域中的 `Decidable<P>`，再考虑适用的默认判定。受检工作体消去实际判定值，分别把 `P` 的证明和 `Not<P>` 的证明交给对应分支。静态调用前提可使用该分支的证据，运行时只读取判定值的构造器标签。定向测试分别验证了两条分支的静态前提、正常退出、读写范围和字段后件，以及通过效果调用传递的退出与访问保证。移走源码后，归档重放仍核对实际命题；JVM 转换核验拒绝调换的真假标签。 [判定与目标核验](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt) · [契约重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt) · [分支归档](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalEffectProgramTest.kt)

参考执行核对了短路右侧先写入再抛出的两条路径。跳过右侧时只读回原值 `9`，轨迹无写入或抛出。执行右侧时，抛出的对象地址来自本次分配，处理器从写后堆读回 `37`。两条完成证书的公理摘要均为空。 [参考轨迹](../../src/reference/src/test/kotlin/lymc/reference/EffectProgramReferenceTest.kt)

含 `Unit` 条件写入和嵌套标量分支的用例，四组输入的 参考执行结果与独立 JVM 结果一致。实际参考轨迹只含选中路径的读写，四份证书的公理摘要均为空。私有 `Nat` 别名可用于分支会合值。交换真假边或把会合实参换成另一同类型值，均被独立转换核验拒绝。 [中端核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedEffectMir.kt)

纯函数体与效果 CFG 共用 `MirValue` 表示常量、不可变构造、字段投影和普通函数应用。两者共用操作数类型规则、JVM 值降低和独立目标核验。纯函数体按词法作用域解析局部值，效果 CFG 在实际程序点按定义过的槽位解析操作数；分配、读写和带异常边的调用继续显式记录在 CFG 中。对应核验分别核对源操作与实际操作数。 [MIR 操作](../../src/compiler/src/main/kotlin/lymc/mir/MirFunction.kt) · [效果 MIR 对应](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedEffectMir.kt)

纯函数和效果函数的元组字面量都从 `Pair.intro` 的受检签名确定字段类型。效果函数在初始化、直接返回和调用实参中共用有序定型，字段从左到右求值并保留实际回复。嵌套元组也可作为分支的会合值。MIR 用已核验的不可变记录布局核对每个成员的槽位。JVM 复用纯函数的不可变记录表示和结构化结果编码。安装版分别验证了直接返回和两个条件分支，参考证书和独立 JVM 给出相同的元组，其中字段值保持为构造时的读回值。MIR、JVM 及结果编码的核验各自拒绝了同类型成员的对调。 [元组定型](../../src/frontend/src/test/kotlin/lymc/elab/AggregateLiteralElaborationTest.kt) · [记录与会合核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedEffectMir.kt) · [结果编码核验](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/validation/CheckedJvmCommandLine.kt)

纯表达式与效果程序中的构造共用受检字段保留规则。中端读取构造器的实际保留操作数，逐槽核对候选记录或变体。中端定向用例从两个 `Bool` 字段之间擦除已核验的证明字段，保留其数据顺序，并拒绝类型仍正确的对调候选。 [构造器擦除与变异核验](../../src/compiler/src/test/kotlin/lymc/translation/validation/CheckedEffectConstructionTest.kt)

本地名义对象的可变字段可保存受支持的不可变记录和归纳值。字段更新替换整个值，先前读取的值仍保留原来的成员。MIR 核验实际字段及完整值布局，JVM 复用已有的不可变载体。跨独立库共享的名义类字段限于标量和名义引用。 [字段与快照核验](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

效果函数的直接调用可以返回名义引用。降低器沿同一结果边传递原对象，独立核验逐点核对结果布局及实际返回操作数。对同类型新对象的替换会在 MIR 对应核验时拒绝。JVM 上通过返回引用写入后，原引用仍可观察到该更新。[返回引用与别名](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

效果函数的返回位置和分支可使用普通列表字面量，包括有上下文类型的空列表。字段读取按源码次序执行，列表使用每次实际读取的回复和同一套受检 `List` 构造器。参考认证绑定列表结果及后堆。MIR 和 JVM 各自核对构造器与操作数，两者都拒绝交换同类型的元素。JVM 使用既有递归归纳布局与列表结果编码，安装版导出的独立 JAR 分别返回 `[9, 5]` 和 `[]`。 [参考读取次序](../../src/reference/src/test/kotlin/lymc/reference/EffectProgramReferenceTest.kt) · [转换核验](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

安装版的双对象用例在参考执行中分配两个对象，在同一个位置写入并读回超出机器字长的自然数，实际运行证书的公理摘要为空。同一源码导出的独立 JAR 返回相同值，字节码包含两次对象分配及选中对象的字段写入和读取。将写入改到同类的另一实例或同类型的兄弟字段时，MIR 和 JVM 的两级独立核验都拒绝。 [MIR 核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedEffectMir.kt) · [JVM 核验](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/validation/CheckedJvmEffect.kt)

### 独立 JVM 库

`lymc publish-jvm` 在同一次提供方构建中核验源程序和目标代码，写出公开接口和库 JAR。公开类构造器与函数都可作为发布根。默认选择全部公开函数，也可重复使用 `--main` 指定函数。归档中的函数共用受检函数图、私有辅助函数和目标布局。只有类构造器的归档直接交付类文件和模块接口身份。客户通过 `--library` 选取签发的契约，跨库调用在 MIR 中使用带签名的外部槽。JVM 链接通过 `--jvm-library` 选取实现，按实际用到的符号核对公开 ABI，按归档部署类文件。

独立发布的 JVM 类沿受检函数图调用本库的辅助方法。跨 JVM 类调用所需的辅助方法及其数据载体由提供方一并编译，随实现归档交付。以类为唯一公开根时，归档仍可携带这些实现方法。客户只链接公开类与虚槽的 ABI。 [JVM 签发与链接复验](../../src/backend-jvm/src/test/kotlin/lymc/backend/jvm/JvmEffectIrTest.kt)

带前提的效果函数可发布为库入口。公开契约保留命题及其判定规则，库归档同时提供所选入口使用的公开判定实现。受检源码调用在前提成立后进入函数体，运行签名只传数据。直接选有前提的函数作为应用入口时给出诊断。

```sh
lymc publish-jvm --interface Api.lymlib --jar api.jar Api.lym
lymc --library Api.lymlib "$logicSha" --jvm-library api.jar "$jvmSha" --main customer.entry --jar customer.jar Client.lym
```

私有实现改动后，公开接口相同时，两份 `.lymlib` 的字节相同。`CompilationSession.replaceLibraries` 沿用同一客户受检模块，客户的定型、契约条件生成和证明组重放计数均为零。定向用例先用公开定理检查调用前提，再删除提供方和客户源码。换入新 JAR 并重新链接后，客户类文件逐字节相同，两条公开调用的运行结果从 `(17, 17)` 变为 `(29, 29)`。[独立库重链用例](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt) · [公开接口复用用例](../../src/toolchain/src/test/kotlin/lymc/toolchain/ThinLibraryInterfaceTest.kt)

客户也可以先用公开接口生成待链接工件。编译期的 JVM 签名类只供宿主编译使用，客户工件保留实际类文件和受检链接要求。`link-jvm` 按给定摘要读取工件，选取实际实现并解析传递依赖。省略 `--jar` 时只核对链接。已链接的应用保留同一计划，因而可在另一进程换入兼容实现，保持客户字节码。运行器会在加载类之前拒绝待链接工件。[链接工件用例](../../src/backend-jvm/src/test/kotlin/lymc/backend/jvm/JvmLinkInputTest.kt)

~~~sh
lymc --library Api.lymlib "$logicSha" --main customer.entry --link-input customer-input.jar Client.lym
lymc link-jvm customer-input.jar "$clientSha" --jvm-library api.jar "$jvmSha" --jar customer.jar
lymc link-jvm customer.jar "$linkedSha" --jvm-library api-v2.jar "$newJvmSha" --jar customer-v2.jar
~~~

有独立依赖时，`publish-jvm` 用 `--library FILE SHA256` 选择逻辑接口，用 `--jvm-library JAR SHA256` 选择运行实现。发布物记录本库实际使用的外部方法及派生类、接口身份和导出 ABI。依赖的类用于宿主编译，随最终应用从所选择的 JAR 装载。链接和重链都沿实际运行依赖递归解析，再为选定的归档生成装载索引。[传递依赖和重链](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt)

采用多入口 JVM 归档格式前生成的试验库须重新发布。使用旧 JVM 方法名或旧命令行适配器的待链接客户须重新生成目标工件。

闭合纯函数与效果入口共用外部调用槽。纯函数的保留形参由公开签名确定，证明形参和实参在运行调用中擦除。MIR 核验拒绝用本地工作体替换外部槽，JVM 链接遇到缺少实现的外部槽时给出诊断。薄接口记录非泛型类的开放性、父类身份、构造参数和公开字段。导入按父类与字段类型的依赖顺序重建布局。薄接口也为公开纯方法记录所属类，客户端按公开签名绑定实例方法。 [外部槽核验](../../src/compiler/src/test/kotlin/lymc/translation/validation/CheckedMirTest.kt) · [布局重建](../../src/semantics/src/test/kotlin/lymc/artifact/CoreInterfaceRegenerationTest.kt)

派生类的实际父构造代码保存在定义方 JAR。本类稳定字段的公开构造规则可以重建，客户只能从已选择的公开契约和透明方程获得关于父初始化的事实。编译客户链接输入时可从接口构造 JVM 类签名供宿主编译。运行类由链接器按类身份和结构 ABI 选择。只构造派生类的客户也记录对定义方的运行依赖。普通根类的规范载体可从签发接口生成。 [类签名核对](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/abi/JvmNominalClassSignature.kt) · [JVM 发布](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/application/GeneratedJvmLibrary.kt)

## 验收证据

阶段 1 首轮实测使用仅含 Eq、Nat 源码的安装包。从首次启动构建到最后一次实际执行约 94 秒，计入编译和重试。在独立进程中重放 `demo.same` 成功。定向验证中，架构检查 2 项、安装事务 6 项均通过，CLI 的 4 项中有 3 项通过。第 4 项已成功重放使用消去器的定理，并在函数参数负位置拒绝递归字段。测试期望诊断包含 `positiv`，实际诊断是 `occurs in a negative position: function domain`。提交中的断言已按实际拒绝原因修正。该次安装包只含六个项目 JAR 与三个运行依赖。

以 `76e7d1d24` 为基线，按现行 LCC 规则修正不透明记录投影断言，并保留记录 η 的转换检查。重新编译五份源码引导清单对应的独立检查器，并在当时的项目布局下运行以下任务。Gradle 报告用时 3 秒，28 个任务均重新执行。基础、语法、kernel、安装事务与 CLI 分别通过 100、3、20、11、8 项。安装版另在独立进程中检查并重放 `demo.same`，报告空公理列表，并在定理处拒绝用自反性证明不同自然数端点相等。旧 Prelude 的完整引导和全量回归另属发行验收。

```sh
./gradlew :cli:installDist :syntax:test :kernel:test :installation:test :cli:test :foundationTest --rerun-tasks --continue
```

直接检查的源码用例和事务中断点见 [CLI 逻辑用例](../../src/toolchain/src/test/kotlin/lymc/cli/check/LogicCheckTest.kt)、[依赖数据用例](../../src/toolchain/src/test/kotlin/lymc/cli/check/DependentDataTest.kt)及[取消、重试与权限用例](../../src/semantics/src/test/kotlin/lymc/installation/ModuleInstallationTest.kt)。独立包的持久化和无源码复用按阶段 5 的验收条件交付。

七项目布局下，独立检查器的定向复验用 `./gradlew :kernel:test :semantics:test :frontend:test :toolchain:test :toolchain:installDist`。中端、JVM 后端及运行器分别使用自己的 `test` 任务。
