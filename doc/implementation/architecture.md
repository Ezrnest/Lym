# 编译与执行架构

`.lym` 和 `.lymx` 产生相同种类的受检核心声明。普通 `.lym` 函数可编译为允许部分计算的程序，直接自递归和无下降量的 `while` 可以按受检的单步规则执行。声明 `#terminating` 或 `#total` 时需建立终止性，`.lymx` 对函数施加 `total` 要求并限制源码异常语法。 [函数保证](../language-reference/08-effects-purity-termination.md)

编译器绑定受检入口、参数布局和已核验的转换，检查运行数据来源，再降级为 IR 和 Kotlin/JVM。程序编译从单一启动函数追踪可达代码，库发布从其公开运行声明开始。运行器只装载产物及其已绑定的依赖，然后调用生成的 JVM 入口。v0.1.0 暂停内部参考解释及单次运行认证。 [分层流程图](../language-reference/02-language-layers.md#从源码到执行) · [运行器](../../src/runtime-jvm/src/main/kotlin/lymc/launcher/LymRuntime.kt)

## 编译过程中复用什么

| 范围 | 可以复用的结果 | 要重新核对的输入 |
| --- | --- | --- |
| 内核查询 | 展开链按分支共享路径。纯 β 规约等未读取透明性设置的弱头结果可以跨模块封闭继续使用。追加全新声明时可保留空上下文中已经成功的类型推断 | 已展开或被封闭的定义、原生规约、定理发表时的作用域和方程观察者。导入、临时声明及原语变更会清理依赖环境的查询 |
| 应用项比较 | 同一内核复用[闭包比较](../../src/kernel/src/main/kotlin/lymc/core/ClosureConversion.kt)的临时表。直接按位置取已检查的实参，局部绑定保留各自的环境。子项只引用内层变量时，只需比较直到最外一次引用的局部绑定。遇到两边不共享的环境，逐层确认各自都是同一层级的未赋值变量，再比较完整结构。按声明和形参次序记录其类型属于 `Prop` 时必须为零的层级参数位置 | 每次比较按实际层级参数判断证明位置，重新设置步数上限，结束时清空表中的等式和捕获环境 |
| 效果证明的程序点 | 同一作用域内的证明共享已实例化的操作数。进入分支时，连续增加的绑定和已有实参一起代入，整项守卫替换保留在原来的位置 | 原 Core 项、实际绑定和实参决定所得语法。证明还须对应原程序点及其正常或异常出口 |
| 完成证明的堆事实 | 一次调用的两个出口共用进入调用前的事实。同一出口的多条后置条件共用当前堆和已知等式。匹配时可打开直接应用的局部 λ | 各出口分别用本次的位置、目录和增长见证搬运对象。事实匹配保留实际堆、对象、索引和作用域，生成的证书由 Kernel 独立检查 |
| 项目模块 | 对支持投影的提供方，客户端只绑定自己查询的候选及相应受检声明、必要的类型依赖和实际展开的方程 | 记录空查询、重载及成员候选的改变。同包和跨包分别使用各自可见的接口。隐式依赖未被投影覆盖时，使用完整工件身份 |
| 同一批库导出 | 同一模块的纯函数共享本次可见名字集合，效果入口共享可达工作体图 | 逐项核对入口、声明身份、受检参数、效果与实际布局 |
| JVM 客户 | 已编译的客户可以保留类文件和已检查的链接计划 | 重新链接时核对本次提供方的公开接口、物理调用约定、传递依赖和类定义冲突 |

[会话快照与工件恢复](compiler-sessions.md)由 `CompilationSession` 管理。宿主编译由 [Kotlin 编译服务](../../src/backend-jvm/src/main/kotlin/lymc/compiler/backend/KotlinJvmCompiler.kt) 对本次源码与类路径调用 K2。跨构建的宿主编译缓存仍是[候选优化](../roadmap/compiler-refactoring.md#检查与编译复用优化)。

互递归组的正常出口证明直接使用部署记录中各成员的参数类型、工作体和准入条件来构造证明。链接定理仍要求同一成员表、捕获环境、注册见证和入口状态，Kernel 对整份证明核验这些条件。[成员证明构造](../../src/semantics/src/main/kotlin/lymc/installation/GroupNormalLink.kt) · [链接核验](../../src/semantics/src/main/kotlin/lymc/installation/EffectLinkContracts.kt)

## 前端职责

[构建配置](../../settings.gradle.kts) 装配七个子项目。[架构测试](../../src/foundationTest/kotlin/lymc/ArchitectureDependencyTest.kt) 扫描生产源码的包归属和显式依赖。它不解析 Gradle 的传递依赖图。下表中的包名省略 `lymc.`。

| 项目 | 包与职责 |
| --- | --- |
| `kernel` | `core` 检查核心项、声明、归纳族和证明。`intrinsic` 给出原语操作的公共标识。 |
| `semantics` | `signature` 和 `sir` 描述调用与程序。`installation` 在事务内核验候选、安装证据、生成公开接口及受检执行入口。`artifact` 提供工件身份和本机存储。 |
| `frontend` | `frontend` 负责词法、语法、位置和项目清单。`elab` 结合当前作用域和受检信息生成 Core、证明与 SIR 候选。 |
| `compiler` | `erasure` 根据受检入口生成 `mir` 候选，`translation.validation` 核对它与输入的对应关系。 |
| `backend-jvm` | `backend.jvm` 负责 JVM 布局、降级、独立核验、Kotlin 生成与链接。`compiler.backend` 调用宿主编译器并写出工件。 |
| `runtime-jvm` | `launcher` 和 `runtime` 负责装载、主入口和运行支持，独立运行器不需要前端或 kernel。 |
| `toolchain` | `toolchain` 编排源码发现、模块、会话和发布。`cli.check` 提供轻量检查入口，单独的 JVM 源码集通过 `cli.jvm` 接入后端。 |

[ModuleSources](../../src/toolchain/src/main/kotlin/lymc/toolchain/ModuleSources.kt) 发现输入并取得语法树。[LogicModuleScope](../../src/toolchain/src/main/kotlin/lymc/toolchain/LogicModuleScope.kt) 组织文件可见性、导入、别名和重导出。[ModuleChecker](../../src/toolchain/src/main/kotlin/lymc/toolchain/ModuleChecker.kt) 按依赖调度声明，调用 `SourceElaborator` 构造候选。遇到尚未安装的依赖时，当前尝试回滚并等候重试。

[模块安装器](../../src/semantics/src/main/kotlin/lymc/installation/ModuleInstallation.kt) 核对实际定义、证据与 SIR 的对应关系。核心声明由 `LymKernel` 检查。模块完成后，`CheckedModule` 提供声明查询、接口投影和运行入口。批量导出只在本次选择内共享纯函数可见名字。导入薄接口时，构造器的 ghost 字段位置须落在已检查的字段范围内，安装器保存不可变副本。

分别发布时，工具链从 `.lymlib` 装入签发的公开签名、契约、定理和选定的透明方程。客户端依据公开签名生成调用边，由提供方的 JAR 提供实现。查询纯函数的公理依赖时，薄接口中的后置条件也作为依赖起点。导入方可以查到这些依赖，但无法据此重放未发布的证明。链接器按公开接口身份和 JVM ABI 选择库实现。 [发布与链接](kotlin-library.md#分别发布接口与实现)

[前端](source-elaboration.md) 通过 `LogicScope` 保存词法绑定。`LogicTerms` 结合预期类型解释表达式和命题，`LogicElimination` 处理模式与消去。普通程序和效果程序各自保留运行时需要的求值顺序、绑定与出口。所有证明项都要经过 kernel 核验，返回值相等不能单独说明求值次数和效果顺序。

分支汇合可共用后继，循环边和函数出口可分别产生以局部值与路径事实为参数的定理。其证明项可以独立保存、重放，引用同一定理的多个目标在一次审计中共用内核核验结果。编译后端消费同一份受检声明。 [表达式](daily-elaboration.md) · [契约](function-contracts.md) · [局部状态](checked-local-state.md) · [循环](checked-while.md) · [绑定共享](checked-source-sharing.md)

现行的调用契约分布在签名、依赖证明参数、声明绑定的判定器和失败载荷、受检成功定理及错误上界中。普通接口方法以全函数签名检查，规律由同一字典的证明字段承载。源码模块记录保存实际定义和相关义务，恢复时以当前源码、依赖身份和受检环境核对。 [契约实现](function-contracts.md) · [接口方法签名](checked-interface-laws.md#方法签名与契约边界) · [模块恢复](module-artifacts.md#恢复边界)

在当前文件中仍可展开的低层级 `#nothrow` 叶工作体，可通过实际逻辑 worker 直接调用。逻辑部署跳过该调用的注册步骤，JVM 核对相同目标和实参。恢复模块时，独立检查会重新确认目标、作用域、系统参数和实参。函数值调用、跨文件封闭的声明与导入保留受检注册。

带 `#nothrow` 预期类型的函数字面量产生独立核验的私有工作体。创建时将词法捕获作为实际操作数和本次登记一起保存，调用再传入函数字面量的实参。JVM 将捕获值保存在不可变局部绑定，引用对象的字段写入仍作用于同一对象。模块恢复逐项核对私有工作体和实际捕获。

## 编译转换核验

应用从受检入口追踪可达工作体，库发布从受检公开导出根开始。擦除按受检声明确定运行值来源并生成候选 MIR。独立核验逐项检查实际操作数、调用目标、布局、块参数及正常和异常控制边。核验通过后，JVM 后端才能消费已签发的 MIR。 [受检 MIR](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedExecutableMir.kt)

核验范围取决于实际传入的图。[效果 MIR 核验](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedEffectMir.kt) 先核对完整候选，再[投影不再使用的状态](../../src/compiler/src/main/kotlin/lymc/mir/MirStateProjection.kt)。新图构造时检查类型、支配关系及控制边形状。[纯函数](../../src/compiler/src/main/kotlin/lymc/translation/validation/CheckedMir.kt) 的循环和尾递归还可从受检表达式生成块图。JVM 层以这些结果为输入。投影前后和表达式转块图前后的行为等价目前仍依赖转换实现与回归测试。[MIR 转换的人工审查](../roadmap/compiler-refactoring.md#mir-转换的人工审查)

[纯函数目标核验](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/validation/CheckedJvmReturn.kt) 和[效果目标核验](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/validation/CheckedJvmEffect.kt) 检查实际 JVM IR。随后生成 Kotlin 源码并交给 K2。源码生成、K2 和 JVM 的正确性属于实现假设，显式原生绑定另有[宿主等价假设](native-execution.md#目标公理集)。

## 数据与运行布局

运行布局由实际保留的字段确定。`Subtype<Int32, P>` 中的证明可以依赖本次输入，擦除后可直接采用载荷的表示。依赖前置类型字段的数据仍须保留，IR 在转换处按受检类型核验实际操作数。Kotlin 优先复用已有表示，仅在不同存储转换需要运行区分时保留布局信息。即使 `Int32` 与 `Size` 都由 JVM `Int` 承载，命令行结果编码仍按受检类型区分两者。 [阶段与擦除规则](../language-reference/18-erasure-semantics.md) · [库的 JVM 布局](kotlin-library.md#运行布局与跨库调用)

[运行类型](../../src/semantics/src/main/kotlin/lymc/installation/RuntimeDataType.kt) 保留记录字段、归纳构造器和数组元素的运行类型。字段根据受检构造器的参数位置、类型及 ghost 标记选择。MIR 的名义类型按局部槽位传递，从对象数组字段读取的引用也保留其名义身份，供后续调用核对。

[JVM 布局](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/ir/JvmValue.kt) 区分标量、记录、变体、数组、函数等表示。[值适配](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/ir/JvmValueAdaptation.kt) 按签名处理泛型擦除、引用视图和函数参数及结果。独立库通过接口身份和 JVM ABI 绑定实际提供方。名义类在跨库传递时必须保持同一对象的身份和可见写入。

递归归纳族可以有固定的值参数。例如二叉树可以把一份序结构写进类型，空树和节点的存储都不必携带它。运行类型模板按原参数顺序记录数据类型的位置，固定的值没有类型槽。构造器里的直接递归字段仍指向本族，其他字段须有独立于该值的载体。若需计算某个值参数才能决定字段的类型，这条规则不能提供统一布局。[跨库递归数据](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmGenericDataTest.kt)

若记录只保留一个普通字段且该字段的类型是泛型参数，记录沿用这个参数的运行表示。泛型入口接收擦除后的载荷，客户按实际类型做调用边界转换。`ghost` 字段和证明不占槽。即使载荷位于声明中间，读取仍按原字段位置核对。[跨库装入和取回](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmNestedDictionaryTest.kt) · [错误的槽位与存储](../../src/backend-jvm/src/test/kotlin/lymc/backend/jvm/JvmRecordLayoutTest.kt)

含多个保留字段的记录按构造器声明共享存储。例如 `List<Pair<A, B>>` 的每个键值对用两个对象槽，泛型提供方和具体客户共用这一布局。实例化后仍保留两个字段的实际类型，普通投影和命令行输出按同一规则取回。若 `Sort` 参数实例化为命题，先按声明位置删去相应的证明字段。`Pair<True, Nat>` 只保留自然数。例如，库返回 `List<Row<K,V>>` 时，客户按同一组槽位读取实际键和值。即使物理载体相同，丢失字段的读取转换也会被拒绝。核验器分别检查实际字段类型、存储方案和输出顺序。[泛型键值对](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmGenericDataTest.kt) · [除余结果核验](../../src/backend-jvm/src/test/kotlin/lymc/backend/jvm/JvmReturnTest.kt)

跨库传递的记录还可能把具体类型藏在共享槽中。例如 `Batch<A>` 的字段是 `List<Event<A>>`，只从 JVM 方法描述符能看到共享的列表类。签发方和客户都从已核验的参数、结果布局收集记录字段、变体载荷和盒装数组中的实际类型。元素 `Event<A>` 使用双方一致的类，这个类也进入该方法的 ABI 摘要。同一列表中换用其他元素类型仍按各自的声明核对。[双向传递](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmGenericDataTest.kt) · [嵌套变体](../../src/backend-jvm/src/test/kotlin/lymc/backend/jvm/JvmAbiNamesTest.kt)

若参数化记录的字段引用带共享布局的父记录，且仍含运行类型参数，外层也按构造器声明确定共享存储。例如 `Monoid<A>` 的运算存于父记录，单位元存于外层。泛型 JVM 入口在两处使用同一份类型实参。读取时依旧核对实例化后的字段类型，将单位元的物理存储单独改为某次调用的具体类型会被拒绝。 [跨库调用](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmNestedDictionaryTest.kt) · [存储核验](../../src/backend-jvm/src/test/kotlin/lymc/backend/jvm/JvmRecordLayoutTest.kt)

已知元素布局的不可变数组可以采用 JVM 基本类型数组。持久更新复制原数组并替换指定槽位。可变索引存储使用原对象，后续别名要看到写入。泛型擦除后的读取、写入和快照必须遵守实际载体的布局。生成可变索引存储时，如果同一基本块的上一条指令刚按下标生成一个装箱数组，且该数组在整个函数中只用于这次分配，可以直接转交其存储。生成端只追踪同一个类中直接返回该数组的静态调用链。分配端可以是本地复制指令，也可以是同一个类中仅以唯一参数为源执行该指令并直接返回结果的方法。带有额外操作、异常边、宿主桥接或结果适配的调用不适用。保留源数组、转换布局、导入未知实现或请求显式快照时仍需独立存储。[数组生成](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/kotlin/KotlinJvmMethods.kt) · [效果指令](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/kotlin/KotlinJvmEffects.kt)

普通调用和效果调用都从受检实参包取得名义实例的对应关系，包括 `Option<Cell<A>>` 中的 `Cell<A>`。调用指令在实参和结果中使用同一份替换。MIR 检查所属类、类型实参和作用域，擦除核验再与受检调用点逐一比对。异常边上的局部状态投影保留这份替换。

记录的实例字段与共享存储模板分开解析。例如 `Box<A>` 的字段是 `Cell<A>` 时，即使记录不需要共享模板，解析字段仍要保留当前作用域内的类型实参。JVM 可用统一的引用槽，构造、投影和写入仍按对应的 `Cell<A>` 实例核对。[嵌套引用的类型与别名回归](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/PartialIndexedStateJvmTest.kt)

## 效果程序的受检事实

[程序对应检查](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt)逐点比对 SIR 与 Core 工作体，核对操作数、求值顺序及后继。安装事务在整项检查成功后提交。[受检程序点](../../src/semantics/src/main/kotlin/lymc/installation/CheckedEffectSites.kt)随工作体传给证明组合、链接和执行入口。构造证明时用到的临时上下文和回调适配器登记表由对应的检查阶段管理。

- `CheckedHeapRequest` 以 SIR 请求对象为键。数组槽位带接收者和下标的受检类型，索引对象的分配与快照带对象和底层数组的受检类型。同一请求在不同路径重用时须核对完整布局，含自由变量的类型还须核对上下文。[执行入口](../../src/semantics/src/main/kotlin/lymc/installation/CheckedEffectExecutionEntry.kt)从同一请求生成运行布局，并核对索引对象与底层数组的元素表示。
- `CheckedEffectCalls` 为每个方法绑定和调用点保留唯一的分派决定。重用同一调用点时，接收者绑定和异常出口必须一致。只有各路径一致的参数来源才能用于证明接收者满足调用条件。回调按实际捕获和登记目标解析。
- `CheckedEffectValues` 保存纯调用、构造、投影、模式和求值的受检信息。一个程序点可能有多次定型，执行入口选择布局时须核对相应实例。

[请求与调用的重用边界](../../src/semantics/src/test/kotlin/lymc/installation/CheckedEffectSitesTest.kt) · [数组读写及工件重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/IndexedEffectProgramTest.kt)

## 共享堆与程序控制流

`#pure` 为受检工作体增加请求约束。普通函数即使承诺纯性，也沿用相同的调用目标、实参、控制流和运行表示。只有满足全性要求的计算才进入逻辑归约。具名登记调用的纯性、权限和退出保证从同一受检调用点和登记句柄组合。 [纯性与终止](../language-reference/08-effects-purity-termination.md) · [计算证书](logical-bootstrap.md)

有状态的受检程序使用依赖签名、不透明闭包句柄、当前登记表与实际堆。读出对象字段中的回调后，受检计算按该句柄查找工作体及捕获，返回值按本次实参确定类型。JVM 上，独立工厂的客户端可以把同一个闭包复制到另一字段，更新所捕获的单元后从两个字段读出同一新值。倒序生成器通过对象字段再次进入工作体，在原调用栈上构造结果。虚调用和跨层布局的接入范围按实际入口核验。 [代码名与闭包实例](../language-reference/07-expressions-statements.md#代码名与闭包实例) · [独立工厂](../../tests/fixtures/program-contracts/open-client/README.md) · [倒序生成器](../../tests/fixtures/program-contracts/models/lowersample/CountdownGenerator.lym) · [生产接入条件](../language-reference/capabilities.md)

效果控制流的块参数明确承载每条路径上的局部状态。[MirStateTransfers](../../src/compiler/src/main/kotlin/lymc/mir/MirStateTransfers.kt) 将跳转实参与目标参数对应。异常对象隐式传入目标块的首个参数，异常边的显式实参仅对应其余局部状态。清理路径另行记录要恢复的出口及状态位置。投影时须共同保留各清理端口相互对应的状态列。即使结果无人读取，可能失败的操作也须执行。

纯程序可由表达式或结构化循环描述。适用时，[纯循环](../../src/compiler/src/main/kotlin/lymc/mir/MirPureLoop.kt) 和[尾递归](../../src/compiler/src/main/kotlin/lymc/mir/MirTailLoop.kt) 转成块图，共用目标层的控制流检查和生成。循环回边须以本轮原值计算所有实参，再更新下一轮的局部绑定。

[效果集成回归](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt) 覆盖同类型字段的顺序、调用前失败、循环进度、嵌套清理和异常前的写入。[跨库回归](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt) 覆盖分别编译、泛型调用和实现替换。

## Kotlin 生成与装载

[GeneratedJvmApplication](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/application/GeneratedJvmApplication.kt) 从单个受检入口准备 JVM 目标、链接要求和 Kotlin 源码。`compile()` 生成可写入目录或 JAR 的类文件。若先编译客户再选择实现，`compileLinkInput` 保存客户类和链接计划。写出与读取 [JVM 链接输入](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/application/JvmLinkInput.kt) 时，归档最多有 65,536 个条目，客户资源展开后最多 64 MiB。清单和链接计划计入条目数，计划内容另有 8 MiB 的限制。

[命令行签名检查](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/validation/CheckedJvmCommandLine.kt) 接受无参数入口或单个 `List<String>` 参数，并按结果的实际类型核对显示编码。独立运行器检查归档与链接信息，装载生成的入口并转交参数。[编译导出](project-cli.md#导出-kotlin-和-jvm-产物)

## 工具链与库

工具链组装检查器、JVM 编译器和独立运行器。检查器的类路径包含定型、安装器和 kernel。JVM 编译器在同一检查服务上接入擦除、转换核验与目标后端。独立运行器只加载已链接的执行工件。[安装与项目命令](project-cli.md) · [项目依赖约束](../../src/foundationTest/kotlin/lymc/ArchitectureDependencyTest.kt)

构建任务 [indexPrelude](../../build.gradle.kts) 复用不依赖语义层的解析器与签名编码器，从构造性源码生成[宿主绑定索引](../../src/preludeIndex/kotlin/lymc/indexer/PreludeIndex.kt)。安装版只读取定义[绑定代码](../../src/semantics/src/main/kotlin/lymc/signature/PreludeNames.kt)的归档内的索引。用短名指定的宿主绑定如有多个签名，会在解析绑定时报错。索引只确定宿主需要引用的名字，实际定义和证明仍由安装器与 kernel 检查。

发行构建从两份清单读取 Prelude 源码。构造性 Prelude 先由工具链引导检查，随包保存源码、清单和可重新核验的声明输入。普通检查会话从随包发布物装入作用域和声明，按照普通库的签名规则导入定理。独立复核可以使用随包证明。发行验收关闭复用，从完整源码取得逐声明 Core 证据。可选公理按用户显式导入独立安装。[逻辑引导与信任](logical-bootstrap.md#构建与信任边界) · [源码覆盖](stdlib-check.md)

LymStdlib 通过项目选定的发行版本与摘要进入编译。说明、类型与契约来自薄接口，链接器在构建可执行程序时检查 JVM 实现是否对应所选接口。[本机工件](module-artifacts.md) · [跨库发布](kotlin-library.md)

## 可信核心

`LymKernel` 检查普通核心项与声明，包括依赖函数、归纳定义、消去器、等式和转换。源码库、自动化与执行器不增加隐式可信规则。核验后的公理汇总以命题和证明引用的全部声明为起点，在本次环境中共同遍历传递依赖。遍历包括已擦除证明的依赖和不透明导入记录的公理。

证书构造失败、未解的占位符、错误类型或未通过核验的证明都会阻止生成可执行的受检程序。逐声明状态与整体成功分别记录，见 [声明证据](declaration-evidence.md)。

## 执行与资源

当前工具链的实际运行入口是已编译的 JVM 程序。`src/reference` 保留[参考执行设计](checked-core-execution.md)及相关代码，当前 Gradle 构建和发行验收均未装配这个项目。JVM 集成测试和安装版运行结果只为测试所覆盖的输入提供执行证据。[验证范围](../../tools/README.md#选择回归测试) · [资源度量](performance-validation.md)

## 当前限制与后续方向

宿主入口要求实参、结果及可执行依赖具有工具链支持的表示。静态上合法的定义仍可能因运行数据来源不足、无法投影所需的程序计划或缺少宿主适配而不能导出。现有堆组合支持有受检转换的请求域，普通顺序对象的字段和回调可跨调用共享。更一般的读写范围契约、泛型引用协议和结构化并发按后续设计推进。 [现行支持范围](../language-reference/capabilities.md) · [后续路线](../roadmap/README.md)

UCS 的目标是复用现有源码检查入口和实际核心定义。源码层统一实例化签名、合成契约并生成范围、精化与满足义务。工件负责绑定和恢复公开接口、对应证据及依赖，后端按实际运行数据需求保留判定和派发。 [.lym 契约的目标实现边界](../roadmap/unified-contract-system.md#阶段与工件)
