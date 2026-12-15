# checked 源码前端

[源码加载器](../../src/toolchain/src/main/kotlin/lymc/toolchain/ModuleSources.kt) 调用 [`parseLogic`](../../src/frontend/src/main/kotlin/lymc/elab/SourceElaborator.kt) 解析文件。`Lexer` 和 `Parser` 保留源码位置，词法或语法错误转为 `LogicDiagnostic`。成功后，`freezeSourceTree` 将语法树中的集合与解析器的可变状态分离。前端根据源码和当前可见的声明构造候选项。只有通过模块安装检查的声明才能进入受检环境。

## 模块边界

[`LogicModuleScope`](../../src/toolchain/src/main/kotlin/lymc/toolchain/LogicModuleScope.kt) 通过 `logicSymbolsByDeclaration` 建立文件与声明的符号索引，处理导入、别名、公开重导出和包内可见性。索引允许找到尚未安装的名字。声明类型、构造器、字段访问器和调用签名取自安装事务提供的查询接口。记录投影还要根据受检归纳族的消去权限确认。

[普通顶层函数](../../src/frontend/src/main/kotlin/lymc/elab/LogicSymbols.kt)即使只有一个声明，也使用限定名、`$overload` 和 64 位十六进制 SHA-256 摘要组成 Core 身份。源代码里的 `pick` 和导入别名仍然查询可见的整个重载组。增加另一个签名不会更改原声明的身份，但可能改变某次调用的选择。私有声明仍以文件为可见性边界。扩展成员、运算符、固有操作、`ghost`、策略及决策登记沿用各自的声明规则。

[源码签名编码](../../src/frontend/src/main/kotlin/lymc/frontend/SourceCallableSignature.kt)涵盖泛型约束和有序参数类型，包括参数的 `ghost` 和 `context` 标志。局部名字按绑定位置、宇宙变量按签名中的首次出现次序编码，类型名按声明文件的导入范围解析。具名导入、通配导入和转导出的别名都使用原声明的归属。函数参数标签、返回类型和函数体不区分重载。参数标签保留在公开接口中，供具名调用核对。这里编码源码类型结构，后续仍须检查依赖类型和实际操作数。参见[跨文件身份与调用测试](../../src/frontend/src/test/kotlin/lymc/elab/OrdinaryCallableTest.kt)。

[`ModuleChecker`](../../src/toolchain/src/main/kotlin/lymc/toolchain/ModuleChecker.kt) 为各文件创建 `SourceElaborator`。`installInDependencyOrder` 调度声明，遇到 `LogicPendingDeclaration` 时暂存当前工作，待依赖安装后重试。互递归效果函数组由 `elaborateEffectGroup` 先准备成员签名，再检查各自的函数体，整组提交。

同一文件的各次定型共享名称索引。普通名称、接收者和运算符查找从当前可见层开始。若一组候选全是尚待确认的归纳族成员，检查后可能整组失效，因此 `SourceElaborator` 也为被遮蔽层保留声明信息和虚方法标记。各声明的 `LogicTerms` 直接使用文件的虚方法集合，别名仍按原声明身份检查派发权限。

`SourceElaborator.elaborate` 返回 `DeclarationCandidate`。逻辑定义和定理携带待检查的核心声明，可执行函数还携带语义中间表示（SIR）。[模块安装](../../src/semantics/src/main/kotlin/lymc/installation/ModuleInstallation.kt) 在 `InstallationFileScope.declaration` 中启动子事务，使用独立的 kernel 副本。核验成功后才把声明、程序、证书、访问器和可见名字合并到模块事务。失败尝试不能把这些结果留给下一次检查。

kernel 检查核心定义与证明项。安装器另用 [`checkProgramCorrespondence`](../../src/semantics/src/main/kotlin/lymc/installation/ProgramCorrespondence.kt) 和 [`checkEffectProgramCorrespondence`](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt) 核对 SIR 与实际定义的对应关系，包括绑定、操作数、调用目标和控制流。证明结果相等本身不能保证求值次数、状态更新或异常顺序。

## 表达式、调用和控制流

纯程序中的函数引用在逻辑定义中保留原声明和静态实参。例如 `val op = plus` 的定义体仍是 `plus`，依赖展开后头部的策略可以识别该运算。运行时用闭包表示引用。安装器逐个核对函数类型和闭包绑定器，给原引用依次应用新引入的变量，用普通调用或投影规则检查闭包体。更换目标、交换实参或改变绑定类型均会被拒绝。已经求值的分组前缀继续使用带捕获的显式闭包。[程序对应回归](../../src/semantics/src/test/kotlin/lymc/installation/ProgramInstallationTest.kt)

归纳构造器的泛型前缀由族的统一参数和构造器自己的参数组成。其余字段形成一个参数组。[源码签名](../../src/frontend/src/main/kotlin/lymc/frontend/SourceCallableSignature.kt)在定义处展开字段类型的别名，保留回调的参数分组，和普通函数一起写入公开接口。接口构造器按父角色、方法和定理的字段顺序建立同一组。方法自己的泛型绑定器、定理的命题结构不从接口参数推断。对记录简写 `Box(...)`，待确定实际构造器后再核对实参。裸类型名 `Box` 仍表示类型。[分组回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/FunctionGroupingTest.kt)

[顶层值的分组](../../src/frontend/src/main/kotlin/lymc/elab/TopLevelValueShapes.kt)在导入名称确定后、恢复声明之前解析。显式类型提供分组。没有标注时，在定义文件中用同一套表达式规则处理函数引用、lambda 和泛型调用。前向引用按依赖顺序处理，循环由正常的声明检查诊断。结果同时进入本包符号、导入、再导出和声明读取记录。无参逻辑常量的裸引用取值的分组，不把空形参表写进箭头类型。[跨文件与换库回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/ValueGroupingTest.kt)

### 局部作用域与共享

`LogicScope` 保存局部绑定、别名、事实、上下文候选和递归来源。对应的 `CoreContext` 供 kernel 按 de Bruijn 索引查询类型。`LexicalBindings` 以持久列表保存源码槽位，并用持久映射记录每个名字最后绑定的位置。进入绑定时与已有作用域共享未修改的结构。离开值块时 `leaveValueBlock` 复用外层的名字索引和事实，后续核心项需要的新增槽位以匿名形式保留。分支精化要同步处理依赖被消去值的绑定和证据。

[`LogicTerms`](../../src/frontend/src/main/kotlin/lymc/elab/LogicTerms.kt) 用 `typeTerm`、`expr` 和 `proposition` 处理类型、表达式与命题。命题位置的布尔值通过与 `true` 相等来解释。`localLiteralType` 为缺少显式标注的局部绑定推断数字、列表和二元组字面量的类型。`ghost` 绑定可用于逻辑推导，`runtimeLocal` 拒绝在运行位置读取它们。

`PureValue` 同时保存 SIR 值、核心项和可选的后件证据。纯程序块通过 `programLet` 为同一次绑定生成 `SirValue.Let` 和 `LymTerm.Let`。[`ProgramLocalDefinition.use`](../../src/semantics/src/main/kotlin/lymc/sir/ProgramLocalDefinition.kt) 让核心项保留已求值槽位的身份，归约时可见绑定的初始化项。运行时读取该槽位，不能因归约展开而重复执行初始化。

### 调用与试探

[`LogicApplication`](../../src/frontend/src/main/kotlin/lymc/elab/LogicApplication.kt) 按已检查的参数顺序实例化依赖类型，通过 `TelescopeInference` 从实际参数和预期结果求解参数及宇宙层级。具名实参先由 `bindAuthoredArgumentSlots` 映射到声明位置，求值仍遵循源码顺序。后续实参可以提供类型约束，不能为取得约束而提前执行。若效果调用中的匿名函数仍缺参数类型，先探测其他实参，再用已知类型实参的 [Sort 下界](../language-reference/16-elaboration.md) 实例化回调域。显式和省略层级的调用都须通过[回调重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallReplayTest.kt)。未解参数或层级会产生诊断。

省略的 `context` 实参按所需类型和当前词法层查找。重载试探分别保存层级使用记录和有序求值产生的步骤。效果程序用 `RegionEmission` 暂存作用域、局部版本、操作、证明指令、异常及出口状态。只有选中的候选能提交这些变更。被拒候选的名字查询仍可进入依赖记录，因为候选变化可能改变选择。见[上下文实参](../../src/frontend/src/main/kotlin/lymc/elab/ContextArguments.kt)、[重载排序](../../src/frontend/src/main/kotlin/lymc/elab/ContextOverloads.kt)和[具名调用回归](../../src/frontend/src/test/kotlin/lymc/elab/NamedCallElaborationTest.kt)。

`bindRequirements` 按声明顺序检查 `#requires`，让后续前提可以引用先前证据。调用处的 `establishCallRequirements` 使用实际操作数、需要的入口堆观察和先前证明实例化各项前提。静态位置必须提供证据。允许运行判定的调用使用已绑定的判定程序和失败行为。详见[契约规则](../language-reference/10-contracts.md)。

### 模式与证明

[`LogicElimination`](../../src/frontend/src/main/kotlin/lymc/elab/LogicElimination.kt) 处理值匹配、证明匹配、解构和归纳，并为效果程序生成匹配计划。嵌套模式通过 `PatternRow` 保留待检查的字段与绑定，按当前分支中实际字段的类型继续拆分。显式名字可以遮蔽外层绑定，`_` 不引入可见名字。整体别名指向本次匹配的值。共享外层构造器的分支可由内层模式区分，守卫失败后沿同一构造器路径继续，不能重新计算被匹配的表达式。

覆盖检查区分分支重叠、缺失和不可达的兜底。固定索引消去需要由实际索引等式导出矛盾，才能用空消去关闭相应分支。结构递归的下降资格和归纳假设跟随递归字段的实际位置。见[模式与分支覆盖](../language-reference/07-expressions-statements.md#74-when-表达式)和[依赖消去回归](../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt)。

[`LogicProofScripts`](../../src/frontend/src/main/kotlin/lymc/elab/LogicProofScripts.kt) 按当前目标处理证明块和策略动作。[`ProofProgress`](../../src/frontend/src/main/kotlin/lymc/elab/proof/ProofExecution.kt) 保存未解决的目标、焦点和装配证据所需的后续步骤。`@intro` 后的动作使用扩展后的实际上下文。切换目标时按上下文的共同前缀恢复可用捕获，已失效的捕获不能悄悄改指同名声明。失败备选恢复证明状态，已经消耗的策略预算仍计入本次执行。闭合证明产生普通核心项，最终由 kernel 核验。

### 程序与出口

[全函数程序](../../src/frontend/src/main/kotlin/lymc/elab/PureProgramElaboration.kt) 由 `elaboratePureProgram` 生成 `SirFunction` 和核心定义。存在成功后件时，证书中的 `result` 绑定到该函数的实际应用。[`PureLoopElaboration`](../../src/frontend/src/main/kotlin/lymc/elab/PureLoopElaboration.kt) 把支持的局部赋值和 `while` 转换为新的局部版本与受检循环调用。

结构递归和[关系递归](../../src/frontend/src/main/kotlin/lymc/elab/WellFoundedProgram.kt)共用[参数抽象](../../src/frontend/src/main/kotlin/lymc/elab/RecursiveParameters.kt)。在泛型前缀之后绑定下降参数，将其余形参和前提按原顺序放入返回族。关系在原词法作用域中解析，再检查它是否只依赖固定的泛型参数。关系形式给 `wellFoundedRec` 传入实际索引、`ghost` 见证和步骤函数。自然数度量形式把度量抽象成下降参数的函数，给 [`measureRec`](../../prelude/lym/math/nat/recursion/Measure.lymx) 传入该函数、实际索引和步骤函数。递归和纯循环共用按度量构造可达性见证的 `measureAccessibility`。

[度量输入](../../src/frontend/src/main/kotlin/lymc/elab/WellFoundedInputs.kt)从已检查的度量项取得自由的值参数。只有一项时直接传入该值，多项时用 [Pair 组合](../../src/semantics/src/main/kotlin/lymc/sir/EffectValuePacket.kt)。返回族中的类型和度量表达式使用同一组投影。步骤函数给各分量单独的绑定，在其下重建回调类型，因而匹配每一项时都能细化回调和后续实参。把投影与回调实参传给这层函数时，内核检查原类型和投影重建后的类型定义相等。步骤函数中只开放本轮的参数和前提。匹配下降参数时，回调与其他依赖它的形参一起在分支内细化。

回调要求先给索引和下降证据，再给返回族中的其余实参。递归调用在源码位置构造普通函数，先按源码顺序绑定实参和前提，再绑定下降证据，最后按回调的签名调用。只有一个值参数且没有前提时直接使用回调。证据使用实例化后的实际索引检查，程序对应检查和内核分别核验 SIR 与核心定义。见[递归语义](../language-reference/08-effects-purity-termination.md#良基关系)。

[效果程序](../../src/frontend/src/main/kotlin/lymc/elab/EffectProgramElaboration.kt) 先由 `prepareEffectSource` 准备参数、前提和结果，再由 `elaborateEffectBody` 构造核心计算与 `SirEffectFunction`。可变局部以独立身份跟踪当前槽位。分支汇合传递外层仍可见的状态，循环区分回边、退出和函数返回。异常路径保留抛出前的更新，清理代码须处理实际到达的出口。安装时根据声明要求核验访问范围、退出、终止和后件证据。支持范围见[效果与终止](../language-reference/08-effects-purity-termination.md)。

对声明关系的单个效果工作体，前端共用全函数的见证检查，在原参数作用域保留关系和可达性见证。[调用点的下降证明](../../src/frontend/src/main/kotlin/lymc/elab/EffectDescent.kt)以实际子参数和入口参数为目标。若入口参数或其字段经过多层构造器匹配，按从外到内的顺序使用匹配等式，将分支中的证明逐层传回原目标。对自然数度量的登记组仍按声明次序决定每条边需要严格下降还是允许相等。

## 未实现声明

[普通接口](../../src/frontend/src/main/kotlin/lymc/elab/InterfaceRecordElaboration.kt) 支持父记录、方法、规律、`val` 和 `context val` 字段。[有实现的成员](../../src/frontend/src/main/kotlin/lymc/frontend/DerivedInterfaceMembers.kt)使用完整接收者，作为单独的全函数或定理检查。`object` 必须给出具体目标接口类型，按记录构造器的字段顺序核对方法实现和规律证明。缺失、重复或未知成员会产生诊断。引用协议经 `elaborateReferenceProtocol` 单独处理。见[接口与规律](checked-interface-laws.md#方法与规律)。

## 已检查库前缀

[`CompilationSession`](../../src/toolchain/src/main/kotlin/lymc/toolchain/CompilationSession.kt) 在检查请求成功提交后更新会话快照。`CheckedModuleSnapshot` 记录源码修订、实际导入的受检模块、包信息与工件身份。普通源码模块复用要求源码修订和导入提供方匹配。随工具链装载的 Prelude 在同一不可变资源环境中可直接复用。

`CheckedCompilation` 分别用 `rebuiltModules`、`reusedModules` 和 `restoredModules` 报告重建、会话内复用与工件恢复。会话复用不表示本次重新证明。跨进程恢复本机模块时，工具链核对当前源码和依赖身份，在安装事务中重放候选与证据。本机工件被拒后按当前源码重新检查。逐声明重放效果函数的证据时，前端仍须依据当前源码生成候选。见[会话内模块复用](logical-bootstrap.md#会话内模块复用)和[工件恢复](module-artifacts.md#恢复边界)。

[无源码导入](logical-bootstrap.md#独立发布与无源码导入)使用发行方的公开接口。客户端核对摘要和公开类型的良构性，采信发行方签发的契约和定理。公开接口不包含供客户端重放的私有证明项。
