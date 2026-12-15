# 逐声明检查证据

`CheckResult.declarationEvidence` 记录本次检查中入口和已加载依赖的 source 声明；
`CheckerOutput` 与受检查源码前端的结果使用同一份记录。它不把解析成功、文件被加载、
名字已存在于 bootstrap/kernel 环境当作 source 已检查。

每条 `SourceDeclarationEvidence` 保留 `sourcePath`、`packageName`、`isEntry`、`origin`、
`name`、`kind`、`span`、`status`、`coreDeclarations`、`introducedTrustEntries` 和
该声明处理期间的 `diagnostics`。`Program.sourcePath` 与所有词法位置从 `SourceFile.path`
取得来源，parser 合成与 AST copy 保留；直接构造且没有提供来源时为 `null`，不会根据包名猜路径。
source modules 的名字是解析后的规范名字；每文件行列仍对应原 source。
路径保留 `SourceFile.path` 的原有表示：标准库 loader 通常提供仓库相对路径，用户 source
loader 提供实际文件路径；跨来源比较身份时应相对同一个项目根规范化。

`origin` 记录本次新检查（`checked_now`）、模块增量复用（`reused_module`）或工具链内嵌 prelude（`bundled_prelude`）。复用的 core 产物和信任记录来自实际检查。

持久模块工件保存声明状态、位置、信任记录及已检查义务的展示目标。位置沿用源码的 UTF-16 偏移和行列。多个声明记录可按索引引用同一条 core 产物。恢复后的入口归属由本次项目检查决定，工件里的义务文本只供报告展示。失败义务和错误诊断由当前检查产生。

## 状态与实际产物

| 状态 | 含义 |
|---|---|
| `CHECKED_DEFINITION` | 本次处理或合法前缀复用取得成功检查的 core 定义/归纳结构，且无错误 |
| `VERIFIED_THEOREM` | 源码 `theorem` 的证书已经检查，builder 的 `verified` 为真 |
| `EXPLICIT_AXIOM` | 显式公理在允许的 trusted package 中通过类型检查；不等于已证明 |
| `NOT_BRIDGED` | 没有实际 core 产物，或者尚未进入 checked bridge；不表示检查成功 |
| `FAILED` | 本次声明处理产生错误或 theorem 未验证；仍可保留之前成功的部分产物 |

顶层定理的多步证明在组装后闭合参数，由 kernel 检查完整的命题和证明，再登记声明及证书。需要在证明搜索中确认的候选片段，以及在证明体内继续使用的局部证明，仍在使用前按各自的局部上下文核验。显式证书审计独立重放已登记定理的证书。

`coreDeclarations` 记录成功通过 `checkDeclaration` / `checkInductive` 的实际产物；合法前缀复用保留对应已检查声明。记录包含 core 名字、core declaration kind 和真实 core 类型。模块工件按名字从同一认证 core 节取得类型；查询文本时再从该类型完整渲染。共享证明项在审计展示中无需预先展开为字符串。
builder 的审计 cursor 同时记录新增 DSL 条目、错误和 trust；失败但仍 append 的
constant/function/axiom 条目不会变成成功证据，同名旧声明也不会被继承。
归纳类型的 family、constructor、recursor，以及 record 的投影都保留实际生成结果。
生成的 `#ensures` theorem 和接口访问函数列在所属 source 记录中。

接口的实际字段和访问函数全部通过后记为 `CHECKED_DEFINITION`。单个未命名的父字段叫 `super`，
具名父字段分别按角色名记录，后一个父记录的类型可以依赖已检查的前一个值。接口定理字段及其访问函数也记为
`CHECKED_DEFINITION`，对象的实际证明经检查后才记录为 `VERIFIED_THEOREM`。见[接口规律](checked-interface-laws.md)。
多个父记录缺少角色名、对象试图替换接口的派生成员、没有任何字段的接口和没有显式目标接口类型的对象均报错。失败处理记为
`FAILED`，尚未进入处理的声明为 `NOT_BRIDGED`。
对象 law 只有在实际证书和接口要求都检查后才记为 `VERIFIED_THEOREM`；未实现或错误的
proof member 记为 `FAILED`。
方法与值字段的子记录展示该成员对应的真实产物；父记录也保留完整产物，
汇总 core 数量时须按本次检查的 core 名去重，不能把父子引用算两次。

`introducedTrustEntries` 只表示本声明新引入的显式公理，不表示某 theorem 的最小公理依赖集。
整个 `CheckResult.trustEntries` 仍采用现有保守汇总。引用公理证明的 theorem 可以是
`VERIFIED_THEOREM`，其依赖公理仍由整体 trust summary 明示。

## 失败和覆盖范围

单个声明失败时，已经检查过的其它声明仍保留其真实证据；整个 check 有错误时仍不产生
`checkedProgram`，不能据部分成功记录运行程序。加载/解析/名称解析阶段提前终止时，
尚未进入 bridge 的入口声明标为 `NOT_BRIDGED`，不会伪造依赖证明记录。空文件没有声明记录，
需要调用者单独报告为空骨架，不能通过空集合推断已经证明。

每条记录收集该声明 bridge/builder 及随后可明确归属的 source 检查错误。已有模块级或
早期批量检查诊断仍在 `CheckResult.diagnostics`；带位置的诊断同时保留文件身份与行列，没有位置时不能猜测所属声明。
调用者必须同时检查整个 check 是否有错误，不能用声明状态代替模块成功判定。

这些记录本身不是全标准库证书账本；[全组检查命令](stdlib-check.md) 以普通入口逐文件汇总，并显式记录空文件。记录不改变导入图、未知包或循环策略。
只有实际到达并处理的 source 才有证据。接口 proof 字段的类型检查和对象实例的 law 证明
必须区分；父接口关系的 surface resolve 不构成 checked 继承证据。诊断、义务、显式公理和声明位置均携带来源。
标准库报告将仓库内路径统一为相对路径，JSON 的 `span.sourcePath` 与声明的 `sourcePath` 使用同一表示。

专属回归在 `src/test/kotlin/lymc/DeclarationEvidenceTest.kt`，覆盖依赖证明、source identity、
实际生成产物、同名失败、部分失败、公理、不支持接口的拒绝和未桥接声明。

## 工作体与公开证明附件

程序的调用对象由实际登记的代码和捕获环境确定。内核检查定理应用的每个实参。独立证明包可以为别的包的公开入口附上多条具名定理，导入者按作者和定理名引用。[三方示例](../../examples/program-contracts/README.md#第三方为已发布的工作体证明定理)

跨包陈述有关具体程序的定理时，提供方可显式公开一个指向实际计算的透明入口。发布器从受检公开项收集它用到的构造性 Prelude 声明，并随逻辑接口记录这些声明所属的公开包和引导摘要。独立作者凭提供方接口证明定理，第三方凭提供方和作者各自的接口组合结论。换用同类型的另一工作体必须重新满足相应命题。[第三方证明客户](../../examples/program-contracts/README.md#第三方为已发布的工作体证明定理)

| 义务 | 如何产生与使用 |
|---|---|
| 已声明的回调正常后件 | 闭包创建点在实际工作体和捕获环境上证明 `LinkedValueLaw`。生成的 `receiveSpecifiedClosure` 将该附件用于本次创建的代码、环境与后件。错误返回值、错误字段和缺少逻辑捕获都能在源码处暴露。正反例 |
| 结构式 WLP | 客户端按需要将 `checkedStructuralWorker` 应用于公开代码，提供机器、捕获、策略、后件、初态、原子步唯一性及该工作体的结构前提。普通闭包创建省去这次定理实例化，按实际依赖加载结构规则的独立模块。独立例子 `readerWorkerAt` 用实际捕获的值证明返回后件。[源码](../../tests/fixtures/program-contracts/models/deployed/Call.lymx) |
| 分支、递归、范围与工厂 | 受检定理附于实际代码、分支或工作体。索引读取的权限由本次登记的调用和真实前缀提供，递归返回从实际调用的 `Returns` 及退出堆的字段读取恢复原调用栈。工厂等式绑定实际实现及参数。LymStdlib 的 `lym.program.semantics.observation` 提供观察实际返回与字段值的通用定理。 [范围规则](../../prelude/lym/program/semantics/callable/RegisteredAccess.lymx) |

[发布器](../../src/semantics/src/main/kotlin/lymc/installation/WorkerEvidence.kt)为进入逻辑接口的公开计算入口记录实现摘要。它从实际工作体和登记的本地被调方出发，沿声明类型、定义体和证明依赖收集本地声明。遇到类的描述符、构造器或字段访问器时还要追到类声明，核对生成整个布局所需的类型。对规范名排序后，把层级、类型、定义、所需证明、私有类构造声明和所选方法的所属类及可见性一同计入摘要。即使某个字段未在工作体中读取，改变它的可见性也会改变摘要。原发布还固定公开布局、外部依赖和效果接口。普通客户无需取得这些程序的实现。

[单独导出的工作体](../../src/toolchain/src/main/kotlin/lymc/toolchain/WorkerAttachment.kt)包含所选顶层程序、实际调用的本地程序和全函数、闭包捕获、对应的证明及调用结构。附件列出所需公开类的规范名和重建位置。私有类以及要重建成员方法的类还需按原顺序提交构造声明。复核器从原导入创建独立事务，沿原声明顺序重建无需方法体的公开布局，按普通类安装规则核对其余类及其方法，重做程序对应检查和效果证明核验，从新登记的工作体重建计算入口，再核对类型、公开方程、契约与实现摘要。补证不向客户开放新方程。复核器拒绝无关布局和冒充公开类的私有声明。当前覆盖顶层程序及受检的互递归组、全函数、私有类，以及调用链中的非虚方法。依赖虚派发、提供方本地公理或其他未收录声明的实现还不能普遍交付。导出器先在只装入公开逻辑接口的会话中解码、核验待交付的选择，失败时保留原输出。复核结果不证明 JVM 制品与该实现一致。[命令与报告](../../tools/README.md#复核公开计算入口)

一个发布可以含多个源码模块。复核跨模块直接调用时，从重新检查的工作体读取实际执行目标，逐一定位其公开入口和发布记录，先核对被调实现，再组装调用者的代码表。核对后的程序只导入私有的链接环境。客户声明和证明检查仍使用各模块原来的可见范围。调用者的登记项、实参和实现摘要均须与原发布一致。缺少任一必需的代码行都会中止复核。若另一份计算入口只在静态前提中出现，报告沿该前提列出待核项，允许分次补入。[两种依赖的验收](../roadmap/v0.1.1/acceptance.md#同一发布内的跨模块调用)

[分别发布](../roadmap/v0.1.1/acceptance.md#分别发布的直接调用)时，源码检查和接收方复核使用相同的发布身份、契约与工作体检查。显式输入的实现只能对应实际引用的导入。只在独立的链接环境中合并已核对的代码，按各次引用的实际层级展开原环境中没有的外部定义和静态证明，检查展开前后定义相等，再按调用模块的环境检查计算入口。跨发布生成的入口保持不透明。每个私有定理的证明都来自重建时核对的证书。若引用没有提供证明的私有定理，检查会拒绝。携带实现的源码请求单独检查，不影响普通项目的模块复用。见[多态全函数与外部定理的核验](../roadmap/v0.1.1/acceptance.md#跨发布调用中的私有泛型函数和证明)。

[外部工作体](../../src/semantics/src/main/kotlin/lymc/installation/WorkerDeployment.kt)引用私有归纳类型时，根据已核对的实现选出构造器、投影或递归子所属的完整声明组和所需类型。构造器的类型若依赖私有定义，还要沿定义的类型和方程追踪其他归纳族。投影按依赖顺序给出完整归纳组和有定义体的透明定义，拒绝新增公理、裸签名和注册请求。内核在同一个事务中检查这些声明和计算入口，保留原有的形成和严格正性检查。这些类型不登记为调用方的本地名字、导出或实现声明，公开入口也不增加可展开的方程。同一模块的后续入口可复用已核验的类型。决定展开哪些私有项时始终以模块最初的导入为准，以保证单独交付某个入口也能重现同一实现摘要。[三次独立发布](../roadmap/v0.1.1/acceptance.md#跨发布调用中的私有归纳类型)

[证明依赖报告](../../src/semantics/src/main/kotlin/lymc/installation/TheoremEvidence.kt)沿提交的证明项和私有辅助声明追踪实际引用。证明检查时只恢复所需的公开签名和获准展开的等式。生成报告时，已由同一发布接口重建的声明沿该接口继续追踪。例如，字段地址访问器在证明作用域只需签名时，仍可核对从公开布局生成的定义及其依赖。检查器不会因此向证明开放隐藏方程。只有签名、尚无受检定义的公开函数仍列入 `opaqueDefinitions`，不能通过完整性检查。

[本地逻辑依赖](../../tests/fixtures/proofs/worker-evidence/helpers/nested/Proofs.lym)按原受检顺序随工作体提交，包括类型别名、命题定义和定理的完整证明。实现摘要区分纯程序、有状态程序、逻辑定义、定理和生成声明并记录可见性。即使核心项相同，也不能用定义替换程序或定理。复核器拒绝裸签名、本地公理、策略入口及没有被引用的证明。遇到已发布的逻辑声明，还要比对原签名与公开方程。只有同一发布已固定签名的定理才能消去外部待补项，私有辅助名称不会加入客户环境。单独附加的定理也须独立通过检查。

[归纳族回归](../../tests/fixtures/proofs/worker-evidence/families/nested/Families.lym)需要公开和私有记录、带索引的向量以及一组互归纳类型。签发时沿受检递归子的族列表选取整个声明组，追踪所有构造器的类型依赖，包括未实际构造的分支。实现摘要还固定声明组与构造器的顺序、参数边界、投影、可见性和擦除位置。复核器通过普通归纳声明安装流程重新检查正性、形成规则和各构造器，再生成递归子和投影。发布接口可见的部分还须与原接口逐项相符。公开类的字段类型若依赖这些声明，在重建布局前先检查相应声明。额外夹带的归纳族会被拒绝。

[成员方法回归](../../tests/fixtures/proofs/worker-evidence/members/nested/Members.lym)同时需要纯方法与有状态方法。签发时先将每个有状态方法与对应证明配对，再只保留实际用到的方法。复核时在所属类的作用域重建接收者和私有字段权限。公开类的构造参数、字段和可见布局必须与原接口相符。若原接口只公开构造签名，复核仍需按附件中的实现构造类并比对实现摘要。客户始终只获得原接口授予的访问权限。

公开子类的父类初始化方程在接口中只保留签名。需要这类布局的工作体随附件提交子类的原始构造参数及其依赖。复核时按顺序重建父类初始化方程，公开部分与原接口逐项比较，构造时传给父类的实参还须与实现摘要一致。[异常子类回归](../roadmap/v0.1.1/acceptance.md#递归的异常出口和处理器)

[互递归读写证明](../../src/semantics/src/main/kotlin/lymc/installation/MeasuredGroupAccess.kt)与完成证明共用登记顺序、调用句柄、度量及严格下降证据。只有需要跨成员证明的范围进入同时归纳命题。每条边先按被调成员选出假设，代入实参和静态前提，再核对读、写范围。附件保存各成员的归纳步，接收方重新建立整个归纳和每个入口的结论。链接按实际登记表提供全组选择证明，未参与范围证明的成员也须在原位。

互递归的交付单位与登记单位相同。只要到达一个成员，整个组都要按原顺序登记，包括没有直接调用边的成员。实现摘要同时记录组边界和成员次序。复核复用[源模块回放](../../src/toolchain/src/main/kotlin/lymc/toolchain/ModuleChecker.kt)的组安装路径，逐条核验调用、对应的证明和实际实参。未声明终止的组仍可发散。`#nothrow` 仅约束异常出口。[回归](../roadmap/v0.1.1/acceptance.md#互递归登记与终止证据)覆盖多成员正常退出证明、带度量的自递归和双向严格下降。

[下降子句](../../src/semantics/src/main/kotlin/lymc/sir/EffectRecursionOrder.kt)在[重放编码](../../src/toolchain/src/main/kotlin/lymc/toolchain/ReplaySirCodec.kt)中用 0 表示未指定，用 1 加一个核心项表示自然数度量，用 2 加形参位置、闭合关系和入口见证表示关系下降。复核器在原参数和静态前提的作用域中[检查见证](../../src/semantics/src/main/kotlin/lymc/installation/WorkerInduction.kt)，即使没有递归边也要通过。每个调用点另按解出的实参验证下降。完成证明和访问证明使用同一形参投影和顺序。访问证明的[归纳步骤](../../prelude/lym/program/semantics/callable/LinkedWorkerAccess.lymx) `linkedRankedWorkerAccessStep` 以任意上界为参数。调用时按被调成员的实参取得更小的归纳结论，再用登记的工作体选择证明把工作体的访问界转给实际调用。它约束任意有限前缀，不需要先假设调用返回。

[登记调用的访问证明](../../src/semantics/src/main/kotlin/lymc/installation/EffectCallAccessProof.kt)先分别绑定工作体的各个实参和前提，再绑定入口冻结的字段选择值。只有进入实际调用才打包实参。因此[独立入口](../../src/semantics/src/main/kotlin/lymc/installation/EffectLinkContracts.kt)与普通调用都按原顺序逐项应用该证明。无参入口也无需额外传入空包。见[多实参、静态前提和冻结选择值回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt)。

跨成员组的 `termination` 附件携带每个工作体的归纳步骤。安装时的[整组归纳](../../src/semantics/src/main/kotlin/lymc/installation/MeasuredWorkerGroup.kt)固定同一组调用句柄、代码表和注册表。每个成员的工作体按自身引用的顺序取用句柄，选择证明始终按声明顺序排列。[完成条件](../../src/semantics/src/main/kotlin/lymc/installation/MeasuredGroupCompletion.kt)另外指定各成员的入口和退出谓词。对每个上界 `n`，归纳命题是所有成员在严格小于 `n` 的实参上调用完成的合取。自然数组按[阶段秩](../../prelude/lym/math/nat/recursion/Phase.lymx)比较，关系组按成员各自的参数位置取值，并按同一闭合关系比较。[`linkedRankedWorkerStep`](../../prelude/lym/program/semantics/callable/LinkedWorkerCompletion.lymx) 按本次调用时的注册表查找已选工作体，用实际入口堆证据和更小的整组结论执行该成员的步骤。各成员可有不同的参数包和依赖结果。核验器用 `wellFoundedRec` 重新构造整组证明。每个成员的入口要提供实际秩及其可达性见证，自然数秩的见证来自 `natAccessibility`。最后的 `$termination` 定理保留工作体选择和入口条件，不再假定递归调用完成。每个步骤、整组证明和各成员结论都须经 kernel 检查，任一失败则整组不能安装。
