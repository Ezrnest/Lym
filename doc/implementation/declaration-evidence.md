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

接口的实际字段和访问函数全部通过后为 `CHECKED_DEFINITION`。law 是依赖证明字段，单继承的
`parent` 字段及其访问函数同样属于接口的 checked 定义。接口 law 记录为 `CHECKED_DEFINITION`，
对象的实际证明经检查后才记录为 `VERIFIED_THEOREM`。见 [checked interface law](checked-interface-laws.md)。
多继承、接口默认 body、没有任何字段的接口和没有显式目标接口类型的对象均报错。失败处理记为
`FAILED`，尚未进入处理的声明为 `NOT_BRIDGED`。
对象 law 只有在实际证书和接口要求都检查后才记为 `VERIFIED_THEOREM`；未实现或错误的
proof member 记为 `FAILED`。
formal function/context value 子记录展示该成员对应的真实产物；父记录也保留完整产物，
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

程序的调用对象由实际登记的代码和捕获环境确定。编译器为该代码产生的定理以 `WORKER_THEOREM` 登记，键包含声明身份、可选的构造分支和受检结论的命题族。内核仍检查定理应用的每个实参。独立证明包可以为别的包的公开入口附上多条具名定理，导入者按作者和定理名引用。[三方示例](../../examples/modules/hybrid-computation/user-proofs/src/)

跨包陈述有关具体程序的定理时，提供方可显式公开一个指向实际计算的透明入口。发布器从受检公开项收集它用到的构造性 Prelude 声明，并随逻辑接口记录这些声明所属的公开包和引导摘要。独立作者凭提供方接口证明定理，第三方凭提供方和作者各自的接口组合结论。换用同类型的另一工作体必须重新满足相应命题。[三方发布与拒绝例](../../examples/modules/hybrid-computation/README.md#第三方为已发布的工作体证明定理)

| 义务 | 如何产生与使用 |
|---|---|
| 已声明的回调正常后件 | 闭包创建点在实际工作体和捕获环境上证明 `LinkedValueLaw`。生成的 `receiveSpecifiedClosure` 将该附件用于本次创建的代码、环境与后件。错误返回值、错误字段和缺少逻辑捕获都能在源码处暴露。正反例 |
| 结构式 WLP | 客户端按需要将 `checkedStructuralWorker` 应用于公开代码，提供机器、捕获、策略、后件、初态、原子步唯一性及该工作体的结构前提。普通闭包创建省去这次定理实例化，按实际依赖加载结构规则的独立模块。独立例子 `readerWorkerAt` 用实际捕获的值证明返回后件。[源码](../../examples/modules/hybrid-computation/src/deployed/Call.lymx) |
| 分支、递归、范围与工厂 | 受检定理附于实际代码、分支或工作体。索引读取的权限由本次登记的调用和真实前缀提供，递归返回从实际调用的 `Returns` 及退出堆的字段读取恢复原调用栈。工厂等式绑定实际实现及参数。[范围规则](../../prelude/lym/program/semantics/callable/RegisteredAccess.lymx) · [返回观察](../../prelude/lym/program/semantics/observation/ObservedFieldReturn.lymx) |

接口从选定的程序和证明出发，沿声明类型与证明依赖收集附件。若涉及同一创建点的实现参数，接口还核对程序与定理实际引用的共同声明。旧工件保留原有 WLP、正常后件、分支、索引和工厂标签的解码方式，恢复时仍须通过工具链与摘要核验。旧正常后件根据其原创建序号定位已发布代码，随后按受检的结论恢复。源码自动化能合成若干已知堆操作和递归形状的证据；其他推导可在库中写为独立定理，显式提供自己的前提。[接口收集](../../src/semantics/src/main/kotlin/lymc/installation/PublishedModuleInterface.kt)
