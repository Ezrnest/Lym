# 本机已检查模块工件

编译会话保留成功安装的模块。在新进程中，检查器可从经过认证的本机记录恢复模块并重新核验证据。它先读取当前源码、项目清单和名字作用域，再决定哪些工件可用。`--cold` 关闭本机工件读取和写入。[编译会话](compiler-sessions.md) · [项目与命令行](project-cli.md)

## 身份和认证

模块身份绑定源码修订、提供方、工具链和检查策略。逐声明证明组另外核对本次查询的名字、候选集、已展开方程和证据的信任依赖。恢复时的证据仍须在当前提供方环境中安装。损坏、来源不匹配或不兼容的本地记录只会使当前请求从源码重新检查。[跨进程模块恢复](logical-bootstrap.md#跨进程模块恢复) · [恢复回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/ModuleReplayCacheTest.kt)

## 定理的上下文参数

带 `context` 的定理附带只用于逻辑调用的参数签名。声明、构建快照和逻辑接口使用同一套检查，按核心类型逐个核对参数。声明中的泛型前缀和参数名数目还要与源码绑定一致。定理不能借签名成为可执行入口、策略或带前置条件的普通程序。直接调用记录所读签名，修改上下文位置会使相关证明重新定型。旧接口未记录这些位置，使用省略写法前须重新发布。 [跨包回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/TheoremContextTest.kt)

## 构造器的源码签名

发布、导入和本机快照重放都检查[构造器参数](../../src/toolchain/src/test/kotlin/lymc/toolchain/ConstructorInputsTest.kt)。检查器从已安装的归纳声明读取统一参数数目和构造器签名的总长度。记录的统一参数之后全是字段。其他归纳族可以先绑定构造器自己的参数，不能把幽灵字段划进这个前缀。所有剩余字段组成一组。零字段构造器给出值。旧库若未保存非空字段的分组，需要用当前工具链重新发布并更新客户固定的摘要。

例如 `case send<k: Nat>(payload: A)` 和 `case send(k: Nat, payload: A)` 可以共用同一个核心类型。两者分别要求 `send<Bool, 4>(true)` 和 `send<Bool>(4, true)`。这个边界以及回调字段内部的箭头分组由发布者提供，随公开接口一起参与摘要。替换提供方时要重新核对客户的实际调用。

## 证明搜索的声明依赖

直接逻辑类型和项组成的定理可以逐条恢复。显式 `@solve` 和 `@apply` 读取当前词法层的有序候选，局部假设由原文确定。读到规则组还需记录组身份、成员顺序和每个成员的签名，连同失败的尝试展开过的方程一起核对。只看成品证书中的定理会漏掉原先未匹配、换库后能更早命中的候选。未启用的另一个组不会单独使该记录失效。

直接调用已发布的 `@tactic` 时，记录选中入口的受检实现段，包含可执行的私有定义及其对外引用。其余入口不参与摘要。策略执行期间继续记录实际展开的公开方程，包括客户传入的闭合配置和策略自行读取的默认值。实现段内部的名字不进入客户的读取记录。局部证据参数由原文固定。尾随证明块和策略实际读取的输入共同决定定理的依赖。策略的上下文参数和显式参数由同一次调用定型。缺少独立实现段时仍回到源码检查。[策略实现和配置回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/PublishedTacticReplayTest.kt)

定理用到用户定义的归纳族时，按[完整声明组](../roadmap/v0.1.1/acceptance.md#互归纳声明的替换)核对。构造器、消去器和投影的类型会指回所属族。记录同组成员的次序、全部签名、隐式参数、幽灵字段、可见性和实际消去权限。即使证明只选中了第一个构造器，也要核对同组其他构造器。值和类型别名涉及这些族时仍按源码检查。

[嵌套证明块](../../src/toolchain/src/test/kotlin/lymc/toolchain/NestedProofReplayTest.kt)中的 `when`、`@induct`、`@have`、`@onGoal`、`@first` 和 `@sequence` 与外层定理共用读取记录。分支可使用直接的逻辑项，包含函数抽象、依赖函数类型、局部值、二元组拆解和带证明的 `check`。`withContext` 中激活实例时，即使未能选出唯一的构造函数，也要记录候选。见[上下文策略的换库对照](../roadmap/v0.1.1/acceptance.md#局部证据与策略配置)。按当前族解析的构造器按族身份核对，普通拼写继续按词法作用域核对。失败分支的查找结果即使为空，也能影响下一次选择。重放的单位仍是整条声明，没有单独保存分支内的局部证据。见[多动机证明的换库对照](../roadmap/v0.1.1/acceptance.md#嵌套证明块的声明依赖)。

在定理的直接调用中，可用 `context` 参数或只含绑定和 `instance` 的 `withContext`。提供方可见的父角色与普通字段可能具有相同的签名。每次实际搜索都重取所访问记录的有序父角色，包含原先没有路径的记录。直接读取字段则只核对投影及对应的受检访问器。即使没有导入记录名，也会跟随候选类型核对输出参数位置。名义类布局和额外转换等查询仍保留源码检查。[换库对照](../roadmap/v0.1.1/acceptance.md#字典查找的声明依赖)

[调用候选](../../src/toolchain/src/test/kotlin/lymc/toolchain/CallBindingReplayTest.kt)按名字、运算符和接收者分别取回。参数分组不匹配可能在定型实参之前排除一个备选证明。此时也要记录查询过的函数和值。写 `Box(f)` 时还要核对主构造器的字段分组。换库后若 `f` 的参数由两次调用改为一次传齐，原先失败的证明就可能优先入选。前缀和中缀使用各自的规范名。[本地和导入的自定义运算符](../../src/toolchain/src/main/kotlin/lymc/toolchain/OperatorImports.kt)按可见范围固定符号、结合方式和优先级。包内或导入的语法变化会让未编辑的客户重新解析并核对依赖的证明。旧版含自定义运算符的库需要重新发布，以补齐语法信息。[跨库和缓存测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/ImportedOperatorTest.kt)

布尔比较的命题解释依赖公开反射证书中的关系。直接返回命题的运算符依赖所选关系，执行判定时还记录按成员名查得的判定候选。接收者查询按成员名、实参数量和属性或方法区分，沿用源检查中省略上下文参数的规则。若 `box.op(n)` 来自函数字段，此前未找到扩展函数这一结果也要复查。另见[半环策略的换库验收](../roadmap/v0.1.1/acceptance.md#多项式策略的替换)。

检查策略和 Prelude 由外层身份固定。无法复现查询或涉及尚未记录的上下文时，按源码重查。恢复成功仍须把原证明交给当前环境重新核验。[依赖记录](../../src/toolchain/src/main/kotlin/lymc/toolchain/ProofGroupReplay.kt) · [有序搜索与方程变化](../../src/toolchain/src/test/kotlin/lymc/toolchain/RuleGroupTest.kt)

`@rewrite`、`@rewriteBack`、`@simpOnly` 及 `@simp` 还可能按完整身份查询可见性。例如 `@simp()` 要求当前文件能看到 `lym.logic.iffRefl` 才能闭合自反的 `Iff`。这些查询按实际询问的名字记录可见与不可见两种结果，保留别名下的同一声明可以重放，撤掉唯一的重导出会触发重查。[简化和重导出](../../src/toolchain/src/test/kotlin/lymc/toolchain/ScopedSimplificationTest.kt)

## 普通函数身份迁移

普通顶层函数从首个声明起使用包含规范化参数签名摘要的身份。相同包与源码名下，增加另一个重载不会重命名原函数。导入和重导出按源码名保留候选，选中后的调用、派生证书和 JVM 链接都绑定完整身份。候选集合或契约变化仍会影响客户检查与接口摘要。[签名编码](../../src/frontend/src/main/kotlin/lymc/frontend/SourceCallableSignature.kt) · [公开名称解析](../../src/toolchain/src/main/kotlin/lymc/toolchain/LogicModuleScope.kt)

从使用短名身份的工具链升级时，按依赖顺序从源码重新发布逻辑接口和配套 JVM 实现，更新选用的摘要并重建客户。旧逻辑库及本地快照的格式会被拒绝。本机模块与证明组缓存失效后由源码重建。检查器不会按短名猜测旧链接指向哪一个重载。[逻辑库格式](../../src/toolchain/src/main/kotlin/lymc/toolchain/LogicLibraryCodec.kt) · [安装版独立链接检查](../../tools/check_installed_toolchain.py)

## 恢复边界

允许恢复时，系统先暂存本地记录。在发布边界核对当前源码和取消状态，通过后才提交。失败或取消保留已完成的发布。外部客户选择已签发的薄接口及文件摘要；本机工件、私有证明归档、公开接口和目标实现各自有明确的入口。[三种逻辑工件的使用](logical-bootstrap.md#独立发布与无源码导入) · [分别发布接口与实现](kotlin-library.md#分别发布接口与实现)

## 返回回调的发布与重放

回调的公开返回类型只给出每层的参数和结果。工厂还要证明本次交回的句柄确实可以按该类型调用。[公开接口](../../src/toolchain/src/main/kotlin/lymc/toolchain/LibraryInterfaceCodec.kt)记录已核验的返回层数。直接构造闭包时可以额外保证构造完成且堆不变。转发工厂可以只保证最后一层的正常返回值满足所列后件，前面的调用可以有自己的效果。

[本机重放](../../src/toolchain/src/main/kotlin/lymc/toolchain/ModuleReplayCodec.kt)分别保存可调用性和末层值后件的证据。每一层都从实际入口的登记表取证。最后的调用使用本次参数和实际返回值，工作体的公开后件须通过捕获和参数的适配。删去所需的值证明，或者将它换成同一函数的不抛出证明，都会在[重放检查](../../src/toolchain/src/test/kotlin/lymc/toolchain/PublishedClosureDepthTest.kt)中失败。

## 普通函数调用方的增量恢复

部分 `#nothrow` 提供方的私有工作体改动后，客户可在当前提供方环境中重放保存的证明。客户定型、生成证明义务和写缓存的工作量可以降为零。扩大公开权限、改变读取的方程、增加名字候选或改变实际使用的公理时，受影响的证明重新检查。链接和运行使用本次选择的实际实现。[冻结字段范围的双模块实验](../../tests/fixtures/program-contracts/incremental-fields/README.md)
