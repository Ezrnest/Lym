# 本机已检查模块工件

编译会话保留成功安装的模块。在新进程中，检查器可从经过认证的本机记录恢复模块并重新核验证据。它先读取当前源码、项目清单和名字作用域，再决定哪些工件可用。`--cold` 关闭本机工件读取和写入。[编译会话](compiler-sessions.md) · [项目与命令行](project-cli.md)

## 身份和认证

模块身份绑定源码修订、提供方、工具链和检查策略。逐声明证明组另外核对本次查询的名字、候选集、已展开方程和证据的信任依赖。恢复时的证据仍须在当前提供方环境中安装。损坏、来源不匹配或不兼容的本地记录只会使当前请求从源码重新检查。[跨进程模块恢复](logical-bootstrap.md#跨进程模块恢复) · [恢复回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/ModuleReplayCacheTest.kt)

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
