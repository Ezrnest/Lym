# Checked 异常的降低与认证

`throw`、`try/catch` 和可能失败的调用降低为普通 checked 定义。前端选择控制流与错误表示，kernel 检查构造、匹配、递归及其证书。语法和调用规则见 [异常表达式](../language-reference/07-expressions-statements.md#712-throw-与-trycatch) 与 [错误类型与调用](../language-reference/08-effects-purity-termination.md#83-错误类型与调用)。

## 错误接口与表示

直接调用可能抛出的函数时，核心结果类型是 `Result<A, E>`，其中 `A` 为成功值类型，`E` 从已检查的签名取得。普通函数公开默认的 `RuntimeException`，`#throws` 加入声明的业务异常子树。多个错误类型复用嵌套的 `Result` 表示备选载荷。前端和执行器按已检查签名记录的备选数拆解载荷，源码中显式返回的 `Result` 仍按普通数据处理。带状态的执行计划用同一上界检查实际退出。

标准异常以 `Exception(message: String)` 为根。前端通过受检父视图验证 `throw`、`#throws`、类型处理器和自定义前提失败。`RuntimeException` 及其内置子类和从 `Exception` 派生的业务异常都使用普通类的堆身份。`case failure: E` 从实际对象取得 `E` 视图，`failure.message` 读取继承的稳定字段。异常载荷优先进入类型相同的分支，也可保留共享父类视图。子类处理器用 `castView` 从实际堆位置核对动态类型。未匹配路径和重抛沿用原分配。结构化失败结果显示实际类及退出时的字段值。

程序回调 `fun(A): B #throws E` 把正常值和错误载荷作为执行计划的两个出口。调用回调时使用当前堆，错误保留已经完成的写入。接口记录中的方法投影与纯、可终止的抛错回调使用 `ExceptionCallbackResult<A, E, alternatives>` 标记异常出口和备选数。投影绑定到程序回调时先取得方法，再由回调执行计划按公开签名调用它。较小错误集合通过 checked 构造和消去提升到接口上界。裸箭头上的 `Result` 是映射返回的数据。 [异常载荷与方法包装](../../prelude/lym/program/exception/Basic.lymx) · [Result 源码](../../prelude/lym/core/Result.lymx)

Kotlin 调用签名直接返回成功值。已绑定的 JVM 异常和业务异常以原对象抛出和处理。受检分支的结果只经过同一运行表示的转发便成为函数出口时，Kotlin 直接在分支内 `return` 或 `throw`。源码显式构造的 `Result` 仍可作为运行数据传递和匹配。结构化执行接口根据入口的核验结果报告成功值和异常对象。参考执行按受检核心的出口和实际后堆认证。

[`Exception.message` 的存储](../../src/compiler/src/main/kotlin/lymc/translation/RuntimeTypes.kt)由标准异常类提供。中间表示保留最初声明该字段的类和该类内的字段序号。生成代码时从同一异常对象取消息，并检查它非空。子类在相同序号上可以有自己的字符串字段。把消息读取换成子类字段，在 [MIR 和 JVM 两层核验](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmExceptionMessageTest.kt)都会失败。动态除数为零的处理器也读到原前提声明的 `division by zero`。

筛选接收者重载时，前端只展开到参数绑定器，保留交给内核做定义相等检查的参数类型。程序回调签名内的类型标注使请求响应族在执行计划要求的层级上通过检查。

异常接口使用工具链随附的 checked 支持库。`Exception` 与 `RuntimeException` 在默认作用域可见，其他异常类遵循普通导入规则。跨模块调用沿用依赖排序、可见性及 checked 前缀快照，快照保留已检查的函数定义及异常接口。即使函数体只返回常量，调用方也依据声明检查处理器。依赖改动后的调用按新接口检查。 [编译会话](compiler-sessions.md)

[`LinkedComputation` 的异常参数](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramLinking.kt)描述代码表各工作体传递的异常。捕获全部异常的程序可以同时有 `#nothrow` 证明和承载 `RuntimeException` 的计算入口。签发时从受检工作体取得实际类型，无需传递异常时实例化为 `Nothing`。客户从已固定的计算入口取得该类型，另核对形参、结果和环境。复核实现时从重新安装的工作体重建同一入口。[带递归的处理器](../roadmap/v0.1.1/acceptance.md#递归的异常出口和处理器)

## 路径、状态与证明

每条路径有正常继续、异常继续以及适用的词法返回或循环出口。遇到可能失败的子表达式，前端绑定实际结果，再检查成功与失败分支。前面的数据操作依严格顺序完成。失败分支转向处理器或外围异常路径，并跳过后续实参、调用和语句。

处理器按源码顺序选择首个匹配的类型检查或无条件分支。部分覆盖保留失败分支，完整覆盖可消去相应逸出类型。失败继续传递实际可见状态，离开保护块后恢复外层词法作用域。失败赋值不生成该赋值的状态更新。处理器自身的失败交给外围处理。循环把异常离开和正常退出分开处理。回边所需的保持与下降证明仅属于实际回边，循环 `#exits` 属于交回循环后代码的出口。 [循环](checked-while.md)

结构递归通过原有归纳消去器及递归调用检查。递归调用按所调用定义的错误上界继续。`#requires` 仍按实际调用实例化。正常返回和处理器恢复后返回成功值时都核验 `#ensures`。层级、局部证据与对应的成功类型沿实际分支细化。

## 无异常保证与成功规格

`#nothrow` 在函数体的逸出路径全部处理时可以直接检查。显式写 `#nothrow by proof` 时，前端收集内部错误路径以建立实际结果的类型。证明块中的 `outcome` 是该次降低的实际结果，证明目标为 `outcome.isOk() == true`，前端直接引用 prelude 的 `Result.isOk`。内部错误集合为空时，证书使用空错误类型的 `Result`。成功投影 `resultSuccess(outcome, proof)` 通过普通匹配取原载荷，错误分支由证书排除。导出接口采用成功值的类型，调用位置按普通正常返回函数检查。

带潜在错误出口的递归计算可写成声明 `#throws` 的结构递归函数，再由具备输入前提的 `#nothrow` 包装函数排除错误。当前推断还不能同时确定递归体的内部错误集合并在同一定义中证明它不会逸出。

需要异常控制流的函数可用 `Subtype` 随正常载荷携带 `#ensures` 证书。前端导出普通数据结果，通过源码定理把内部证书关闭成关于该实际结果的条件规格 `resultOnSuccess(outcome, property)`。直接完成的函数可先检查其成功计算和后置条件，再按公开上界以 `Result.ok` 导出，两条路径提供同一形式的条件规格。该命题在 `ok` 时要求载荷满足规格，在 `err` 时为 `True`。若函数另有无异常证书，前端验证成功投影满足后置条件，并导出关于普通返回值的定理。

调用方拆解同一次计算得到的结果，用已验证的分支等式将条件规格应用到该次成功载荷上。发生错误时，这份成功事实不进入处理器。证明不会让数据侧重新调用生产者。`resultSuccess`、`resultOnSuccess` 和传递证据的定理都在源码中检查。 [结果定理](../../prelude/lym/collections/Result.lymx) · [异常载体](../../prelude/lym/program/exception/Basic.lymx) · [函数契约](function-contracts.md)

## 运行与验收

执行器求值同一 checked 定义。内部结果认证由 kernel 核验原入口应用与完整结果的等式，覆盖正常值和逸出错误。解码按已检查的入口接口区分正常值与实际错误载荷。JVM 入口用 `language error` 报告逸出错误并返回非零状态。显式返回 `Result.err` 的普通入口仍按数据结果显示。 [结果认证](checked-core-execution.md)

列表前缀示例在入口验证一次请求长度，再将证据交给内部函数供逐次访问复用。验收区分实际数据访问、索引检查和证明认证。 [列表前缀](../../tests/fixtures/language/checked-prefix-access.lym)
