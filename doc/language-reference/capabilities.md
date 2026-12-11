# 语言支持范围与限制

v0.1.0 以独立 JVM 产物验收程序的运行行为。参考执行和单次运行认证属于暂停范围。语言的静态证明、契约、模块签发及独立转换核验继续使用受检定义。

v0.1.0 新链支持在普通非虚工作体上检查 `#ensures throws`。异常后件使用进入工作体时的 `old` 值、实际逸出的对象和该出口的堆。具名调用按实际退出选择后件，处理器可以用已签发的异常后件证明自己的返回值与状态。局部重放重新核验工作体证书，薄接口携带供独立调用方使用的签名。可抛异常的一等回调还需要相应的工作体和出口证据。 [安装版复验范围](../../tools/README.md)

普通源码可创建带依赖参数和结果类型的闭包，存入字段、复制并调用。空参数闭包写作 `fun(): T #nothrow`，用 `f()` 调用。声明 `fun(Unit): T #nothrow` 的闭包需要传入一个实际参数。JVM 上通过副本可以观察到同一次捕获的对象写入。两个普通工厂可以分别发布，由无源码的客户端链接并调用。依赖生成器通过字段重入的 JVM 用例保留计数和未写字段。若父类方法与覆写把实参原样传给不可变字段中的回调，经父视图调用会选中实际接收者分配时登记的句柄。普通父视图的直接读写通过实际分配中的字段键定位，对同一对象的别名可读到该次写入。[父视图下的两个实例](../../examples/modules/hybrid-computation/surface/ForwardedVirtual.lym) · [工厂与生成器示例](../../examples/modules/hybrid-computation/README.md#高阶工厂与生成器)

v0.1.0 的泛型生成器可从当前对象的字段读回闭包，按自然数递归构造 `Vec<A,n>`。移走提供方源码后，客户能对任意元素类型转发依赖长度和 `#nothrow` 保证。种子取 17、长度取 3 时，实际 JVM 返回三个 17 和调用计数 4。对任意种子证明全部元素、累计调用次数和备用字段的完整契约，以及覆盖字段后组合两个有界回调的读写与结果保证，均留待后续验收。[v0.1.0 原样生成器及独立客户](../../examples/modules/hybrid-computation/README.md#高阶工厂与生成器)

程序闭包可以返回新创建的程序闭包。工厂可以在工作体中直接写嵌套 lambda，也可以调用具名创建函数。用同一个工厂先传入左侧单元、再传入右侧单元，两次返回的闭包分别更新各自的单元；复制第一个闭包后，副本继续更新左侧。链接器解析内部创建位置，运行时保存实际捕获。 [返回闭包的工厂](../../examples/modules/hybrid-computation/surface/ReturnedClosure.lym)

当外层工厂返回一个创建闭包的函数时，调用方可以连续写出 `f = factory()`、`g = f(cell)` 和 `r = g(29)`，并用 `g` 的返回保证证明 `r == 29`。证据绑定两次创建选中的工作体、实际传入的 `cell` 和返回后的登记表。提供方可分别发布工厂和包装函数，调用方从两份接口核对这一推导。当前自动证明处理连续的两次创建，内外闭包的原生签名层级与异常类型须相同。[普通调用与转发](../../examples/modules/hybrid-computation/surface/ReturnedFactoryCheck.lym)

共同计算的数组模型保留受检下标、数组长度、槽位保持和别名证明。标准 `MutableArray` 提供长度与索引范围属性。 [当前索引接口](../stdlib/conditionals-and-indexing.md) · [槽位工作体证明](../../prelude/lym/program/semantics/IndexedWorker.lymx) · [后续源码场景](../roadmap/unified-computation-design.md)

带返回保证的回调可以接收 `Nat` 并返回 `Type 1` 中的 `Box<n>`，也可以接收高层参数并返回 `Nat`。去掉保证后仍可调用原来的闭包，独立客户端可从已发布工件恢复这两种签名。低层签名的工厂捕获高层值时，发布的入口证明也保留实际登记和调用所在的层级。低层的 `Nat → Nat` 回调可在较高层的续体中调用。续体用该次调用的保证核验 `reply == n`，再返回含 `Box<reply>` 的高层结果。工厂与调用方可以分别编译。[高层续体](../../examples/modules/hybrid-computation/surface/OpenRankedReturn.lym) · [两种签名的普通源码](../../examples/modules/hybrid-computation/surface/MixedRankReturn.lym)

本页按主题列出工具链接受的源码和执行方式。语法、作用域和检查细节见 [语言参考目录](README.md)。

| 领域 | 支持范围与限制 |
| --- | --- |
| [源码与模块](04-source-files-packages.md) | `.lym` 和可选 `.lymx` 共用检查链，`.lymx` 函数按 `total` 检查。包支持显式源码根、导入别名、公开重导出和可见性。工具链可复用同一会话的检查结果，也可恢复有效的本机模块工件。 |
| [类型与层级](06-types-and-propositions.md) | 支持 `Type u`、`Sort u`、泛型、依赖参数和类型实参占位 `_`。无法从实参或预期类型求解的层级须显式给出。 |
| [归纳与匹配](13-formal-declarations.md#136-匹配与结构递归) | 支持归纳定义及高阶字段消去。值和证明可用嵌套构造器、整体别名和字段 `_`，值分支还可使用布尔守卫和绑定一致的顶层备选。固定与复合索引使用转换证书。 |
| [递归与终止](08-effects-purity-termination.md#81-结构递归) | 具名部分递归使用实际登记的工作体。多个实参按声明顺序打包，后续参数及结果类型可依赖前面的实参。普通回调可声明同样的依赖参数列表，调用时逐项检查。函数名用于回调位置时，生成的闭包调用原工作体并捕获所需的登记实例。独立客户可以在同一控制区调用公开异常载体不同的已发布具名入口。处理器接收实际异常和该次调用留下的堆。组合正常后件时使用该次调用的受检结果。自递归和异签名互递归的调用共享调用方的堆。独立发布的工厂可返回调用提供方私有递归函数的闭包，包括提供方内异签名的互递归组。要求终止的自递归可用结构下降、`Nat` 度量或用户关系证明。同文件 `mutual` 组用 `Nat` 度量和组内阶段检查纯函数的互递归。[依赖参数与异常](../../examples/modules/hybrid-computation/surface/RecursiveArguments.lym) · [跨库工厂](../implementation/kotlin-library.md#运行布局与跨库调用) |
| [等式与证明](11-proof-language.md) | 支持一般 Sort 等式、`HEq`、依赖转换、量词、显式判定和 checked `rewrite`、`simp`。源码 `@tactic` 可按实际目标和局部事实生成分步计划。 |
| [商类型](06-types-and-propositions.md#610-通用商类型) | 支持任意关系取商、带相容性证明的提升和向命题的归纳。商等式公理沿显式导入记录。 |
| [接口与上下文](13-formal-declarations.md#138-context-参数与-lexical-context) | 接口可声明方法、字段和 law，并继承多个父接口。词法 `withContext` 可以提供接口值和启用实例构造规则。 |
| [受控转换](16-elaboration.md#1621-隐式参数与受控转换) | 源类型的公开接口可携带单步值实参、类型或调用头投影。额外值转换可用 `withContext` 启用。编译器按实际类型和角色查找。 |
| [表达式](07-expressions-statements.md) | 检查值和命题上下文中的字面量、运算、接收者、lambda 及共同分支结果。综合不出依赖匹配结果时，可加预期类型或显式返回族。 |
| [文本与集合](../stdlib/README.md) | 字符与文本使用 UTF-16 码元。库提供带位置的 UTF-8 解码、UTF-16 分块校验、列表、范围、`Option`、`Result` 和定长数组。扩展库提供不可变映射、集合及带有序和排列证书的归并排序。 |
| [函数与回调](08-effects-purity-termination.md#83-错误类型与调用) | `#pure`、`#terminating`、`#nothrow` 分别检查，`#total` 要求三项保证。裸箭头表示全函数。原生函数类型保留。一元 `#nothrow` 闭包支持依赖返回值及工厂的静态调用前提。可抛异常的一等回调的历史 JVM 用例覆盖实际异常载荷和抛出后的堆。工作体可证明正常返回时的 `#ensures`，覆盖多参数依赖返回、先写字段再返回，以及一支返回、另一支写入后抛出。闭包可保留该保证或按同一实例赋给普通回调。普通调用方可以在工厂发放的实例上核验返回断言，不同形参可接收独立发放的实例或同一实例的副本，后续调用可使用前一次返回值，还可把入口条件转交给另一普通函数。工厂和转发函数可分别发布，客户端可从工件核对入口证据并调用提供方的工作体。历史 `#ensures throws` 用例在写入后抛出的处理器中使用实际异常对象和字段退出值证明 `#requires static`。[数组写后读](../../examples/modules/hybrid-computation/surface/SlotReadBack.lym) |
| [规格](10-contracts.md) | `#requires` 和 `#ensures` 分别约束实际调用和成功结果。允许动态判定的 `.lym` 调用可运行已绑定的前提判定。`#requires static`、`.lymx` 及逻辑位置须提供静态证据。局部 `check` 和分支事实可提供证据。递归调用逐次检查实际前提和所声明的下降条件。 |
| [字典方法契约](../implementation/checked-interface-laws.md#带契约的方法值) | 受检 `interface` 方法值可携带依赖于实际接收者和实参的前提、成功证据及异常上界。字典适配核对实现前提、成功保证和异常类型。 |
| [类与引用协议](09-state-heap-snapshots.md#普通类的父视图) | 普通类支持类体和单继承。父视图和受支持的非泛型引用协议视图保留对象身份。普通父视图支持直接字段读写、字段权限和源字段后置条件。固定类参数的 `#nothrow` 虚方法在构造时登记闭包，接受零参数和依赖实参。绑定方法保留实际接收者。覆写可访问自己的字段、用局部实参调用父实现。独立客户可按父视图使用公开读写范围，并在处理器中核对抛出前的写入。虚调用回归 |
| [字段读写范围](08-effects-purity-termination.md#87-对象字段的读写范围) | 直接函数可声明字段范围。 |
| [内置 `#` 规格](14-ebnf.md) | 函数、方法、可调用类型和循环可用各自支持的 `#` 子句。|
| [状态与循环](09-state-heap-snapshots.md) | 普通 `class` 的别名共享可变字段。`#reads` 和 `#modifies` 约束访问范围，`#noescape(c)` 约束对象发布。嵌套 `while` 和 `for` 检查各自声明的不变式、下降及退出规格。 |
| [异常与实参](19-diagnostics-trust-build.md) | `throw`、`try/catch/finally` 和 `#throws` 表达语言级错误。v0.1.0 命令行入口接受零参数或一个 `List<String>`。JVM 回归区分正常返回和逸出错误，并检查处理器接收的异常对象及其可见的写入。 [语言错误规则](08-effects-purity-termination.md#83-错误类型与调用) |
| [数值与词法](../stdlib/numbers.md) | `Nat` 和 `Int` 使用精确整数。`UInt16`、`Int32` 和 `Int64` 提供同宽运算与受检溢出接口。`Float64` 提供 binary64 运算及显式转换。十进制字面量和库中的 ASCII 前缀解析各有检查规则。 |
| [执行与擦除](18-erasure-semantics.md) | `lymc` 编译程序与其可执行依赖，`lym` 执行已有 JAR。`--emit-kotlin` 和 `--classes` 选择其他编译产物。写出产物前独立核验转换。 |

后续设计与验收条件见 [统一契约系统](../roadmap/unified-contract-system.md) · [值与引用语义](../roadmap/value-reference-semantics.md) · [路线图](../roadmap/README.md)。
