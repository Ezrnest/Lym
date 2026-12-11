# 语言支持范围与限制

本页列出源码检查、证明检查及 JVM 执行的适用范围。各项的语法、静态判断及动态语义由对应章节规定。

## 声明、类型与证明

| 主题 | 支持范围 |
| --- | --- |
| [源文件与名字](04-source-files-packages.md) | `.lym` 与 `.lymx` 使用同一检查规则。`.lymx` 文件中的函数须满足 `#total`。包支持显式源码根、导入别名、公开重导出和可见性控制。 |
| [类型与层级](06-types-and-propositions.md) | 支持 `Type u`、`Sort u`、泛型、依赖参数及类型实参占位 `_`。不能从实参或预期类型确定的层级须显式给出。支持一般 Sort 等式、异质等式 `HEq` 及依赖转换。 |
| [归纳与匹配](13-formal-declarations.md#136-匹配与结构递归) | 支持归纳定义及高阶字段消去。值和证明可使用嵌套构造器、整体别名及字段 `_`。值分支还可使用布尔守卫及绑定一致的顶层备选。固定或复合索引的分支须满足相应的转换判断。 |
| [商类型](06-types-and-propositions.md#610-通用商类型) | 可按关系取商，按相容性证明提升函数，并将商的归纳结果限制在命题中。商等式的公理依赖通过显式导入记录。 |
| [证明语言](11-proof-language.md) | 支持量词、显式判定、受检的 `rewrite` 和 `simp`。源码 `@tactic` 可根据目标和局部证据生成分步计划。 |
| [上下文与接口](13-formal-declarations.md#138-context-参数与-lexical-context) | 普通接口可声明全函数签名和规律，实例为相应的依赖记录。接口继承和 `context val` 成员不在支持范围内。调用可显式传入 `context` 实参，或由 `withContext` 中的词法候选补齐。 |
| [受控转换](16-elaboration.md#1621-隐式参数与受控转换) | 源类型的公开接口可提供单步的值实参、类型或调用头投影。额外的值转换可用 `withContext` 启用。候选按源类型与所需角色解析。 |

## 函数、状态与契约

- **函数与递归。** `#pure`、`#terminating` 和 `#nothrow` 分别检查。`#total` 同时要求三项保证，裸函数箭头表示全函数。后续参数及结果类型可依赖前序实参。自递归的终止性可以用结构下降、`Nat` 度量或用户给定的关系证明。受支持的同文件互递归组按 `Nat` 度量及成员顺序检查下降。有状态的递归调用使用本次实际登记的工作体并共享调用堆。 [效果与终止性](08-effects-purity-termination.md)
- **闭包与工厂。** 程序可将带依赖签名的闭包存入字段、复制、调用或从另一闭包返回。复制保留同一捕获，分别发放的闭包使用各自的捕获。空参数闭包写作 `fun(): T` 并用 `f()` 调用。`fun(Unit): T` 要求一个实际的 `Unit` 参数。自动证明可组合受支持的两次连续工厂创建，其中使用该规则的内外闭包须具有相同的签名层级与异常类型。独立发布的工厂可返回调用提供方私有递归组的闭包。 [普通调用与转发](../../examples/modules/hybrid-computation/surface/ReturnedFactoryCheck.lym) · [跨库工厂](../implementation/kotlin-library.md#运行布局与跨库调用)
- **前提与后件。** `#requires` 约束进入工作体时的实际调用。允许动态判定的 `.lym` 调用可执行已绑定的判定，`#requires static`、`.lymx` 中的调用及逻辑位置须提供静态证据。`#ensures` 约束正常出口。普通顶层函数和非虚实例方法可用 `#ensures throws` 约束工作体的异常出口，并在受支持的直接调用中使用该保证。使用签发的后件时，证据须对应本次调用、实际结果或异常对象及退出堆。异常后件的可用声明形式、异常上界和处理器规则见契约章。 [函数契约](10-contracts.md)
- **身份与字段。** 普通类支持具体方法及单继承。父视图中的字段访问使用实际对象的字段键，绑定方法保留实际接收者。虚槽使用具体 `#nothrow` 工作体及普通位置参数，并依据实际接收者选择实现。非泛型类可声明实现一个引用协议，此时不能同时声明父类。工具链可核对协议签名和实现，协议视图的接收者派发不在可执行范围内。`#reads` 和 `#modifies` 约束实际访问范围，`#noescape` 约束对象发布。 [局部状态与快照](09-state-heap-snapshots.md) · [字段读写范围](08-effects-purity-termination.md#87-对象字段的读写范围)
- **堆、循环与数组。** `throw`、`try/catch/finally` 和 `#throws` 表达语言异常。处理器接收实际的异常对象及抛出时的堆。带规格的 `while` 与 `for` 核对初值、实际回边、声明的进展及退出义务。`Array<A,n>`、`MutableArray<A,n>` 与 `Index<n>` 使用 `n: Size`，自然数证明可显式使用 `n.toNat`。可变数组的别名观察同一对象的写入。 [循环义务](10-contracts.md) · [安全下标](../stdlib/conditionals-and-indexing.md)

**依赖闭包与生成器。** 可分别发布受支持的高层参数回调、返回高层索引值的回调，以及捕获高层值并返回低层签名回调的工厂。高层续体可以使用低层回调的本次实际回复构造依赖值。字段重入生成器可在独立客户处公开其结果的依赖长度及 `#nothrow` 保证。自动组合范围限于已签发的保证，元素内容、调用次数及备用字段的联合规格须另有证据。 [高层续体](../../examples/modules/hybrid-computation/surface/OpenRankedReturn.lym) · [字段重入生成器](../../examples/modules/hybrid-computation/README.md#高阶工厂与生成器)

## 执行与库

JVM 导出要求入口参数、结果及其可执行依赖都具有受支持的运行表示。入口可以无参数，也可以接收一个 `List<String>`。`lymc` 支持导出 Kotlin 源码、类目录和可执行 JAR。`lym` 装载并运行已链接的 JAR。转换在写出产物前独立核验。工具链的公开执行入口使用 JVM。 [擦除与转换](18-erasure-semantics.md) · [命令](19-diagnostics-trust-build.md)

`Nat` 和 `Int` 使用精确整数。`UInt16`、`Int32` 和 `Int64` 提供同宽算术及受检的溢出接口。`Float64` 提供 binary64 运算和显式转换。文本使用 UTF-16 码元，库提供带位置的 UTF-8 解码和 UTF-16 分块校验。Prelude 提供列表、范围、`Option`、`Result` 及定长数组，LymStdlib 另提供映射、集合等数据结构和带证明的算法。 [数值类型](../stdlib/numbers.md) · [标准库](../stdlib/README.md)
