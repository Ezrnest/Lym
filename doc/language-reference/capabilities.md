# 语言支持范围与限制

本页列出当前工具链接受的源码形式和可执行范围。第 14 章的[语法骨架](14-ebnf.md)描述子句如何书写。具体组合还须通过类型、效果和证明检查。要生成 JVM 产物，还须为入口及其执行依赖提供运行表示。

[声明、类型与证明](#声明类型与证明) · [函数、状态与契约](#函数状态与契约) · [执行与库](#执行与库) · [手册目录](README.md)

## 声明、类型与证明

| 主题 | 支持范围 |
| --- | --- |
| [源文件与名字](04-source-files-packages.md) | 两种后缀均可写程序和证明。`.lymx` 中的函数须满足 `#total`，调用前提须静态建立。包支持显式源码根、导入别名、公开重导出和可见性控制。 |
| [类型与层级](06-types-and-propositions.md) | 支持 `Type u`、`Sort u`、泛型、依赖参数及类型实参占位 `_`。不能从实参或预期类型确定的层级须显式给出。支持一般 `Sort` 上的等式和依赖转换。异类型等式 `HEq` 由扩展库定义。 |
| [泛型与接收者](05-declarations.md#泛型与接收者) | 泛型参数紧跟声明名。[类型别名](05-declarations.md#51-类型与值)可同时带泛型参数和值参数。扩展函数以 `this: T` 为首参，可用点调用或普通调用。[扩展属性](05-declarations.md#扩展属性)只接受接收者，须显式写出结果类型。 |
| [归纳与匹配](13-formal-declarations.md#136-匹配与结构递归) | 支持互归纳声明及高阶字段消去。手写 `@induct` 可对互归纳族和一层列表形嵌套递归字段引入相应的假设。值和证明可使用嵌套构造器、整体别名及字段 `_`。值分支还可使用布尔守卫及绑定一致的顶层备选。固定或复合索引的分支须满足相应的转换判断。 |
| [商类型](06-types-and-propositions.md#610-通用商类型) | 可按关系取商，按相容性证明提升函数，并将商的归纳结果限制在命题中。商等式的公理依赖通过显式导入记录。 |
| [保存判定结果](07-expressions-statements.md#保存判定结果) | 全函数的布尔分支可使用 `Iff<result == true, P>` 后件取得 `P` 或 `Not<P>`。支持直接分支和局部 `val`，包括 `decide(d)`、`==`、`!=` 和带有[反射证明](13-formal-declarations.md#比较运算符的反射证明)的顺序比较。 |
| [证明语言](11-proof-language.md) | 支持量词、显式判定、`@rewrite` 和 `@simp`。[泛型策略](11-proof-language.md#115-自定义-tactic)可跨库执行私有实现，根据目标和局部证据生成分步计划，并在[当前目标中](11-proof-language.md#当前目标中的项)投影字段、构造应用和比较定义相等。生成的分情况和归纳使用单族普通消去器。`@solve` 可混合列出定理和[规则组](13-formal-declarations.md#规则组)，策略也能使用显式传入的组。 |
| [上下文与接口](13-formal-declarations.md#138-context-参数与-lexical-context) | 普通接口可声明全函数签名、`val` 和 `context val` 字段、规律和多个具名父记录，实例为相应的依赖记录。可按名字访问[继承成员](13-formal-declarations.md#继承成员与父记录)，用 `super` 读取单个未命名的父记录。调用可显式传入 `context` 实参，或由词法候选补齐。`withContext(instance f)` 可在块内启用以记录为前提和结果的纯全函数。 |
| [受控转换](16-elaboration.md#1621-隐式参数与受控转换) | 源类型的公开接口可提供单步的值实参、类型或调用头投影。额外的值转换可用 `withContext` 启用。候选按源类型与所需角色解析。 |

## 函数、状态与契约

| 主题 | 当前可用形式与限制 |
| --- | --- |
| [函数效果](08-effects-purity-termination.md#函数效果速查) | 纯性、终止和无异常分别检查。`#total` 和裸箭头同时要求三项保证。普通程序函数可写 `#nothrow`，显式证明的限制见[无异常保证](08-effects-purity-termination.md#84-无异常保证)。 |
| [参数分组](05-declarations.md#参数分组) | 普通函数可逐组调用。后续组使用普通值参数。全函数的后续组须非空。分组程序函数的末组可省略异常声明或写 `#throws`、`#nothrow`。各组实参在该次应用时求值。 |
| [分组程序函数的契约](10-contracts.md#分组程序函数的契约) | 普通顶层程序函数可在末组使用 `#requires static`、`#requires`、`#ensures` 和 `#ensures throws`。此时各组使用位置实参。可用局部 `val` 保留前几组的实参，在末组传证或运行判定。 |
| [部分应用作为程序回调](10-contracts.md#部分应用作为程序回调) | 带契约的部分应用可按目标回调类型绑定、传递和返回。剩余分组须匹配。直接绑定须对目标允许的每次调用证明全部前提。需增加判定时用[显式包装](10-contracts.md#直接绑定与显式包装)。 |
| [分组全函数的契约](10-contracts.md#分组全函数的运行判定) | 普通分组全函数可声明多条静态前提和一条正常后置条件。`.lym` 中还可声明普通 `#requires`，此时所有组须使用普通值参数，调用不支持入口堆字段观察。局部 `val` 和跨库导入都保留末组的前提。 |
| [递归](08-effects-purity-termination.md#81-结构递归) | 可用结构递归，承诺终止的普通程序可用自然数度量。带度量的[互递归](08-effects-purity-termination.md#互递归)按度量和成员阶段的字典序下降。单组全函数可用[数据上的自然数度量](08-effects-purity-termination.md#自然数度量)或[自定义关系](08-effects-purity-termination.md#良基关系)检查直接自调用，也可显式使用 `wellFoundedRec`。单态有状态函数可在给定关系上核对直接自调用。 |
| [全函数类型](06-types-and-propositions.md#全函数与参数分组) | 每组须非空。`(A, B) -> C` 要求 `f(a, b)`，`A -> B -> C` 要求 `f(a)(b)`。局部别名保留分组。 |
| [全函数回调的契约](10-contracts.md#全函数回调的静态前提与后件) | `#total` 回调可声明静态前提和多条正常后件。嵌套调用中，内层调用的结果证据可用于外层调用的前提。 |
| [程序回调](08-effects-purity-termination.md#回调签名与异常上界) | 形参须为普通数据参数，允许空参数组。`#throws` 额外列出业务异常时，回调可抛出上界内的异常。仅有默认异常范围或声明 `#nothrow` 时，当前仍要求绑定的函数通过无异常检查。 |
| [调用前提](10-contracts.md#前提何时检查) | `#requires { P }` 可写为 `#requires { h: P }` 以命名证据。在允许动态判定的 `.lym` 调用中，可执行声明绑定的判定。`#requires static`、`.lymx` 中的调用及逻辑位置都要求静态证据。 |
| [程序回调的静态前提](10-contracts.md#程序回调的静态前提) | 回调类型支持 `#requires static` 和[可执行前提](10-contracts.md#程序回调的运行判定)。后续条件可引用先前绑定的证据。返回类型可以依赖数据形参。调用时按回调类型公开的名字传证。 |
| [局部证明](12-flow-proof-primitives.md#121-局部-check) | `check { P }` 可作为证明实参、绑定的初值或块的结果。独立检查留下匿名事实。证据只适用于已证明的值与状态。 |
| [返回与异常](10-contracts.md#106-异常路径) | `#ensures` 约束正常出口。普通顶层函数和非虚实例方法可用 `#ensures throws` 约束函数体的异常出口，非递归直接调用可使用该保证。处理器接收实际抛出的对象及抛出时的状态。 |
| [对象与派发](09-state-heap-snapshots.md#普通类的父视图) | 普通类支持具体方法及单继承。绑定方法保留接收者，虚方法按实际对象派发。非泛型类可改为实现一个引用协议，协议视图下的方法派发和 `super` 直调尚不受支持。 |
| [读写范围](08-effects-purity-termination.md#87-对象字段的读写范围) | `#reads` 和 `#modifies` 约束实际访问的位置。它们不保证对象不会被发布。[`#noescape` 的适用范围](08-effects-purity-termination.md#89-非逃逸契约) |
| [循环](10-contracts.md#105-循环) | 按初始状态、回边和实际出口检查声明的规格。效果函数的 [`for` 元素模式](07-expressions-statements.md#79-有限-for-与解构)限于名字、`_` 或由二者组成的一层二元组。 |
| [数组与下标](../stdlib/conditionals-and-indexing.md) | `Array<A, n>`、`MutableArray<A, n>` 和 `Index<n>` 使用 `n: Size`。自然数证明可显式使用 `n.toNat`。可变数组的别名观察同一对象的写入。 |

### 闭包与独立发布

复制闭包保留其捕获的值，分别创建的闭包各有自己的捕获。自动证明可组合受支持的两次连续工厂创建，其中使用该规则的内外闭包须具有相同的签名层级与异常类型。独立发布的工厂可返回调用提供方私有递归组的闭包。 [普通调用与转发](../../tests/fixtures/program-contracts/surface/ReturnedFactoryCheck.lym) · [跨库工厂](../implementation/kotlin-library.md#运行布局与跨库调用)

可分别发布受支持的高层参数回调、返回高层索引值的回调，以及捕获高层值并返回低层签名回调的工厂。高层续体可以使用低层回调的本次实际回复构造依赖值。字段重入生成器可在独立客户处公开其结果的依赖长度及 `#nothrow` 保证。自动组合范围限于已签发的保证，元素内容、调用次数及备用字段的联合规格须另有证据。 [高层续体](../../tests/fixtures/program-contracts/surface/OpenRankedReturn.lym) · [字段重入生成器](../../examples/program-contracts/README.md#高阶工厂与生成器)

## 执行与库

可用 `lym-maintenance export-proof` 导出公开定理及其所需的同模块证明。接收方用 `verify-proof` 指定目标定理和预期附件摘要，独立复核并检查外部依赖。 [独立复核普通定理](../../tools/README.md#独立复核普通定理)

JVM 导出要求入口参数、结果及其可执行依赖都具有受支持的运行表示。入口可以无参数，也可以接收一个 `List<String>`。`lymc` 支持导出 Kotlin 源码、类目录和可执行 JAR。`lym` 装载并运行已链接的 JAR。转换在写出产物前独立核验。工具链的公开执行入口使用 JVM。 [擦除与转换](18-erasure-semantics.md) · [命令](19-diagnostics-trust-build.md)

`Nat` 和 `Int` 使用精确整数。`UInt16`、`Int32` 和 `Int64` 提供同宽算术及受检的溢出接口。`Float64` 提供 binary64 运算和显式转换。文本使用 UTF-16 码元，库提供带位置的 UTF-8 解码和 UTF-16 分块校验。Prelude 提供列表、范围、`Option`、`Result` 及定长数组，LymStdlib 另提供映射、集合等数据结构和带证明的算法。 [数值类型](../stdlib/numbers.md) · [标准库](../stdlib/README.md)
