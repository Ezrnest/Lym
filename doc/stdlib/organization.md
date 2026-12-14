# 基础环境与标准库

| 层 | 职责 |
| --- | --- |
| 内核 | 检查归纳定义、依赖类型、等式和转换。对已登记的参考运算提供 `Nat`、`Int`、定宽整数、`Float64` 与 UTF-16 文本的原生归约。 |
| 编译器 prelude | 提供内核原语的已检查参考定义，以及 `List`、`Option`、`Result`、积、控制流和证明计划等语言支撑。 |
| LymStdlib | 普通源码包。包含向量、排序、Map、Set、数论、应用文本解析与整数下标策略。 |

检查器与 JVM 编译器随附构造性 Prelude 的源码及其清单。检查器按声明依赖构建同一个 Prelude 模块，核验 `lym.core` 的启动声明并登记相关原语。构造性模块的导入闭包须通过无公理检查。工具链管理本机构建快照，Gradle 按发行清单装配源码。 [Prelude 模块](../implementation/logical-bootstrap.md#prelude-模块)

prelude 的纯模块使用 `.lymx`，其中的 `fun` 按 `total` 检查。带 `#throws` 的定宽整数接口放在同一个 `lym.core` 包下的 `*Checked.lym`，继续通过原有的包名和函数名导入。

`lym.core` 定义 `Nat`、`Int`、`Bool`、`Unit`、`Nothing`、`String`、`Char`、`UInt16`、`Int32`、`Int64`、`Float64`、`UInt8`、`List`、`Option`、`Result`、`Pair`、`Sigma`、`Subtype`、`True`、`False`、`Eq` 和 `Quot`。构造器、消去器和直接投影归属同一包。比如源码中的 `Nat` 和 `lym.core.Nat` 指向同一个已检查的归纳类型。

默认作用域包含 `Nat`、`Int`、`Bool`、`Unit`、`Nothing`、`Sigma`、`False`、`Eq` 等启动声明，以及 `String`、`Char`、`UInt16`、`Int32`、`Int64`、`Float64`、`List`、`Option`、`Result`、`Pair` 和语法直接使用的构造器。数值运算、`True`、`Subtype` 与直接投影可从 `lym.core` 显式导入。prelude 占用的包名由工具链控制。

定宽数值运算随 `lym.core` 提供。`UInt8` 通过显式导入用于原始字节检查。任意精度整数与 UTF-16 运算的参考函数按用途分布在 `lym.math.nat`、`lym.math.int` 和 `lym.text`。除法和取余通过 `lym.math.nat.divrem.natDivRemValues` 和 `lym.math.int.intDivRem` 同时返回商余，调用时须证明除数非零。集合操作使用 `lym.collections` 下的包，逻辑联结词和判定工具使用 `lym.logic` 下的包。文本长度、空值、切片及相等复用 `lym.collections` 的泛型列表实现和定理。积和精化类型的等式定理由 LymStdlib 的 `lym.core.pair` 和 `lym.core.subtype` 提供。循环和异常的语言支撑位于 `lym.program` 下，证明计划的语言支撑位于 `lym.proof.plan` 下。

[排序证明](../../prelude/lym/collections/sorting/Order.lymx)从 `lym.collections.sorting` 导入。`Order<A>` 携带非严格比较函数及其全预序证明。`Perm<A,xs,ys>` 允许保持原序列、保留相同表头、相邻交换或复合已有排列。`SortedAs<A,o,xs,ys>` 还要求 `ys` 中每个元素按 `o` 的比较都排在其后续元素之前或与之等价。[用户编写的排序契约](../../examples/program-contracts/README.md#一份排序协议两种算法)使用这两项条件。

选择、排中律、命题外延、函数外延和商等式的源码各自随工具链发行。每个 `trusted package` 是独立的逻辑模块，由同一检查器逐包签发。源码显式导入时装入该包及其依赖。例如 `import lym.quotient.quotSound` 引入商等式公理并记入项目的信任摘要。普通构造性 Prelude 仍为空公理，受信模块沿普通类型及可执行性规则检查。 [公理与信任](logic-axioms.md)

## 普通库

LymStdlib 的各版本分别安装到 `extensions/LymStdlib/<库版本>/`，由项目清单中的 `dependency stdlib LymStdlib "<库版本>"` 选择已签发的薄接口和 JVM 库。库源码发布时，相对目录对应其包名。扩展库不得重新声明工具链保留的包名。 [安装版库选择](README.md#扩展库)

接收者方法、运算符、底层函数及定理从对应的包导入。列表配对与自然数求和从 `lym.collections.aggregates` 导入。向量和列表反转分别从 `lym.collections.vector` 和 `lym.collections.reverse` 导入。整除、阶乘、素数和 GCD 各有独立包。自然数与整数的商余分解及唯一性定理分别由 `lym.math.nat.division` 和 `lym.math.int.division` 提供。`lym.math.nat.gcd` 提供 `natGcd` 及其全称正确性定理 `natGcdCorrect`。文件读写结果类型由 LymStdlib 的 `lym.program.files` 包提供。

公理需要显式 `trusted package` 和 `axiom` 声明。公理出现在导入闭包的 trust summary 中。两种安装共享相同的 kernel 原语规则。 [可信规则](../kernel-rule-spec.md) · [全库检查](../implementation/stdlib-check.md)
