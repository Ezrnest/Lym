# 标准库

[English](README.en.md)

Lym 工具链随附基础数据、逻辑和语法支撑的 Prelude 源码。检查器核验构造性 Prelude，并按源码显式导入签发对应的受信模块。计算库、领域定理和应用示例位于独立的 LymStdlib 仓库。 [Prelude 源码](../../prelude/lym) · [边界与依赖](organization.md) · [受信模块](logic-axioms.md)

## 扩展库

LymStdlib 源码发行包包括 `lym-stdlib.properties` 与 `stdlib/lym` 源码。发布后，将薄接口、JVM 库及其发行记录置于工具链目录内的 `extensions/LymStdlib/<库版本>/`。项目清单用 `dependency stdlib LymStdlib "<库版本>"` 选定该版本。 [发布与版本选择](../implementation/kotlin-library.md#分别发布接口与实现)

后文标注为 LymStdlib 的路径均相对于其 `stdlib/` 目录。Lym 仓库的测试和示例使用基础发行物和仓库内的源码。

源码扩展和普通项目采用相同的证明规则。迁移旧库时，若另一文件的 `refl` 曾靠展开函数体成立，可以改用定义文件公开的定理。需要让使用者按定义计算的数学函数可以声明 `#transparent`。这也适用于默认纯且终止的 `.lymx` 文件。 [公开契约与数学方程](../language-reference/04-source-files-packages.md#43-可见性)

## 日常程序

`lym.collections` 提供 List、Option 和 Result 的日常方法，`lym.collections.array` 提供数组接口，`lym.text` 提供字符串和字符的方法。LymStdlib 提供额外算法、接收者和运算符。

- [字符与文本](checked-text.md) 提供 UTF-16 码元、切片、查询、固定空白表、拆分、重组与带位置的分块校验。
- [十进制文本](checked-decimal-text.md)：自然数与整数的安全解析、失败位置和正确性证明。
- [集合与安全结果](daily-collections.md) 提供 List 变换、查询、聚合、不可变线性与有序映射、集合及 Option / Result 分支组合。
- [不可变数组](../../prelude/lym/collections/array/Basic.lymx) 提供长度索引、用 total 回调构造的 `tabulate`、安全下标与返回新值的 `updated`。[定长可变数组](../../prelude/lym/collections/array/Mutable.lym) 提供长度和索引范围属性。 [原生数组与参考状态](../implementation/native-execution.md#内置数组表示)
- [有限遍历](checked-for.md) 与 [循环核心](checked-loop-core.md)：普通程序的不变量、下降义务和完整遍历证明。
- [已证明程序](../implementation/proved-programs.md) 包括安全索引、列表反转、归并排序和十进制解析。
- [作用域缓冲区](scoped-buffers.md) 提供固定长度句柄、窗口检查、修改范围证书和不可变快照。

## 数学与算法

- [逻辑、公理与信任](logic-axioms.md)：构造性逻辑、显式经典原则、选择与外延性。
- [Bool 反射](bool-reflection.md) 与 [显式判定](decidable-programs.md)：计算结果与命题证据的连接。
- [等式与转换](equality-and-transport.md)：一般 Sort 等式、HEq、Subtype 与索引数据转换。
- [函数与关系](function-and-relation.md)：函数组合、逆、关系与按键比较的证据。
- [量词与查找](quantifiers-and-search.md)、[唯一存在性](unique-existence.md)、[有界量词与筛选](bounded-quantifiers-and-filter.md)。
- [条件与安全索引](conditionals-and-indexing.md)、[Result](result-data.md)、[插入排序](verified-insertion-sort.md)。
- [数系](numbers.md)、[代数](algebra.md) 和 [拓扑](topology.md)：已有接口与后续数学方向。

数学定义的原前提、公理依赖和可计算性必须明确。外部数学来源可用于语义参考，不以固定行号、声明条数或迁移快照作为当前库契约。

## 组织与检查

[组织原则](organization.md) 规定 package、依赖、bootstrap 和 trusted 包。每条公理独立记录在 trust summary，普通 checked 定义和定理不能隐藏额外信任。

修改基础库源码时运行 `./gradlew buildPrelude`。`./gradlew checkInstalledToolchain` 核对安装资源并生成逐声明证据。 [Prelude 模块](../implementation/logical-bootstrap.md#prelude-模块) · [标准库现场检查](../implementation/stdlib-check.md)

安装版报告区分实际定义、已核验定理及其显式公理。受检状态操作包括普通对象堆和作用域缓冲区。 [作用域缓冲区](scoped-buffers.md)
