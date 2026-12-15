# 标准库

[English](README.en.md)

Lym 工具链随附基础数据、逻辑和语法支撑的 Prelude 源码。检查器核验构造性 Prelude，并按源码显式导入签发对应的受信模块。计算库和领域定理位于独立的 LymStdlib 仓库。 [Prelude 源码](../../prelude/lym) · [边界与依赖](organization.md) · [受信模块](logic-axioms.md)

## 扩展库

LymStdlib 源码发行包包括 `lym-stdlib.properties` 与 `stdlib/lym` 源码。发布后，将薄接口、JVM 库及其发行记录置于工具链目录内的 `extensions/LymStdlib/<库版本>/`。项目清单用 `dependency stdlib LymStdlib "<库版本>"` 选定该版本。 [LymStdlib 安装说明](https://github.com/Ezrnest/LymStdlib) · [发布与版本选择](../implementation/kotlin-library.md#分别发布接口与实现)

配套的 LymStdlib 0.1.2 开发构建同时提供 `lym.collections.arraylist`、`lym.collections.treemap` 和数学模块。安装后，在 `lym.project` 中声明 `dependency stdlib LymStdlib "0.1.2"`。列表和树共用一次发布的接口与 JVM 库。工具链仓库中的[独立客户和容器源码](../../examples/verified-collections/README.md)供编译器回归验证，比较用的双向节点实现单独保留。

后文标注为 LymStdlib 的路径均相对于其 `stdlib/` 目录。Lym 仓库的测试和示例使用基础发行物和仓库内的源码。

源码扩展和普通项目采用相同的证明规则。跨文件证明可以引用公开定理。需要在其他文件展开定义的纯全函数须声明 `#transparent`，包括 `.lymx` 文件中的函数。 [公开契约与数学方程](../language-reference/04-source-files-packages.md#43-可见性)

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
- [数系](numbers.md)、[代数](algebra.md)和[拓扑与实数的库范围](topology.md)。

数学定义的前提、公理依赖和可计算性由其受检声明确定。

## 组织与信任

[组织原则](organization.md)说明包的所有权和依赖边界。信任摘要列出受检声明依赖的显式公理。 [公理与信任](logic-axioms.md)
