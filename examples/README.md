# 示例

[English](README.en.md)

先按[快速上手](../README.zh-CN.md)构建源码并设置 `lymc` 和 `lym`。以下命令从仓库根目录执行。

独立示例把源码包放在 `lym.project` 旁边。数学示例的主项目将源码限定在 `math/src/`，与同目录下的两个子项目各自检查。

| 想试什么 | 示例 |
| --- | --- |
| 通过规格安全读取列表 | [跨模块安全下标](#跨模块安全下标) |
| 证明数学性质并运行算法 | [数学证明与执行](#数学证明与执行) |
| 编写证明策略或精确描述依赖结果 | [证明策略与依赖类型](#证明策略与依赖类型) |
| 分别发布、证明及链接模块 | [进阶示例](#进阶示例) |

## 跨模块安全下标

[四文件项目](safe-indexing/lym.project)把访问列表所需的证据和返回值规格跨模块传递。`second` 返回 `false`，`first` 返回 `true`。

```sh
out=$(mktemp -d)
"$lymc" check --project examples/safe-indexing
"$lymc" second --project examples/safe-indexing --jar "$out/flags.jar"
"$lym" "$out/flags.jar"
```

预期输出 `result: false`。

## 数学证明与执行

[Horner 求值](math/src/horner/Horner.lym)对任意自然数系数和自变量证明递推形式与按幂次求和相等。JVM 样例执行一个非零输入、一个零输入和一个空多项式。

```sh
out=$(mktemp -d)
"$lymc" horner --project examples/math --jar "$out/horner.jar"
"$lym" "$out/horner.jar"
```

预期输出 `result: [155, 3, 0]`。数学目录还有奇数和的归纳证明及欧几里得算法。 [数学示例](math/README.md)

## 证明策略与依赖类型

- [分步证明策略](proof-tactics/lym.project)在列表归纳中查找归纳假设，并为读取前缀时的每次访问构造下标证据。目标 `list-index` 返回 `(7, 99)`，`prefix` 返回 `[4, 7]`。
- [依赖返回族](dependent-evaluation/lym.project)为表达式求值器指定返回族，按表达式的索引决定返回类型。用 `"$lymc" check --project examples/dependent-evaluation` 检查项目。

## 进阶示例

- [完整契约快排](program-contracts/README.md#完整契约快排)在同一数组上组合交换、分区与递归排序的契约，并观察区间外的哨兵值。
- [异常事务、泛型容器与环形链表](program-contracts/README.md#异常事务泛型容器与环形链表)演示客户如何组合独立库签发的契约。[第三方证明](program-contracts/README.md#第三方为已发布的工作体证明定理)演示另一位作者为同一公开工作体签发定理。
- [使用 LymStdlib 的数论示例](math/README.md#欧几里得算法的全称正确性)展示可选扩展库及其证明依赖。

回归用例与验收脚本见[测试目录](../tests/README.md)。
