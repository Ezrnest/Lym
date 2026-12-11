# 示例

[English](README.en.md)

先按[快速上手](../README.zh-CN.md)构建源码并设置 `lymc` 和 `lym`。以下命令在仓库根目录执行，只用随附 Prelude。

## 跨模块安全下标

[四文件项目](modules/verified-index/lym.project)把访问列表所需的证据和返回值规格跨模块传递。`second` 返回 `false`，`first` 返回 `true`。

```sh
out=$(mktemp -d)
"$lymc" check --project examples/modules/verified-index
"$lymc" second --project examples/modules/verified-index --jar "$out/flags.jar"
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

## 进阶示例

- [完整契约快排](modules/hybrid-computation/README.md#完整契约快排)分别发布交换、分区与排序，移走提供方源码后编译、链接并运行客户。
- [异常事务、泛型容器与环形链表](modules/hybrid-computation/README.md#v010-异常事务泛型容器与环形链表)演示客户如何组合独立库签发的契约。[第三方证明](modules/hybrid-computation/README.md#第三方为已发布的工作体证明定理)演示另一位作者为同一公开工作体签发定理。
- [使用 LymStdlib 的数论示例](math/README.md#欧几里得算法的全称正确性)展示可选扩展库及其证明依赖。

[测试夹具](fixtures/) 和部分进阶示例包含用于拒绝检查的变体、性能负载及辅助源码。按示例说明选择对应入口。直接检查 `fixtures/src/` 内的程序时，把 `--source-root` 指向该目录。
