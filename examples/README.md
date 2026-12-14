# 示例

[English](README.en.md)

从仓库根目录执行，使用安装说明中设置的 `$lymc` 和 `$lym`。示例使用随附的 Prelude，额外的源码依赖放在各示例目录内。 [从源码安装](../doc/getting-started.md#从源码安装)

## 跨模块安全下标

程序将列表下标的有效性证据传给另一个模块，调用方再用返回值规格证明第一个元素为 `true`、第二个元素为 `false`。

```sh
out=$(mktemp -d)
"$lymc" check --project examples/safe-indexing
"$lymc" second --project examples/safe-indexing --jar "$out/flags.jar"
"$lym" "$out/flags.jar"
```

## 数学证明与执行

示例证明奇数和公式、Horner 法与按幂次求和的等价性，以及欧几里得循环的正确性，并运行具体输入。 [数学示例](math/README.md)

## 证明策略与依赖类型

- `list-index` 用分步策略选取列表归纳假设，证明越界时返回默认值。
- `prefix` 用策略从前缀长度的上界构造每次列表访问所需的下标证据。
- `dependent-evaluation` 定义带类型索引的表达式求值器，分别核验自然数表达式和布尔表达式的结果。

```sh
out=$(mktemp -d)
"$lymc" list-index --project examples/proof-tactics --jar "$out/list-index.jar"
"$lym" "$out/list-index.jar"
"$lymc" prefix --project examples/proof-tactics --jar "$out/prefix.jar"
"$lym" "$out/prefix.jar"
"$lymc" check --project examples/dependent-evaluation
```

## 程序契约

示例包含异常转账、泛型容器、环形链表、带契约的快排，以及由不同作者提供程序和证明的客户。 [程序契约示例](program-contracts/README.md)

## 独立发布的集合库

[集合实现与独立客户](verified-collections/README.md)演示可扩容列表、共享视图、红黑树修复、回调中途失败及移走库源码后的编译与执行。
