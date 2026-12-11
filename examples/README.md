# 示例

[English](README.en.md)

从仓库根目录执行，使用安装说明中设置的 `$lymc` 和 `$lym`。 [从源码安装](../README.zh-CN.md#从源码安装)

## 跨模块安全下标

```sh
out=$(mktemp -d)
"$lymc" check --project examples/safe-indexing
"$lymc" second --project examples/safe-indexing --jar "$out/flags.jar"
"$lym" "$out/flags.jar"
```

## 数学证明与执行

[运行数学示例和核验欧几里得证明](math/README.md)

## 证明策略与依赖类型

```sh
out=$(mktemp -d)
"$lymc" list-index --project examples/proof-tactics --jar "$out/list-index.jar"
"$lym" "$out/list-index.jar"
"$lymc" prefix --project examples/proof-tactics --jar "$out/prefix.jar"
"$lym" "$out/prefix.jar"
"$lymc" check --project examples/dependent-evaluation
```

## 程序契约

[运行程序契约示例和核验第三方证明](program-contracts/README.md)
