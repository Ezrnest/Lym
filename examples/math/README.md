# Lym 0.1.0 数学示例

[English](README.en.md)

## 运行示例

从仓库根目录执行，使用安装说明中设置的 `$lymc` 和 `$lym`。 [从源码安装](../../README.zh-CN.md#从源码安装)

```sh
out=$(mktemp -d)
"$lymc" odds --project examples/math --jar "$out/odds.jar"
"$lym" "$out/odds.jar"
"$lymc" horner --project examples/math --jar "$out/horner.jar"
"$lym" "$out/horner.jar"
```

## 欧几里得算法的全称正确性

[标准库的最大公因数示例](https://github.com/Ezrnest/LymStdlib)提供 `natGcd` 的全称正确性核验与两种运行入口。
