# Lym 0.1.0 数学示例

[English](README.en.md)

## 运行示例

从仓库根目录执行，使用安装说明中设置的 `$lymc` 和 `$lym`。 [从源码安装](../../README.zh-CN.md#从源码安装)

```sh
out=$(mktemp -d)
"$lymc" euclid --project examples/math --jar "$out/euclid.jar"
"$lym" "$out/euclid.jar"
"$lymc" odds --project examples/math --jar "$out/odds.jar"
"$lym" "$out/odds.jar"
"$lymc" horner --project examples/math --jar "$out/horner.jar"
"$lym" "$out/horner.jar"
```

## 欧几里得算法的全称正确性

核验递归版的全称正确性并运行循环版。需要已安装含数论包的 LymStdlib 0.1.0。 [扩展库指南](../../doc/stdlib/README.md#扩展库)

```sh
"$lymc" check --project examples/math/euclid-proof
out=$(mktemp -d)
"$lymc" euclid --project examples/math/loop-gcd --jar "$out/loop-gcd.jar"
"$lym" "$out/loop-gcd.jar"
```
