# Lym 数学示例

[English](README.en.md)

## 运行示例

从仓库根目录执行，使用安装说明中设置的 `$lymc` 和 `$lym`。 [从源码安装](../../doc/getting-started.md#从源码安装)

- [奇数和](src/oddsquares/OddSquares.lym)（`odds`）计算前 `n` 个奇数之和，并用归纳法证明结果等于 `n²`。
- [Horner 法](src/horner/Horner.lym)（`horner`）递推计算自然数系数多项式的值，并证明结果等于按幂次求和。

```sh
out=$(mktemp -d)
"$lymc" odds --project examples/math --jar "$out/odds.jar"
"$lym" "$out/odds.jar"
"$lymc" horner --project examples/math --jar "$out/horner.jar"
"$lym" "$out/horner.jar"
```

## 欧几里得算法的全称正确性

[循环版 gcd](loop-gcd/euclidtarget/Euclid.lym) 用余数证明每轮严格下降，并用公因数集合保持不变证明结果是两个输入的最大公因数。证明所需的辅助定义和引理放在示例目录内，使用随附的 Prelude 即可核验及运行。 [商余引理](loop-gcd/division/DivRemLaws.lymx) · [公因数引理](loop-gcd/divisibility/CommonDivisors.lymx)

```sh
out=$(mktemp -d)
"$lymc" check --project examples/math/loop-gcd
"$lymc" euclid --project examples/math/loop-gcd --jar "$out/gcd.jar"
"$lym" "$out/gcd.jar"
```
