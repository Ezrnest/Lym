# Lym 0.43 数学示例

[English](README.en.md)

## 安装版运行

从 Lym 仓库根目录运行以下命令，沿用安装说明中设置的 `$lymc` 和 `$lym`。三个运行目标只需要随附的 Prelude。 [从源码安装](../../README.zh-CN.md#从源码安装)

```sh
out=$(mktemp -d)
"$lymc" euclid --project examples/math --jar "$out/euclid.jar"
"$lym" "$out/euclid.jar"
"$lymc" odds --project examples/math --jar "$out/odds.jar"
"$lym" "$out/odds.jar"
"$lymc" horner --project examples/math --jar "$out/horner.jar"
"$lym" "$out/horner.jar"
```

| 例子 | 计算与证明 | JVM 输出 |
| --- | --- | --- |
| [欧几里得算法](src/euclid/Euclid.lym) | 用余数将 `(a, b)` 变成 `(b, r)`。强递归的每次调用都要提供 `r < b` 的证据。内核验证 `gcd(a, 0) = a` 及 `gcd(1071, 462) = 21`。输出还覆盖交换实参、一个或两个输入为零，以及互素输入。 | `[21, 21, 21, 0, 1]` |
| [奇数和等于平方](src/oddsquares/OddSquares.lym) | 递归计算前 `n` 个奇数之和。对任意自然数 `n`，归纳证明这个和等于 `n²`。 | `[0, 25, 100]` |
| [Horner 多项式求值](src/horner/Horner.lym) | 对任意自然数系数列表和自然数 `x`，证明 Horner 递推与按幂次逐项求和相等。示例用升幂系数 `[3, 2, 5, 1]` 表示 `3 + 2x + 5x² + x³`，并检查 `x = 0` 和空多项式。 | `[155, 3, 0]` |

`lym` 会在表中的值前打印 `result:`。

`gcd(1071, 462)` 依次把参数缩小为 `(462, 147)`、`(147, 21)`、`(21, 0)`。在 `gcdStep` 的递归调用里把 `r` 换成原除数 `Succ(previous)`，检查器会要求证明原除数严格小于自身，拒绝现有的余数界证据。

## 欧几里得算法的全称正确性

`gcdCorrect` 对任意自然数 `a, b` 证明强递归实现满足 `IsGcd<gcd(a, b), a, b>`。返回值整除两个输入，每个公因数都整除返回值。证明用 LymStdlib 的商余分解定理 `a = bq + r` 说明 `(a, b)` 与 `(b, r)` 的公因数集合相同，再沿 `gcdStep` 做良基归纳。 [完整证明](euclid-proof/src/euclidproof/Correctness.lymx)

纯循环版的 `gcd` 声明 `#pure #terminating #nothrow`，用 `while` 和 `%` 更新两个局部自然数，以公因数集合为循环不变式，用实际余数证明下降，并在退出时推出同一 `IsGcd` 规格。若循环回边仍使用原除数，实际余数的界无法证明该次更新严格下降。 [纯循环版源码](target/src/euclidtarget/Euclid.lym)

两个项目的清单都选定 LymStdlib `0.42.0`。若已安装用 Lym 0.43 发布且包含数论包的接口、JVM 库及版本描述文件，可直接运行 `"$lymc" check --project examples/math/euclid-proof`。也可按下列命令在临时目录发布本例用到的包。准备一个与 Lym 平级的 LymStdlib `0.42.0` 源码目录，命令会把清单和四个数论源文件复制到临时目录。 [发行输入摘要](../../tools/lym-stdlib-release-inputs.json)

```sh
stdlib_repo=../LymStdlib
proof_home=$(mktemp -d)
stdlib_source="$proof_home/provider"
release_dir="$proof_home/extensions/LymStdlib/0.42.0"
mkdir -p "$stdlib_source" "$release_dir"
cp "$stdlib_repo/lym-stdlib.properties" "$stdlib_source/"
for file in stdlib/lym/math/nat/divisibility/Divides.lymx \
            stdlib/lym/math/nat/division/Decomposition.lymx \
            stdlib/lym/math/nat/division/DivRem.lymx \
            stdlib/lym/math/nat/gcd/Gcd.lymx
do
  mkdir -p "$stdlib_source/$(dirname "$file")"
  cp "$stdlib_repo/$file" "$stdlib_source/$file"
done
"$lymc" publish-jvm --stdlib-source "$stdlib_source" \
  --main lym.math.nat.division.natDivRemSucc \
  --interface "$release_dir/number-theory.lymlib" --jar "$release_dir/number-theory.jar" \
  "$stdlib_source/stdlib/lym/math/nat/divisibility/Divides.lymx" \
  "$stdlib_source/stdlib/lym/math/nat/division/Decomposition.lymx" \
  "$stdlib_source/stdlib/lym/math/nat/division/DivRem.lymx" \
  "$stdlib_source/stdlib/lym/math/nat/gcd/Gcd.lymx"
(
  export LYMC_OPTS="${LYMC_OPTS:+$LYMC_OPTS }\"-Dlymc.home=$proof_home\""
  "$lymc" check --project examples/math/euclid-proof
  "$lymc" euclid --project examples/math/target --jar "$proof_home/euclid.jar"
  "$lym" "$proof_home/euclid.jar"
)
```

发布命令同时生成 `lym-stdlib-release.properties`，记录配套接口和 JVM 库的文件名与摘要。`LYMC_OPTS` 让编译器到临时工具链目录按清单选择该版本。纯循环版输出 `result: [21, 21, 21, 0, 1]`。
