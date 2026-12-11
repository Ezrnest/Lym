# 快速上手

[English](getting-started.en.md) · [Lym](../README.zh-CN.md) · [语言导论](introduction.md)

本指南带你构建 Lym 工具链、检查一个自然数定理，再编译并运行一个调用泛型函数的程序。

## 从源码安装

安装 JDK 25 来运行 Gradle，再安装 Valhalla JDK 28 早期访问版来编译和运行 Lym。将下面的两个路径替换为实际安装位置，从 Lym 仓库根目录在 POSIX shell 中执行。后续步骤沿用同一个 shell 和工作目录。

```sh
JDK25=/path/to/jdk-25
JDK28=/path/to/valhalla-jdk-28
JAVA_HOME="$JDK25" ./gradlew "-Porg.gradle.java.installations.paths=$JDK25,$JDK28" \
  :toolchain:installDist :toolchain:installJvmDist :runtime-jvm:installDist

export JAVA_HOME="$JDK28"
LYM_TOOLCHAIN="$PWD/src/toolchain/build/install/lymc"
checker="$PWD/src/toolchain/build/install/lymc-checker/bin/lymc"
lymc="$LYM_TOOLCHAIN/bin/lymc"
lym="$PWD/src/runtime-jvm/build/install/lym/bin/lym"
mkdir -p build/demo
```

轻量检查器负责源码与证明检查。JVM 编译器也支持 `lymc check`，并可生成可执行的 JAR。独立运行器 `lym` 运行这些 JAR。

## 检查一个证明

将下面的代码保存为 `build/demo/AddZero.lymx`。定理证明对任意自然数 `n` 都有 `n + 0 = n`。后继分支使用归纳假设。随附 Prelude 的 [`plusZeroRight`](../prelude/lym/math/nat/Arithmetic.lymx) 使用同样的证明。

```lym
import lym.core.Nat.Zero
import lym.core.Nat.Succ
import lym.math.nat.plus

public theorem addZero(n: Nat): plus(n, Zero) == n by proof {
    @induct(n) {
        case Zero => @exact(refl)
        case Succ(k) with ih => {
            @rewrite(ih)
            @exact(refl)
        }
    }
}
```

```sh
"$checker" check build/demo/AddZero.lymx
```

## 运行第一个程序

将下面的代码保存为 `build/demo/Main.lym`。泛型函数 `identity` 的契约保证它返回原实参。两个调用分别在 `Nat` 和 `Bool` 上使用该契约。

```lym
package demo
import lym.core.*

public fun <A: Type> identity(x: A): A #total #ensures { result == x } = x
public fun seven(): Nat #total #ensures { result == 7 } = identity(7)
public fun off(): Bool #total #ensures { result == false } = identity(false)
public fun main(): Pair<Nat, Bool> #total = (seven(), off())
```

```sh
"$lymc" --main demo.main --jar build/demo/Main.jar build/demo/Main.lym
"$lym" build/demo/Main.jar
```

运行器输出 `result: (7, false)`。

## 运行仓库项目

欧几里得算法示例用循环不变量和下降量证明循环会终止，并返回输入的最大公约数。

```sh
"$lymc" euclid --project examples/math/loop-gcd --jar build/demo/gcd.jar
"$lym" build/demo/gcd.jar
```

示例运行五组输入，输出 `result: [21, 21, 21, 0, 1]`。 [源码和证明](../examples/math/loop-gcd/euclidtarget/Euclid.lym)

仓库示例使用随附的 Prelude。创建自己的项目时，可以查阅项目清单和库的设置方法。 [示例目录](../examples/README.md) · [项目与命令行](implementation/project-cli.md) · [标准库指南](stdlib/README.md)
