# Lym

[English](README.md)

Lym 是一门支持机器核验证明的通用编程语言。你可以用对象、数组、循环和异常写普通程序，并为需要更强保证的部分添加契约和证明。人决定程序应当保证什么，人和 AI 工具都可以提出实现与证明，由内核核验证明。

Lym 0.1.0 是面向早期使用者的 alpha 版本，可以试用语言、证明系统和 JVM 后端。语法、诊断和工件格式可能随版本变化。共享编译工件时，请使用相匹配的工具链构建。

## 从源码安装

准备 JDK 25 和 OpenJDK Valhalla 28 早期访问版。Gradle Wrapper 用 JDK 25 启动守护进程，编译任务选用 JDK 28。运行安装后的工具时，将 `JAVA_HOME` 指向 JDK 28。启动脚本会启用 Java 预览功能。

在仓库根目录用 POSIX shell 执行以下命令，先将 `/path/to/jdk-28` 换成本机路径。

```sh
export JAVA_HOME=/path/to/jdk-28
./gradlew :toolchain:installDist :toolchain:installJvmDist :runtime-jvm:installDist

checker=./src/toolchain/build/install/lymc-checker/bin/lymc
lymc=./src/toolchain/build/install/lymc/bin/lymc
lym=./src/runtime-jvm/build/install/lym/bin/lym
mkdir -p build/demo
```

轻量检查器负责源码与证明检查。JVM 编译器也支持 `lymc check`，并可生成可执行的 JAR。独立运行器 `lym` 运行这些 JAR。

## 检查一个证明

将下面的代码保存为 `build/demo/AddZero.lymx`。定理证明对任意自然数 `n` 都有 `n + 0 = n`。后继分支使用归纳假设。随附 Prelude 的 [`plusZeroRight`](prelude/lym/math/nat/Arithmetic.lymx) 使用同样的证明。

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

## 库与信任边界

上述两个示例仅用随附的 Prelude。LymStdlib 独立维护。项目可以选用为当前工具链发布的 LymStdlib 版本，并使用其受检逻辑接口和配套 JVM 库。 [标准库指南](doc/stdlib/README.md)

内核核验证明项。信任摘要列出显式公理，包括导入带来的公理。受检定理在其前提下确立所陈述的命题。编译器对 JVM 降低做独立核验，运行生成的代码还依赖 Kotlin 编译器和 JVM。 [逻辑与信任](doc/stdlib/logic-axioms.md)

## 继续阅读

- [语言参考与受检契约](doc/language-reference/README.md)
- [项目、命令行与库发布](doc/implementation/project-cli.md)
- [可运行的程序与数学证明](examples/README.md)
- [文档目录](doc/README.md)

## 许可证

Lym 采用 [Apache License 2.0](LICENSE)。第三方组件沿用各自的许可证。
