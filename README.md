# Lym

[简体中文](README.zh-CN.md)

Lym is a general-purpose programming language with machine-checked proofs. You can write programs with objects, arrays, loops, and exceptions, then add contracts and proofs to the parts that need stronger guarantees. People decide what the program should guarantee. People and AI tools can propose code and proofs, and the kernel checks the proofs.

Lym 0.1.0 is an alpha for exploring the language, its proof system, and the JVM backend. Syntax, diagnostics, and artifact formats can change between versions. Use matching toolchain builds when sharing compiled artifacts.

## Build and install from source

Install JDK 25 for Gradle and a Valhalla JDK 28 early-access build for compiling and running Lym. From the repository root, replace both JDK paths and run these commands in a POSIX shell. Keep using that shell for the commands below.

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

The lightweight checker handles source and proofs. The JVM compiler also supports `lymc check` and builds executable JARs. The separate `lym` launcher runs those JARs.

## Check a proof

Save this as `build/demo/AddZero.lymx`. The theorem proves `n + 0 = n` for every natural number. The successor case uses the induction hypothesis. The bundled Prelude uses the same proof in [`plusZeroRight`](prelude/lym/math/nat/Arithmetic.lymx).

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

<a id="运行第一个程序"></a>

## Compile and run your first program

Save this as `build/demo/Main.lym`. The generic `identity` function promises to return its input. Its callers use that contract with both `Nat` and `Bool`.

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

The launcher prints `result: (7, false)`.

## Run the repository examples

Run the verified loop-based Euclidean algorithm from the repository root.

```sh
"$lymc" euclid --project examples/math/loop-gcd --jar build/demo/gcd.jar
"$lym" build/demo/gcd.jar
```

[More examples](examples/README.en.md)

## Libraries and trust

The examples in this repository use the bundled Prelude. To add the optional standard library to a project of your own, install and select a matching LymStdlib release. [LymStdlib setup](https://github.com/Ezrnest/LymStdlib) · [Library guide](doc/stdlib/README.en.md#optional-lymstdlib-extension)

The kernel checks proof terms. Explicit axioms are recorded in the trust summary, including axioms carried by imports. A checked theorem establishes its stated proposition under its assumptions. The compiler independently checks its JVM lowering, and running the resulting code also relies on the Kotlin compiler and the JVM. [Logic and trust (Chinese)](doc/stdlib/logic-axioms.md)

## Learn more

- [Language reference and checked contracts (Chinese)](doc/language-reference/README.md)
- [Projects, commands, and library publication (Chinese)](doc/implementation/project-cli.md)
- [Documentation index](doc/README.en.md)

## License

Lym is licensed under the [Apache License 2.0](LICENSE). Third-party components retain their own licenses.
