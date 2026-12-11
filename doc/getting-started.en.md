# Getting Started

[简体中文](getting-started.md) · [Lym](../README.md) · [Introduction](introduction.en.md)

Build the Lym toolchain, check a theorem about natural numbers, and compile a program that calls a generic function.

## Build and install from source

Install JDK 25 to run Gradle and a Valhalla JDK 28 early-access build to compile and run Lym. From the root of your Lym checkout, set the two paths and run the commands below in a POSIX shell. Keep the same shell and working directory for the rest of the guide.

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

Save this as `build/demo/AddZero.lymx`. The theorem proves `n + 0 = n` for every natural number. The successor case uses the induction hypothesis. The bundled Prelude uses the same proof in [`plusZeroRight`](../prelude/lym/math/nat/Arithmetic.lymx).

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

## Run a repository project

The Euclidean algorithm example uses a loop invariant and a decreasing measure to show that its loop terminates and returns the greatest common divisor.

```sh
"$lymc" euclid --project examples/math/loop-gcd --jar build/demo/gcd.jar
"$lym" build/demo/gcd.jar
```

The example runs five input pairs and prints `result: [21, 21, 21, 0, 1]`. [Source and proof](../examples/math/loop-gcd/euclidtarget/Euclid.lym)

The examples use the bundled Prelude. For your own projects, see the project manifest and library setup guides. [Example index](../examples/README.en.md) · [Projects and CLI (Chinese)](implementation/project-cli.md) · [Libraries](stdlib/README.en.md)
