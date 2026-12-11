# Lym math examples

[简体中文](README.md)

## Run the examples

Run from the repository root using the `$lymc` and `$lym` variables from the installation instructions. [Build and install from source](../../doc/getting-started.en.md#build-and-install-from-source)

- [Odd sums](src/oddsquares/OddSquares.lym) (`odds`) computes the sum of the first `n` odd numbers and proves by induction that it equals `n²`.
- [Horner's method](src/horner/Horner.lym) (`horner`) evaluates a polynomial with natural-number coefficients and proves that the result equals the power sum.

```sh
out=$(mktemp -d)
"$lymc" odds --project examples/math --jar "$out/odds.jar"
"$lym" "$out/odds.jar"
"$lymc" horner --project examples/math --jar "$out/horner.jar"
"$lym" "$out/horner.jar"
```

## Correctness of the Euclidean algorithm

The [loop-based GCD](loop-gcd/euclidtarget/Euclid.lym) uses the remainder to prove a strict decrease and preserves the set of common divisors to prove that the result is the greatest common divisor of the inputs. The project includes its proof definitions and lemmas and uses the bundled Prelude. [Division lemmas](loop-gcd/division/DivRemLaws.lymx) · [Common divisor lemmas](loop-gcd/divisibility/CommonDivisors.lymx)

```sh
out=$(mktemp -d)
"$lymc" check --project examples/math/loop-gcd
"$lymc" euclid --project examples/math/loop-gcd --jar "$out/gcd.jar"
"$lym" "$out/gcd.jar"
```
