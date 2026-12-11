# Lym 0.43 math examples

[简体中文](README.md)

## Run with the installed tools

Run these commands from the Lym repository root using the `$lymc` and `$lym` variables from the installation instructions. All three targets use only the bundled Prelude. [Build and install from source](../../README.md#build-and-install-from-source)

```sh
out=$(mktemp -d)
"$lymc" euclid --project examples/math --jar "$out/euclid.jar"
"$lym" "$out/euclid.jar"
"$lymc" odds --project examples/math --jar "$out/odds.jar"
"$lym" "$out/odds.jar"
"$lymc" horner --project examples/math --jar "$out/horner.jar"
"$lym" "$out/horner.jar"
```

| Example | Computation and proof | JVM output |
| --- | --- | --- |
| [Euclidean algorithm](src/euclid/Euclid.lym) | Use the remainder to turn `(a, b)` into `(b, r)`. Each call in the strong recursion supplies evidence for `r < b`. The kernel checks `gcd(a, 0) = a` and `gcd(1071, 462) = 21`. The output also covers swapped arguments, one or both inputs being zero, and coprime inputs. | `[21, 21, 21, 0, 1]` |
| [Odd numbers sum to a square](src/oddsquares/OddSquares.lym) | Recursively sum the first `n` odd numbers. Induction proves that this sum equals `n²` for every natural number `n`. | `[0, 25, 100]` |
| [Horner's method](src/horner/Horner.lym) | For any list of natural-number coefficients and any natural number `x`, prove that Horner's recurrence equals summing the terms by power. The example uses coefficients `[3, 2, 5, 1]` in ascending order to represent `3 + 2x + 5x² + x³` and also checks `x = 0` and the empty polynomial. | `[155, 3, 0]` |

`lym` prints `result:` before each value shown in the table.

`gcd(1071, 462)` reduces its arguments to `(462, 147)`, then `(147, 21)`, and finally `(21, 0)`. Replacing `r` with the original divisor `Succ(previous)` in the recursive call in `gcdStep` would require proving that the divisor is strictly smaller than itself. The checker rejects the original remainder-bound evidence for that obligation.

## Correctness of the Euclidean algorithm

`gcdCorrect` proves that the strongly recursive implementation satisfies `IsGcd<gcd(a, b), a, b>` for all natural numbers `a, b`. The result divides both inputs, and every common divisor divides the result. The proof uses LymStdlib's quotient and remainder theorem `a = bq + r` to show that `(a, b)` and `(b, r)` have the same common divisors, then applies well-founded induction along `gcdStep`. [Full proof](euclid-proof/src/euclidproof/Correctness.lymx)

The loop-based `gcd` declares `#pure #terminating #nothrow` and uses `while` and `%` to update two local natural numbers. The set of common divisors is the loop invariant, the actual remainder proves the decrease, and the same `IsGcd` specification follows on exit. If the loop keeps the original divisor for the next iteration, the actual remainder bound cannot prove a strict decrease for that update. [Loop-based implementation](target/src/euclidtarget/Euclid.lym)

Both project manifests select LymStdlib `0.42.0`. If an interface, JVM library, and version descriptor published with Lym 0.43 and containing the number-theory packages are already installed, run `"$lymc" check --project examples/math/euclid-proof` directly. The commands below publish the packages used here in a temporary directory. Place a LymStdlib `0.42.0` source tree alongside Lym. The commands copy its manifest and four number-theory files into the temporary directory. [Release input checksums](../../tools/lym-stdlib-release-inputs.json)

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

Publication also writes `lym-stdlib-release.properties`, which records the filenames and digests of the matching interface and JVM library. `LYMC_OPTS` points the compiler to the temporary toolchain home, where it selects the version declared in the manifest. The loop-based target prints `result: [21, 21, 21, 0, 1]`.
