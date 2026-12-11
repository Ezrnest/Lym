# Lym 0.1.0 math examples

[简体中文](README.md)

## Run the examples

Run from the repository root using the `$lymc` and `$lym` variables from the installation instructions. [Build and install from source](../../README.md#build-and-install-from-source)

```sh
out=$(mktemp -d)
"$lymc" euclid --project examples/math --jar "$out/euclid.jar"
"$lym" "$out/euclid.jar"
"$lymc" odds --project examples/math --jar "$out/odds.jar"
"$lym" "$out/odds.jar"
"$lymc" horner --project examples/math --jar "$out/horner.jar"
"$lym" "$out/horner.jar"
```

## Correctness of the Euclidean algorithm

Check the recursive proof and run the loop-based implementation. These commands require LymStdlib 0.1.0 with the number-theory packages installed. [Extension guide](../../doc/stdlib/README.en.md#optional-lymstdlib-extension)

```sh
"$lymc" check --project examples/math/euclid-proof
out=$(mktemp -d)
"$lymc" euclid --project examples/math/loop-gcd --jar "$out/loop-gcd.jar"
"$lym" "$out/loop-gcd.jar"
```
