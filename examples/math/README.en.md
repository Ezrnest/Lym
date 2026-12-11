# Lym 0.1.0 math examples

[简体中文](README.md)

## Run the examples

Run from the repository root using the `$lymc` and `$lym` variables from the installation instructions. [Build and install from source](../../README.md#build-and-install-from-source)

```sh
out=$(mktemp -d)
"$lymc" odds --project examples/math --jar "$out/odds.jar"
"$lym" "$out/odds.jar"
"$lymc" horner --project examples/math --jar "$out/horner.jar"
"$lym" "$out/horner.jar"
```

## Correctness of the Euclidean algorithm

The [LymStdlib repository](https://github.com/Ezrnest/LymStdlib) provides a correctness check for `natGcd` and two runnable GCD examples.
