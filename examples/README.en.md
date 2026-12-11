# Examples

[简体中文](README.md)

Run from the repository root using the `$lymc` and `$lym` variables from the installation instructions. [Build and install from source](../README.md#build-and-install-from-source)

## Safe indexing across modules

```sh
out=$(mktemp -d)
"$lymc" check --project examples/safe-indexing
"$lymc" second --project examples/safe-indexing --jar "$out/flags.jar"
"$lym" "$out/flags.jar"
```

## Mathematical proofs and execution

[Run the math examples and check the Euclidean proof](math/README.en.md)

## Tactics and dependent types

```sh
out=$(mktemp -d)
"$lymc" list-index --project examples/proof-tactics --jar "$out/list-index.jar"
"$lym" "$out/list-index.jar"
"$lymc" prefix --project examples/proof-tactics --jar "$out/prefix.jar"
"$lym" "$out/prefix.jar"
"$lymc" check --project examples/dependent-evaluation
```

## Program contracts

[Run the program contract examples and check third-party proofs](program-contracts/README.en.md)
