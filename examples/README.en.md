# Examples

[简体中文](README.md)

Run from the repository root using the `$lymc` and `$lym` variables from the installation instructions. The examples use the bundled Prelude and include any additional source dependencies in their own directories. [Build and install from source](../doc/getting-started.en.md#build-and-install-from-source)

## Safe indexing across modules

A caller supplies evidence that a list index is valid. The return-value contract lets the caller prove that the first element is `true` and the second is `false`.

```sh
out=$(mktemp -d)
"$lymc" check --project examples/safe-indexing
"$lymc" second --project examples/safe-indexing --jar "$out/flags.jar"
"$lym" "$out/flags.jar"
```

## Mathematical proofs and execution

These examples prove the odd-sum identity, the equivalence of Horner's method and the power sum, and the correctness of the Euclidean loop. Each runs on concrete inputs. [Math examples](math/README.en.md)

## Tactics and dependent types

- `list-index` uses a stepping tactic to select the list induction hypothesis and prove that an out-of-bounds lookup returns the fallback.
- `prefix` uses a tactic to derive each list access bound from the bound on the prefix length.
- `dependent-evaluation` defines a type-indexed expression evaluator and checks the results of natural-number and boolean expressions.

```sh
out=$(mktemp -d)
"$lymc" list-index --project examples/proof-tactics --jar "$out/list-index.jar"
"$lym" "$out/list-index.jar"
"$lymc" prefix --project examples/proof-tactics --jar "$out/prefix.jar"
"$lym" "$out/prefix.jar"
"$lymc" check --project examples/dependent-evaluation
```

## Program contracts

The examples cover exceptional transfers, generic containers, a circular list, quicksort with contracts, and a client that uses a program and proofs published by different authors. [Program contract examples](program-contracts/README.en.md)

## Separately published collections

[Collections and standalone clients](verified-collections/README.en.md) demonstrate a growable list, shared views, red-black tree repair, callback failures and compilation after the library sources have been removed.
