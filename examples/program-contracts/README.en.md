# Program contracts and separate modules

[简体中文](README.md)

Run from the repository root using the `$lymc` and `$lym` variables from the installation instructions. Standalone examples require only the bundled Prelude. [Build and install from source](../../README.md#build-and-install-from-source)

## Exceptional transactions, generic containers, and a circular list

Choose a project directory and run target from the table.

| Example | Project directory | Run target |
| --- | --- | --- |
| [Exceptional transactions](transactions/lym.project) | `transactions` | `outcomes` or `admissions` |
| [Generic container](containers/lym.project) | `containers` | `container` |
| [Doubly linked circular list](ring/lym.project) | `ring` | `ring` |
| [Bound virtual method with a precondition](bound-slot/lym.project) | `bound-slot` | `guarded` or `slots` |

```sh
project=examples/program-contracts/transactions
target=outcomes
out=$(mktemp -d)
"$lymc" check --project "$project"
"$lymc" "$target" --project "$project" --jar "$out/main.jar"
"$lym" "$out/main.jar"
```

### Higher-order factories and generators

Use the same commands with the corresponding project and target.

| Example | Project directory | Run target |
| --- | --- | --- |
| [Universe-polymorphic factory](universe-factory/lym.project) | `universe-factory` | `compare` |
| [Dependent reply](ranked-reply/lym.project) | `ranked-reply` | `sample` |
| [Dependent generator stored in a field](dependent-generator/lym.project) | `dependent-generator` | `sample` |

## Third-party proofs about a published worker

To check and run the client, use the interfaces published by the [program provider](user-proofs/provider) and [proof author](user-proofs/proof-author). Set `ACT_INTERFACE` and `LAWS_INTERFACE` to the interface paths and the corresponding `_SHA256` variables to the published digests. Running the client also requires the provider's `ACT_JVM` and `ACT_JVM_SHA256`. [Library publishing guide](../../doc/implementation/kotlin-library.md#分别发布接口与实现)

```sh
project=examples/program-contracts/user-proofs/client
"$lymc" check --project "$project" \
  --library "$ACT_INTERFACE" "$ACT_INTERFACE_SHA256" \
  --library "$LAWS_INTERFACE" "$LAWS_INTERFACE_SHA256"

out=$(mktemp -d)
"$lymc" observe --project "$project" \
  --library "$ACT_INTERFACE" "$ACT_INTERFACE_SHA256" \
  --library "$LAWS_INTERFACE" "$LAWS_INTERFACE_SHA256" \
  --jvm-library "$ACT_JVM" "$ACT_JVM_SHA256" --jar "$out/observe.jar"
"$lym" "$out/observe.jar"
```

## In-place quicksort with contracts

```sh
project=examples/program-contracts/quicksort
out=$(mktemp -d)
"$lymc" check --project "$project"
"$lymc" sort --project "$project" --jar "$out/quicksort.jar"
"$lym" "$out/quicksort.jar"
```
