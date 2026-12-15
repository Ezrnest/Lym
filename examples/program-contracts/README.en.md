# Program contracts and separate modules

[简体中文](README.md)

Run from the repository root using the `$lymc` and `$lym` variables from the installation instructions. Standalone examples require only the bundled Prelude. [Build and install from source](../../doc/getting-started.en.md#build-and-install-from-source)

## Composing two total functions

The [combinator](composition/composition/Compose.lymx) takes a proof that the first callback produces an input accepted by the second one. The [ticket module](composition/tickets/Tickets.lymx) proves that each issued ticket is valid for reading. The [client](composition/ticketclient/Client.lym) uses the public postcondition to prove that the ticket number increases by one. The example returns 42 for input 41.

```sh
project=examples/program-contracts/composition
out=$(mktemp -d)
"$lymc" sample --project "$project" --jar "$out/main.jar"
"$lym" "$out/main.jar"
```

## Composing stateful callbacks that can throw

The [combinator](composition/pipeline/Compose.lym) takes a shared cell and two callbacks. It starts the first call when it receives the input. The [client](composition/issueclient/Client.lym) proves that success increments the ticket number once and the counter twice. Failure increments the counter once or twice. The handler returns 1 or 2 by comparing the exception with the original objects.

```sh
project=examples/program-contracts/composition
out=$(mktemp -d)
"$lymc" effects --project "$project" --jar "$out/main.jar"
"$lym" "$out/main.jar"
```

The counter starts at 10. The output `[(42, 12), (1, 11), (2, 12)]` covers success, both callbacks set to fail, and only the second callback set to fail. If the first callback throws, the second is skipped.

## A single invocation and handle publication

The [once function](composition/actions/Once.lym) guarantees one counter increment on return and on failure. The [client](composition/consumer/Once.lym) also checks the exception identity. The second function, `counted`, calls its argument through a local alias and promises `#noescape(f)` for that handle. The output is `[[6, 6, 7, 7], [1, 6, 7, 7]]`. The leading 1 on the second row identifies the original exception.

```sh
out=$(mktemp -d)
"$lymc" once --project examples/program-contracts/composition --jar "$out/main.jar"
"$lym" "$out/main.jar"
```

## One sorting contract, two algorithms

The [sorting contract](sorting/sortlaw/Sorting.lymx) uses the [total preorder and permutation definitions](../../prelude/lym/collections/sorting/Order.lymx) from Prelude. The supplied comparison determines sortedness. A permutation proof accounts for every element. [Insertion sort](sorting/insertion/Insertion.lymx) inserts each element into a sorted suffix. [Selection sort](sorting/selection/Selection.lymx) scans for a minimum and uses length preservation to show that the next round has exactly one fewer element. Each proves `#satisfies(sorting(o))`.

A [third party](sorting/analysis/Counts.lymx) imports only the specification and Prelude. The number of matches for any Boolean test is invariant under a permutation, so membership is preserved. An equality test counts repeated elements. The [client](sorting/sortdemo/Main.lym) exercises ascending and descending orders, an empty list and a singleton. Both algorithms return `[1, 1, 1, 2, 3, 3]` for the first input.

```sh
project=examples/program-contracts/sorting
out=$(mktemp -d)
"$lymc" check --project "$project"
"$lymc" runSort --project "$project" --jar "$out/main.jar"
"$lym" "$out/main.jar"
```

## Exceptional transactions, generic containers, and a circular list

Choose a project directory and run target from the table.

| Example | Project directory | Run target | Purpose |
| --- | --- | --- | --- |
| [Exceptional transactions](transactions/lym.project) | `transactions` | `outcomes` or `admissions` | Checks transfer admission and observes account balances after success, an exception after debit, and explicit rollback. |
| [Fixed-size buffer](buffer/lym.project) | `buffer` | `buffer` | Names private array slots and stamps through logical properties, updates one slot through a callback, and proves read-after-write for any element type and length. The alias test prints `[4, 9, 7]`. |
| [Generic container](containers/lym.project) | `containers` | `container` | Uses the container specification and proofs supplied by a policy to check the values written and read back. |
| [Doubly linked circular list](ring/lym.project) | `ring` | `ring` | Inserts a node, proving that the list remains circular and the spare field keeps its original value. |
| [Bound virtual method with a precondition](bound-slot/lym.project) | `bound-slot` | `guarded` or `slots` | Binds a virtual method through a parent type and uses the actual receiver's contract to check the result and modification range. |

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

| Example | Project directory | Run target | Purpose |
| --- | --- | --- | --- |
| [Universe-polymorphic factory](universe-factory/lym.project) | `universe-factory` | `compare` | Uses one generic factory at two universe levels and calls each closure to recover its captured value. |
| [Dependent reply](ranked-reply/lym.project) | `ranked-reply` | `sample` | Calls a closure with captured data and proves that the reply contains the request number passed to that call. |
| [Dependent generator stored in a field](dependent-generator/lym.project) | `dependent-generator` | `sample` | Reads a closure from a field and returns a recursively generated vector of input length `n` together with the call count. |

## Replacing dependent storage during cleanup

The [warehouse](replacement/cells/Store.lym) updates capacity and its matching mutable array as one record. The [client](replacement/use/Main.lym) throws before or after a replacement, or returns normally. Each row gives the exception identity check, capacity and array identity. The last three runs install a final record of capacity 3 in `finally`.

```sh
out=$(mktemp -d)
"$lymc" main --project examples/program-contracts/replacement --jar "$out/replacement.jar"
"$lym" "$out/replacement.jar"
```

Expected result is `[[1, 0, 0], [1, 2, 2], [0, 2, 2], [1, 3, 3], [1, 3, 3], [0, 3, 3]]`.

## Third-party proofs about a published worker

A third party proves theorems about a published program. The client combines theorems about receiver equality and preservation of registered closures for a record operation.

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

Sorts a window of a mutable array in place. Swap, partition, and recursion contracts establish order and preserve element multiplicities. The example observes sentinel values outside the window through an array alias.

```sh
project=examples/program-contracts/quicksort
out=$(mktemp -d)
"$lymc" check --project "$project"
"$lymc" sort --project "$project" --jar "$out/quicksort.jar"
"$lym" "$out/quicksort.jar"
```
