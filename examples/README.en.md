# Examples

[简体中文](README.md)

Follow [Getting started](../README.md) to build the tools and set `lymc` and `lym`. Run the commands from the repository root.

Standalone examples put their packages next to `lym.project`. The main math project limits its source root to `math/src/` so its two subprojects can be checked separately.

| What to try | Example |
| --- | --- |
| Use a specification to access a list safely | [Safe indexing across modules](#safe-indexing-across-modules) |
| Prove a mathematical property and run the algorithm | [Mathematical proofs and execution](#mathematical-proofs-and-execution) |
| Write a tactic or express a dependent result | [Tactics and dependent types](#tactics-and-dependent-types) |
| Publish, prove, and link modules separately | [Advanced examples](#advanced-examples) |

## Safe indexing across modules

The [four-file project](safe-indexing/lym.project) passes the evidence required for list access and its return-value specification across modules. The `second` target returns `false`; `first` returns `true`.

```sh
out=$(mktemp -d)
"$lymc" check --project examples/safe-indexing
"$lymc" second --project examples/safe-indexing --jar "$out/flags.jar"
"$lym" "$out/flags.jar"
```

Expected output is `result: false`.

## Mathematical proofs and execution

[Horner evaluation](math/src/horner/Horner.lym) proves that the recurrence equals the power sum for every list of natural-number coefficients and every natural-number input. The JVM demo evaluates a nonzero input, zero, and an empty polynomial.

```sh
out=$(mktemp -d)
"$lymc" horner --project examples/math --jar "$out/horner.jar"
"$lym" "$out/horner.jar"
```

Expected output is `result: [155, 3, 0]`. The math directory also includes an inductive proof about sums of odd numbers and Euclid's algorithm. [Math examples](math/README.en.md)

## Tactics and dependent types

- The [stepping-tactic project](proof-tactics/lym.project) uses source tactics to find a list induction hypothesis and prove that each access while reading a prefix is in bounds. The `list-index` target returns `(7, 99)` and `prefix` returns `[4, 7]`.
- The [dependent return family](dependent-evaluation/lym.project) defines an expression evaluator whose return type depends on the expression index. Check it with `"$lymc" check --project examples/dependent-evaluation`.

## Advanced examples

- [In-place quicksort with contracts](program-contracts/README.md#完整契约快排) composes the swap, partition, and recursive sort contracts on one array and observes the values outside the sorted range.
- [Exceptional transactions, generic containers, and a circular list](program-contracts/README.md#异常事务泛型容器与环形链表) demonstrate how clients compose published contracts. The [third-party proof example](program-contracts/README.md#第三方为已发布的工作体证明定理) publishes additional theorems about the same public worker.
- The [number-theory example](math/README.en.md#correctness-of-the-euclidean-algorithm) uses the optional LymStdlib extension.

Regression fixtures and acceptance scripts are in the [test directory](../tests/README.md).
