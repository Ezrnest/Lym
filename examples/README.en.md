# Examples

[简体中文](README.md)

Follow [Getting started](../README.md) to build the tools and set `lymc` and `lym`. Run these commands from the repository root. Both demos use the bundled Prelude.

## Safe indexing across modules

The [four-file project](modules/verified-index/lym.project) passes the evidence required for list access and its return-value specification across modules. The `second` target returns `false`; `first` returns `true`.

```sh
out=$(mktemp -d)
"$lymc" check --project examples/modules/verified-index
"$lymc" second --project examples/modules/verified-index --jar "$out/flags.jar"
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

## Advanced examples

- [In-place quicksort with contracts](modules/hybrid-computation/README.md#完整契约快排) publishes swap, partition, and sort separately, then compiles, links, and runs a client with the providers' source trees removed.
- [Exceptional transactions, generic containers, and a circular list](modules/hybrid-computation/README.md#v043-异常事务泛型容器与环形链表) demonstrate how clients compose published contracts. The [third-party proof example](modules/hybrid-computation/README.md#第三方为已发布的工作体证明定理) publishes additional theorems about the same public worker.
- The [number-theory example](math/README.en.md#correctness-of-the-euclidean-algorithm) uses the optional LymStdlib extension.

The [test fixtures](fixtures/) and several advanced examples include intentionally rejected variants, performance inputs, and support files. Use the entry point listed in the relevant example. When checking a file directly under `fixtures/src/`, point `--source-root` to that directory.
