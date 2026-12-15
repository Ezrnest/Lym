# Lym

[简体中文](README.zh-CN.md)

**Programming, Mathematics, and Proofs in One Language.**

Lym is a general-purpose programming language with dependent types and machine-checked proofs. Write software with functions, objects, mutable state, loops, and exceptions. Use types and contracts to say what your code should do, and prove the properties your callers need. Programs, mathematical definitions, and proofs can refer to one another and be shared across modules.

## Why Lym?

A sorting routine, its mathematical specification, and its correctness argument often live in different tools. When the routine changes, someone has to check that the argument still applies to the implementation. A caller who needs to know that sorting preserves duplicate elements has to find that guarantee and work out whether it covers the call.

Lym lets you state that guarantee about the actual routine and publish it alongside the callable interface. The language brings together the everyday constructs of a general-purpose language, the mathematical vocabulary of a proof assistant, and executable algorithms of the kind used in mathematical computing. You can start with ordinary code and add precision where it matters.

## A Taste of Lym

### A list lookup with an exact result

```lym source=examples/safe-indexing/verified/access/Index.lym
public fun elementAt<A: Type u>(xs: List<A>, index: Nat): A #total
    #requires { valid: listInBounds(xs, index) }
    #ensures { listAtValue(xs, index, result) } by proof {
        @exact(listGetAt(xs, index, valid))
    }
= listGet(xs, index, valid)
```

The named precondition supplies evidence that the index is in bounds. The postcondition says the result is the element at that position. The proof establishes that claim for any element type, and callers can use it in their own proofs. [Full source with imports and universe declaration](examples/safe-indexing/verified/access/Index.lym) · [Caller](examples/safe-indexing/demo/Main.lym)

### A dependent result from a mutable object

```lym source=examples/program-contracts/dependent-generator/dependentgenerator/DependentGenerator.lym
public fun generate<A: Type>(seed: A, n: Nat): Pair<Vec<A, n>, Nat> #nothrow {
    val g = Generator<A>(seed, 0, { k: Nat -> vecReplicate(k, seed) })
    g.action = following<A>(g)
    val result = g.action(n)
    return (result, g.calls)
}
```

`Generator` stores a replaceable function whose return type depends on its argument. For an input `k`, any function stored in the field has result type `Vec<A, k>`. As a result, the first component returned by `generate` has length `n` even though the function is read from mutable state. [Vector and generator definitions](examples/program-contracts/dependent-generator/dependentgenerator/DependentGenerator.lym)

### An in-place sort with a checked contract

```lym source=examples/program-contracts/quicksort/sortengine/Sort.lym
    public fun quicksort(n: Size, a: MutableArray<Nat,n>, lo: Nat, hi: Nat,
        ordered: natLe(lo,hi), bounded: natLe(hi,n.toNat)): Unit #terminating #nothrow
        #reads {a[lo ..< hi]} #modifies {a[lo ..< hi]} #decreases { minus(hi,lo) }
        #ensures { Rearranged(n,old(a.snapshot()),a.snapshot(),lo,hi) }
        #ensures { SortedBetween(n,a.snapshot(),lo,hi) } {
```

The caller supplies evidence that `lo ≤ hi ≤ n`. The checked contract restricts array access to the interval and guarantees that it ends up sorted, with the same number of occurrences of each value. It compares snapshots of the same array before and after the call. Other references to that array see the updates. [Implementation and proofs](examples/program-contracts/quicksort/sortengine/Sort.lym) · [Runnable client](examples/program-contracts/quicksort/sortclient/Use.lym)

## Language Highlights

- **Write everyday programs.** Use generics and higher-order functions to share algorithms, and classes, single inheritance, arrays, loops, and exception handling to organize executable code.
- **Express facts in types.** A type can record a length, a valid index, or the relationship between an argument and a result. Inductive definitions, universe polymorphism, dependent pattern matching, and equality give programs and mathematical proofs a common vocabulary.
- **Verify incrementally.** Add a precondition, a loop invariant, a bound on state changes, or a full correctness argument where a caller needs one. Ordinary type checks still apply. Static proof obligations must be discharged during checking, and eligible preconditions can be checked at runtime.
- **Extend proof automation in Lym.** A source-level `@tactic` can inspect a goal and local evidence and propose proof steps. The kernel checks the resulting proof. [Tactic examples](examples/README.en.md#tactics-and-dependent-types)
- **Compile and share checked code.** Compilation erases proofs and type information that execution does not need. It lowers supported programs to executable JVM code with representations for objects, arrays, and numbers. Libraries can publish checked signatures, contracts, and theorems for independent clients alongside a JVM implementation.

## Our Vision

We want Lym to be a shared environment for mathematics, scientific computing, and reliable software engineering. A researcher could publish an algorithm with a proof of its error bound. An engineer could reuse the algorithm and rely on that bound under its stated assumptions. Symbolic and numerical tools that produce checkable evidence are one direction for this work.

Humans and AI agents could contribute specifications, programs, mathematical results, and proof strategies that others can build on. People still have to decide which guarantees match their needs. The shared basis for accepting a result is its specification and checked evidence.

<a name="build-and-install-from-source"></a>
<a name="compile-and-run-your-first-program"></a>
<a name="运行第一个程序"></a>

## Getting Started

[Build the toolchain from source](doc/getting-started.en.md#build-and-install-from-source). Then run these commands in the same shell at the repository root.

```sh
out=$(mktemp -d)
"$lymc" second --project examples/safe-indexing --jar "$out/flags.jar"
"$lym" "$out/flags.jar"
```

The launcher prints `result: false`, the second element of the example list. The [Getting Started guide](doc/getting-started.en.md) also walks through checking a theorem and running your own first program.

## Project Status

This branch builds an alpha candidate for Lym **0.1.2** with source and proof checking, a bundled Prelude, and JVM compilation, execution, and library publication. Syntax, diagnostics, and artifact formats can change. Use matching toolchain builds when sharing compiled artifacts.

The [collection examples](examples/verified-collections/README.en.md) show how clients use public contracts to verify updates to a resizable list and a red-black tree. If you used an earlier 0.1.2 build, rebuild [LymStdlib](doc/stdlib/README.en.md#optional-lymstdlib-extension) with the matching compiler and update your clients.

- Read `xs.size`, `xs.capacity` and `tree.size` without parentheses. Lists also support `xs.isEmpty` and `for (i in xs.indices)`.
- Importing the corresponding [operator declarations](doc/language-reference/07-expressions-statements.md#运算符优先级与结合性) enables `4!`, `48 gcd 18` and `card s`. Ordinary functions still take parenthesized argument groups.

The JVM toolchain uses an early-access JDK and requires supported runtime representations for the entry point and the code it uses. Source tactics have a bounded planning API. Checked theorems depend on their stated assumptions and imported axioms, and execution also relies on the compiler and host environment. [Supported features and limits (Chinese)](doc/language-reference/capabilities.md) · [Execution and trust](doc/introduction.en.md#execution-and-trust)

## Documentation and Examples

- [Introduction](doc/introduction.en.md) explains the language through programs, proofs, and case studies.
- [Language reference (Chinese)](doc/language-reference/README.md) specifies syntax, types, contracts, and execution semantics.
- [Examples](examples/README.en.md) collects runnable projects and proof examples.
- [Library guide](doc/stdlib/README.en.md) covers the bundled Prelude and optional LymStdlib.
- [Documentation index](doc/README.en.md) links to the CLI, library publication, and implementation guides.
- [Contributing and verification (Chinese)](AGENTS.md) describes the project conventions and links to the verification tools.

## License

Lym is licensed under the [Apache License 2.0](LICENSE). Third-party components retain their own licenses.
