# Introduction to Lym

[简体中文](introduction.md) · [Lym](../README.md) · [Getting Started](getting-started.en.md)

## Why Lym Exists

A sorting routine might live in an application, its correctness argument in a proof assistant, and the mathematical laws it relies on in a paper. When the routine changes, someone has to keep those descriptions aligned. When an AI agent proposes an implementation and a proof, the same question arises. Does the proof apply to the code that will run, and does it cover the behavior callers need?

General-purpose languages make it practical to build and deploy software. Proof assistants let us state and check precise mathematical claims. Mathematical computing systems let us explore ideas by running algorithms. Lym brings these activities into one language. A mathematical relation can serve as a program's specification, a proof can establish that the implementation satisfies it, and callers can use the resulting guarantee in their own code. Proofs and programs can evolve together because the checker sees the connection between them.

You can start with ordinary code. When a return value, a state change, or an exceptional exit matters to a caller, you can state that property at the program's boundary and prove it where the relevant code and evidence are available.

## Programming in Lym

Lym has familiar building blocks for everyday software. Functions can accept and return other functions. Classes group state with behavior, and single inheritance supports method overrides. Arrays and loops give direct ways to work with a sequence of values. Recursion follows the structure of data, and `try`, `catch`, and `finally` handle exceptions. Two references to the same mutable object observe the same updates, even when they have different class views. [Bound methods and aliases](../examples/program-contracts/bound-slot/virtualcontainer/BoundSlot.lym)

The generator below combines ordinary objects with a dependent function type. Its `action` field can be reassigned, and its type requires any replacement to return a length-`n` vector on normal return from a call with `n`. Each parameter group of `following` corresponds to one call. The first call, `following<A>(g)`, returns a closure that captures `g`. Passing `n` to that closure increments the counter and, for a nonempty vector, reads the current action to generate the tail.

```lym source=../examples/program-contracts/dependent-generator/dependentgenerator/DependentGenerator.lym
class Generator<A: Type>(val seed: A, var calls: Nat, var action: fun(n: Nat): Vec<A, n> #nothrow)

fun <A: Type> following(g: Generator<A>)(n: Nat): Vec<A, n> #nothrow {
    g.calls = Succ(g.calls)
    when (n) {
        case Zero => Vec.nil<A>
        case Succ(k) => {
            val selected = g.action
            val tail = selected(k)
            Vec.cons<A, k>(g.seed, tail)
        }
    }
}
```

The public function `generate` installs that closure and calls it. Its signature gives callers a vector of length `n`, a natural-number counter, and a `#nothrow` guarantee. A caller that needs a specific counter value or a guarantee about the vector's elements would need additional evidence. The client in another package can keep the length in its own signature when forwarding the call. A library can also publish a checked interface for independent clients and supply a JVM implementation when it is time to link and run. [Full generator](../examples/program-contracts/dependent-generator/dependentgenerator/DependentGenerator.lym) · [Client](../examples/program-contracts/dependent-generator/generatorclient/DependentGeneratorClient.lym) · [Library publication (Chinese)](implementation/kotlin-library.md)

## Types That Express Knowledge

A type such as `List<A>` depends on an element type. A dependent type can also take a value as an index, so `Vec<A, n>` describes vectors with a particular length. Its constructors explain where that length comes from. The empty vector has length zero. Adding a head to a tail of length `n` produces a vector of length `Succ(n)`.

```lym source=../examples/program-contracts/dependent-generator/dependentgenerator/DependentGenerator.lym
public inductive class Vec<A: Type u, size: Nat>: Type u {
    case nil: Vec<A, Zero>
    case cons<n: Nat>(head: A, tail: Vec<A, n>): Vec<A, Succ(n)>
}
```

When `vecReplicate` matches on `n`, the result type is specialized in each branch. The zero branch can return `nil`. The successor branch makes a recursive call for the shorter vector and prepends an element. The generated vector therefore fits the declared result type in both branches. The same idea applies to arrays. `MutableArray<A, n>` and `Index<n>` share a size, so a valid index for that size can be passed around and used to access the array. [Vector definition and implementation](../examples/program-contracts/dependent-generator/dependentgenerator/DependentGenerator.lym) · [Checked indexing (Chinese)](stdlib/conditionals-and-indexing.md)

The `u` in `Type u` is a universe parameter. It lets the definition apply across levels in the hierarchy of types. Inductive definitions describe both data and mathematical objects, and dependent pattern matching lets each case refine what is known about its indices. A proposition lives in `Prop` and evidence for it is a term of that proposition. You can quantify over values, functions, and predicates, use equalities to substitute in dependent types, and make later parameters depend on evidence available from earlier ones. This is how mathematical facts become part of a program interface. [Types and propositions (Chinese)](language-reference/06-types-and-propositions.md)

## From Programs to Verified Programs

Consider looking up the element at a zero-based list index. The simplest interface can accept any index and return an `Option<A>`. The Prelude's `listLookupAt` returns the element as `some` when it is present and `none` when the index is out of bounds. Its caller handles the outcome.

```lym source=../prelude/lym/collections/ListIndex.lymx
public fun <A: Type u> listLookupAt(xs: List<A>, index: Nat): Option<A> #transparent = lookupAt(xs, index)
```

A caller that already knows the index is valid can use a more precise interface. The Prelude's `listGet` takes evidence of `listInBounds(xs, index)` and returns an `A` directly. The evidence refers to the actual list and index. In the empty-list branch it would be a proof of `False`, so that branch is impossible for a valid call. On a nonempty list the function either returns the head or recurses on the tail with the smaller index. [Both lookup interfaces](../prelude/lym/collections/ListIndex.lymx)

```lym source=../prelude/lym/collections/ListIndex.lymx
public fun <A: Type u> listGet(xs: List<A>, index: Nat, valid: listInBounds(xs, index)): A #transparent = when (xs) {
    case List.nil => falseElim<A>(valid)
    case List.cons(head, tail) => when (index) {
        case Zero => head
        case Succ(previous) => listGet<A>(tail, previous, valid)
    }
}
```

The [safe-indexing project](../examples/safe-indexing) packages that lookup as `elementAt`. Its contract names the admission evidence `valid` so the function can pass it to `listGet`. Its postcondition says the returned value is the one at the requested position. This guarantee is stronger than returning a value of type `A` after a valid access.

```lym source=../examples/safe-indexing/verified/access/Index.lym
public fun <A: Type u> elementAt(xs: List<A>, index: Nat): A #total
    #requires (valid: listInBounds(xs, index))
    #ensures { listAtValue(xs, index, result) } by proof {
        @exact(listGetAt(xs, index, valid))
    }
= listGet(xs, index, valid)
```

The local `by proof` block applies `listGetAt` to the actual arguments and evidence in the body. That Prelude theorem proves the lookup algorithm correct by induction on the list, for any index with bounds evidence. The wrapper can reuse it directly because it executes the very lookup that appears in the theorem. [Full contract](../examples/safe-indexing/verified/access/Index.lym) · [Lookup theorem](../prelude/lym/collections/ListIndex.lymx)

The postcondition crosses a package boundary when `readFlag` calls `elementAt`. The checker uses the caller's precondition to admit the call and the callee's postcondition to establish the return guarantee. The next package exposes the same guarantee as the theorem `flagAt`. [Caller](../examples/safe-indexing/verified/flags/Flags.lym) · [Public theorem](../examples/safe-indexing/verified/api/Proofs.lym)

Ordinary type checking establishes that an index here is a `Nat` and that the caller receives the right element type. A compile-time proof establishes a proposition about those values. For this plain `#requires`, an ordinary program call that lacks evidence can run the registered decision procedure before entering the body and raise an exception if the index is invalid. The body's `#total` guarantee covers purity, termination, and absence of exceptions once the precondition holds. Use `#requires static` when every caller must establish the condition at compile time. Calls in proofs and `.lymx` files already require static evidence. [Contracts and admission rules (Chinese)](language-reference/10-contracts.md)

## Verifying Real Software

### Sorting part of a mutable array

Suppose a caller wants to sort one window of an array. A useful specification promises three things. The selected values end up in order, repeated values keep their original counts, and the rest of the array stays as it was. The caller should be able to observe the sorted values through any reference to the same array.

The quicksort example states these properties on the function that actually writes to the array. Its `ordered` and `bounded` parameters establish `lo ≤ hi ≤ n`, and the read and write ranges describe the half-open window `[lo, hi)`. The contract compares snapshots of the same array before and after the call. `Rearranged` preserves multiplicities and values outside the window, while `SortedBetween` establishes order within it. [Full quicksort implementation](../examples/program-contracts/quicksort/sortengine/Sort.lym) · [Definitions of the sorting properties](../examples/program-contracts/quicksort/sortorder/PartitionOrder.lymx)

```lym source=../examples/program-contracts/quicksort/sortengine/Sort.lym
    public fun quicksort(n: Size, a: MutableArray<Nat,n>, lo: Nat, hi: Nat,
        ordered: natLe(lo,hi), bounded: natLe(hi,n.toNat)): Unit #terminating #nothrow
        #reads {a[lo ..< hi]} #modifies {a[lo ..< hi]} #decreases { minus(hi,lo) }
        #ensures { Rearranged(n,old(a.snapshot()),a.snapshot(),lo,hi) }
        #ensures { SortedBetween(n,a.snapshot(),lo,hi) } {
```

The partition loop uses swaps and maintains facts about the scanned region, the pivot, and the multiplicities. After partitioning, the two recursive calls sort smaller windows. Each call's contract supplies the facts needed to join the two sorted regions around the pivot. The `#decreases` measure is the window length and establishes progress for both recursive calls. In the runnable client, reads through a second reference observe the sorted window and the original sentinel values on either side. [Partition loop](../examples/program-contracts/quicksort/partitionloop/Partition.lym) · [Runnable client](../examples/program-contracts/quicksort/sortclient/Use.lym)

### Describing a failure and recovering from it

A handler can run after some writes have already happened. In the account example, `transfer` first debits the source account. If it throws at that point, the caller receives the original exception object and can still observe the debit. The two kinds of postcondition describe the two exits separately. `old(...)` refers to the value at entry, and `#requires static` asks the caller for evidence that the two references denote distinct accounts. [Full account example](../examples/program-contracts/transactions/transactions/Transactions.lym)

```lym source=../examples/program-contracts/transactions/transactions/Transactions.lym
public fun transfer(src: Account, dst: Account, amount: Nat, fail: Bool, issue: RuntimeException): Unit
    #terminating #throws RuntimeException
    #requires static (apart : sameRef(src,dst) == false)
    #reads {src.balance,dst.balance} #modifies {src.balance,dst.balance}
    #ensures { fail == false }
    #ensures { src.balance == minus(old(src.balance),amount) }
    #ensures { dst.balance == plus(old(dst.balance),amount) }
    #ensures throws { (src.balance == minus(old(src.balance),amount)) ∧ (dst.balance == old(dst.balance)) ∧ (error == issue) ∧ (fail == true) }
{
    src.balance = minus(src.balance,amount)
    if (fail) { throw issue }
    dst.balance = plus(dst.balance,amount)
}
```

`transferOrRollback` saves the source balance, catches the exception, explicitly restores the balance, and returns the caught object in an `Option`. Its contract establishes that both balances equal their entry values on failure. The example uses natural-number balances and models a failure indicated by a flag. Its companion `admit` function shows where a sufficient-funds check can supply evidence about the balance it observed. [Account implementation](../examples/program-contracts/transactions/transactions/Transactions.lym) · [Runnable outcomes](../examples/program-contracts/transactions/transactionclient/TransactionClient.lym)

### Publishing a proof about someone else's program

A library author can publish a checked interface for an executable module. A second author can import that interface and publish a theorem about the program's public computation. A third module can import both interfaces and use the theorem in its own proofs.

In the meter example, `record` writes to an actual object's field. The independent proof package establishes, among other facts, that a completed `record` call preserves the closures that were already registered for execution. The client combines that theorem with one that equates the preparations for two calls with the same receiver and amount. The conclusion identifies the public computation it describes, so a client changing to a different operation must justify the corresponding claim about that operation. [Program provider](../examples/program-contracts/user-proofs/provider) · [Proof package](../examples/program-contracts/user-proofs/proof-author/laws/Updates.lymx) · [Client proof](../examples/program-contracts/user-proofs/client/thirdparty/Use.lymx) · [Build and link the client](../examples/program-contracts/README.en.md#third-party-proofs-about-a-published-worker)

## Mathematics and Computation

Euclid's algorithm finds a greatest common divisor by repeatedly replacing `(left, right)` with `(right, left % right)`. To justify the implementation, the example defines divisibility as a proposition and uses laws about quotient and remainder. The loop invariant says that the current pair has exactly the same common divisors as the inputs. The remainder is smaller than the nonzero divisor, which proves termination. When `right` is zero, a lemma turns the invariant into the postcondition `IsGcd<result, a, b>`. [Euclid's algorithm](../examples/math/loop-gcd/euclidtarget/Euclid.lym) · [Divisibility and GCD laws](../examples/math/loop-gcd/divisibility/CommonDivisors.lymx)

The divisibility lemmas serve both the mathematical proof and the verification of the executable loop. A caller of `gcd` can use its postcondition while another algorithm can reuse the divisibility lemmas directly. In the ordinary execution of `gcd`, the quotient used only in the proof is a `ghost` value. The loop computes the remainder and updates its two variables.

Over time, the same approach could support symbolic algebra, numerical analysis and scientific computing. A symbolic simplifier could return a reduced expression with an equality proof. A solver could return a numerical result with a proved error bound under a stated model. Together these tools could grow into a computer algebra environment where users can inspect and reuse the mathematics behind a computation.

## Programmable Reasoning

Theorems record facts that have already been proved. A tactic is a program for finding or assembling a proof. Writing a tactic in Lym lets a library author use the same functions, datatypes, and lemmas that a handwritten proof would use.

In the list-index example, an induction proof compares a recursive lookup with an optional lookup that uses a fallback. In the successor case, the tactic below reads the current goal's local bindings, finds an induction hypothesis, and proposes applying it to `previous` and `fallback`. The proof block invokes it with `@finishReadStep(previous, fallback)`. [Full tactic and its use](../examples/proof-tactics/listindex/Main.lym)

```lym source=../examples/proof-tactics/listindex/Main.lym
@tactic
private fun finishReadStep(previous: ProofRef, fallback: ProofRef): ProofPlan #total =
    proofStepping(unit, { _: Unit -> { goal: ProofGoal -> when (inductionHypothesis(goal.locals())) {
        case Option.some(ih) => ProofStep.perform<Unit, ProofPlan>(ProofAction.exactWith(ih, [previous, fallback]), unit)
        case Option.none => ProofStep.fail<Unit, ProofPlan>("this branch needs a list induction hypothesis")
    } } })
```

The current source API offers views of goals and local evidence, checked proof actions, and ways to compose steps under a budget. A tactic can fail and leave the obligation open. When it succeeds, the kernel checks the resulting proof. Library authors can build more capable search procedures on top of these rules, and results proposed by external solvers need evidence the kernel can check. [Proof language and tactic API](language-reference/11-proof-language.md)

## Execution and Trust

Lym checks the source, then its kernel checks the core definitions and proof terms. The compiler erases proof values and compile-time-only type and `ghost` data. A value that the running program actually uses, such as a length, still needs a runtime source. Erasure preserves evaluation order, object identity, mutations, and exceptions. For supported entry points, the backend chooses runtime representations and generates Kotlin for JVM compilation. Objects use JVM references, arrays use JVM storage, and the language offers both exact integers and fixed-width numerical types. [Erasure and execution](language-reference/18-erasure-semantics.md) · [Numeric types](stdlib/numbers.md)

| Evidence | What it establishes |
| --- | --- |
| A kernel-checked theorem | The stated property for the inputs and states it quantifies over, under its premises and axioms. |
| A certificate for one calculation | The stated claim for those inputs and that result, when accompanied by evidence the checker accepts. |
| Independent compiler conversion checking | The checked correspondence between a program and the intermediate representation used for export. |
| A test or a JVM run | What the selected executable did for the tested inputs in that environment. |

The public `lym` launcher reports the observed result or exception for the run, as in the last row of the table. A theorem's scope comes from its statement. Deciding whether that statement captures a real requirement is a separate task. Axioms are explicitly declared and imported, and the trust summary reports them across the module's imports. A project that selects a native host binding declares the assumption linking that host implementation to the checked source definition. Kernel checking relies on the Kotlin implementation of the kernel. Running exported code also relies on the code generator, the host compiler, and the JVM. [Language and trust boundaries](language-reference/02-language-layers.md#信任边界) · [Trust summary](language-reference/19-diagnostics-trust-build.md#192-trust-summary) · [Native bindings](implementation/native-execution.md)

## A Shared Ecosystem for Humans and AI

Imagine a researcher and a software team sharing a numerical routine. An agent could help formalize the desired error bound, explore a counterexample, or propose an implementation and a proof. A researcher could review the numerical assumptions while a developer checks that the proposed interface fits the software. Once checked, the implementation, the theorem, and the tactics that helped prove it could be published for the next team to use.

Lym's long-term goal is to make that workflow practical across mathematics, scientific computing, and software engineering. People and agents could contribute at different points, from refining requirements and designing components to exploring conjectures, building algorithms, or developing proof strategies. Each contribution would carry the specification and dependencies needed to understand what was established. The next contributor could inspect and reuse the result without repeating the original conversation or relying on who produced it.

## Current Status and Road Ahead

Lym 0.1.0 is an alpha. You can check dependent definitions, prove theorems and supported contracts, write source tactics, compile projects for the JVM, and publish checked interfaces and separately compiled implementations. The bundled Prelude provides the core types and operations. A matching LymStdlib release extends them with collections and formal mathematics. [Getting started](getting-started.en.md) · [Library guide](stdlib/README.en.md)

Syntax, diagnostics, and artifact formats can change during the alpha. Use matching toolchain builds when sharing compiled artifacts. Richer combinations of callback contracts and state effects remain active work, and JVM export requires supported runtime representations. The capability guide documents the combinations available today. [Supported features and limits](language-reference/capabilities.md)

The longer-term work includes deeper mathematical libraries and proof automation, tools for scientific computing and software development, and infrastructure for sharing checked results among people and agents. Selected toolchain components are also candidates for implementation and verification in Lym itself, starting with pieces whose specifications and deployment boundaries can be stated precisely. [Roadmap](roadmap/README.md)
