# Libraries

[简体中文](README.md)

## Bundled Prelude

The toolchain bundles the [Prelude sources](../../prelude/lym) and the information the checker needs to install them. The Prelude provides basic datatypes such as `Nat`, `Bool`, `List`, `Option`, and `Result`, along with arithmetic, arrays, text, and logic. The getting-started examples work with the bundled Prelude. [Examples](../../examples/README.en.md)

The constructive Prelude has no explicit axiom dependencies. Choice, excluded middle, function and proposition extensionality, and quotient soundness are supplied by opt-in modules. The checker's trust report lists the explicit axioms used by the checked module and its imports. [Axioms and trust](logic-axioms.md) (Chinese)

| Looking for | Start here |
| --- | --- |
| Collections and safe indexing | [Prelude collections](../../prelude/lym/collections) · [Indexing guide](conditionals-and-indexing.md) |
| Text, characters, and decimal parsing | [Prelude text](../../prelude/lym/text) · [Text guide](checked-text.md) · [Decimal parsing](checked-decimal-text.md) |
| Computational evidence and equality | [Boolean reflection](bool-reflection.md) · [Equality and transport](equality-and-transport.md) |
| Package ownership and dependencies | [Prelude organization](organization.md) |

The linked reference guides are in Chinese.

## Optional LymStdlib extension

LymStdlib provides additional algorithms and mathematical results. It has its own source repository and version. Publish a checked interface and a JVM library with the compiler version you use to consume them. Install the two files and their version descriptor under `extensions/LymStdlib/<version>/` in the toolchain home. In a project manifest, use `dependency stdlib LymStdlib "<version>"` to select the installed version. [LymStdlib setup](https://github.com/Ezrnest/LymStdlib) · [Publishing JVM libraries](../implementation/kotlin-library.md#分别发布接口与实现) · [Project manifests](../implementation/project-cli.md) (Chinese)

The matching LymStdlib 0.1.2 development build provides `lym.collections.arraylist`, `lym.collections.treemap`, and the mathematics modules together. After installation, select it with `dependency stdlib LymStdlib "0.1.2"` in `lym.project`. The list and the tree share one published interface and JVM library. The [standalone customers and container sources](../../examples/verified-collections/README.en.md) in the compiler repository serve as regression cases. The alternative implementation with linked nodes stays in those examples.

The logical interface provides public signatures, contracts, and any published computation equations. A JVM client also needs the matching implementation archive.
