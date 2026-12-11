# Lym 语言参考手册

本手册规定 Lym 现行的源码语法、类型、证明义务和可观察的执行语义。设计目标与基本概念分别见[第 1 章](01-overview-and-goals.md)和[第 2 章](02-language-layers.md)。核心项的可信判断见 [kernel 规则](../kernel-rule-spec.md)。

`.lym` 可承载程序、规格和证明，可选的 `.lymx` 要求函数为 `total`。工具链的现行覆盖见 [能力与限制](capabilities.md)。后续契约、对象语义和版本安排分别见 [统一契约系统](../roadmap/unified-contract-system.md) · [值与引用语义](../roadmap/value-reference-semantics.md) · [路线图](../roadmap/README.md)。

源码示例可用 `check` 核对，标注为片段的代码需要相应的作用域。可复现入口与运行条件见[程序与证明实例](20-complete-examples.md)。

迁移 Lean mathlib 所需的语言机制见[通用商类型](06-types-and-propositions.md#610-通用商类型) · [共享父接口与实例推断](13-formal-declarations.md#1385-共享父接口与实例推断) · [隐式参数与受控转换](16-elaboration.md#1621-隐式参数与受控转换)。跨模块的多重集基数证明见[示例源码](../../examples/fixtures/src/fixture/quotient/client/Card.lymx)。

## 总览

1. [总览与设计目标](01-overview-and-goals.md)
2. [语言分层](02-language-layers.md)

## 表层语言

3. [词法约定](03-lexical-conventions.md)
4. [源文件、包与名字](04-source-files-packages.md)
5. [声明](05-declarations.md)
6. [类型与命题](06-types-and-propositions.md)
7. [表达式与语句](07-expressions-statements.md)
8. [函数效果、纯性与终止性](08-effects-purity-termination.md)
9. [局部状态与快照](09-state-heap-snapshots.md)

## 规格与证明

10. [函数契约与循环义务](10-contracts.md)
11. [证明语言](11-proof-language.md)
12. [程序中的证明](12-flow-proof-primitives.md)
13. [形式化声明与证明](13-formal-declarations.md)

## 形式语法与核心语义

14. [表层语法骨架](14-ebnf.md)
15. [核心演算 LCC](15-lcc-core-calculus.md)
16. [Elaboration 与核心检查](16-elaboration.md)
17. [证明义务](17-proof-obligations.md)
18. [Ghost 与执行转换](18-erasure-semantics.md)
19. [诊断、信任与命令](19-diagnostics-trust-build.md)

## 示例

20. [程序与证明实例](20-complete-examples.md)

## 相关文档

- [标准库](../stdlib/README.md)
- [实现架构](../implementation/README.md)
- [路线图](../roadmap/README.md)
- [语言参考的使用](99-conclusion.md)
