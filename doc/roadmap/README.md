# 路线图

**v0.1.2**　[统一契约系统、依赖状态与高阶程序验证](v0.1.2/README.md)以[可扩容的 ArrayList](v0.1.2/array-list.md) 和[红黑树 TreeMap](v0.1.2/tree-map.md) 为两项核心验收。从早期构建升级时先看[源码与库的变化](v0.1.2/README.md#源码与库的变化)。各阶段的受检范围、运行证据和剩余限制见[验收记录](v0.1.2/acceptance.md)。

**v0.1.1**　[形式化能力](v0.1.1/README.md)已并入 v0.1.2。该阶段的[证明与发布记录](v0.1.1/acceptance.md)保留各自的工具链与库版本。

[已确定的函数、判定与证据设计](functions-and-decisions.md)规定各项规则如何组合及其验收用例。

| 方向 | 待解决的问题 |
| --- | --- |
| [统一契约系统](unified-contract-system.md) | 具名契约、契约与效果多态、抽象模型及行为精化。 |
| [值与引用](value-reference-semantics.md) | 引用协议、可达性、作用域权限、冻结与资源生命周期。 |
| [统一计算与组合式验证](unified-computation-design.md) | 开放高阶调用的前缀安全、非尾递归与两种退出的组合，以及跨堆和跨层级的公开观察。 |
| [局部 Ghost 状态](ghost-state.md) | 证明阶段的迭代、跨调用模型和源级擦除定理。 |
| [模块接口](module-interfaces.md) | 独立审计材料、声明级依赖失效和具有明确依据的重新链接。 |
| [编译器结构与性能](compiler-refactoring.md) | 按需引导、受检产物复用、JVM 布局特化和MIR 转换的人工审查。 |
| [长期方向](long-term.md) | 结构化并发、数学库、证明自动化、宿主互操作和组件自举。 |

设计新功能时，可按主题查阅 [Lean 4 设计参考](../design-references/lean.md)和 [Rattle 与 AnTT 设计参考](../design-references/rattle.md)，对照各语言的实现、Lym 用例和待验证的问题。

现行源码语义见[语言参考](../language-reference/README.md)。工程验证规则见[验证与完成标准](../../AGENTS.md#验证与完成标准)。
