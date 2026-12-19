# Lym 语言参考手册

本手册规定源码的语法、类型、证明义务和可观察的执行行为。

[语法与关键词索引](99-conclusion.md) · [支持范围与限制](capabilities.md) · [章节目录](#章节目录) · [完整实例](20-complete-examples.md)

## 按问题查阅

| 问题 | 相关规则 |
| --- | --- |
| 换成 `.lymx` 会多检查什么？ | [源码后缀](04-source-files-packages.md#源码后缀) · [函数效果](08-effects-purity-termination.md#函数效果速查) |
| 另一个文件能调用函数，为什么证明里不能展开它？ | [可见性与透明性](04-source-files-packages.md#43-可见性) · [定义相等](15-lcc-core-calculus.md#159-definitional-equality) |
| 如何声明 `xs.keep()` 和 `box.content`？ | [泛型与接收者](05-declarations.md#泛型与接收者) · [计算属性](09-state-heap-snapshots.md#只读计算属性) · [扩展属性](05-declarations.md#扩展属性) · [导入扩展](04-source-files-packages.md#导入扩展) |
| 表达式如何分组？`==` 何时表示命题？ | [运算符优先级](07-expressions-statements.md#运算符优先级与结合性) · [比较与布尔值](07-expressions-statements.md#日常比较与布尔值) · [等式类型](06-types-and-propositions.md#66-等式类型) |
| `f(a)(b, c)` 何时执行函数体？ | [参数分组](05-declarations.md#参数分组) · [分组调用](07-expressions-statements.md#分组调用) · [函数类型](06-types-and-propositions.md#64-函数类型) |
| 调用选中了哪个重载？省略的参数从哪里来？ | [调用](07-expressions-statements.md#76-调用) · [上下文参数](13-formal-declarations.md#1381-context-参数) · [隐式参数与受控转换](16-elaboration.md#1621-隐式参数与受控转换) |
| 何时必须证明前提？失败时哪些保证还成立？ | [前提检查](10-contracts.md#前提何时检查) · [异常出口](10-contracts.md#106-异常路径) · [无异常保证](08-effects-purity-termination.md#84-无异常保证) |
| 如何给证明命名并传给下一次调用？ | [`check` 表达式](12-flow-proof-primitives.md#121-局部-check) · [`using` 与 `gives`](10-contracts.md#传入和取得证据) |
| 循环必须写哪些规格？提前退出时要证明什么？ | [循环语法](14-ebnf.md#语句与循环) · [循环义务](10-contracts.md#105-循环) · [跳转](07-expressions-statements.md#710-循环局部跳转) |
| 证明卡在哪一步？当前有哪些可用的事实？ | [查询证明目标](19-diagnostics-trust-build.md#查询声明与证明目标) · [证明动作](11-proof-language.md) · [证明义务](17-proof-obligations.md) |
| 为什么检查通过的定义无法导出到 JVM？ | [擦除与运行值来源](18-erasure-semantics.md#181-ghost-边界) · [执行与库](capabilities.md#执行与库) |

## 章节目录

| 主题 | 章节 |
| --- | --- |
| <a name="总览"></a>总览 | [1. 总览与保证边界](01-overview-and-goals.md) · [2. 语言分层](02-language-layers.md) |
| <a name="表层语言"></a>源文件与声明 | [3. 词法约定](03-lexical-conventions.md) · [4. 源文件、包与名字](04-source-files-packages.md) · [5. 声明](05-declarations.md) |
| 类型与程序 | [6. 类型与命题](06-types-and-propositions.md) · [7. 表达式与语句](07-expressions-statements.md) · [8. 函数效果、纯性与终止性](08-effects-purity-termination.md) · [9. 局部状态与快照](09-state-heap-snapshots.md) |
| <a name="规格与证明"></a>规格与证明 | [10. 函数契约与循环义务](10-contracts.md) · [11. 证明语言](11-proof-language.md) · [12. 程序中的证明](12-flow-proof-primitives.md) · [13. 形式化声明与证明](13-formal-declarations.md) |
| <a name="形式语法与核心语义"></a>形式语法与核心语义 | [14. 表层语法骨架](14-ebnf.md) · [15. 核心演算 LCC](15-lcc-core-calculus.md) · [16. 定型与核心检查](16-elaboration.md) · [17. 证明义务](17-proof-obligations.md) · [18. Ghost 与执行转换](18-erasure-semantics.md) |
| <a name="示例"></a>工具与实例 | [19. 诊断、信任与命令](19-diagnostics-trust-build.md) · [20. 程序与证明实例](20-complete-examples.md) |

## 相关文档

章内片段可能依赖上文的导入、声明或局部变量。第 20 章给出可独立检查的项目、入口及预期结果。工具链随附 Prelude，扩展库的安装和版本选择见[标准库指南](../stdlib/README.md)。

[语言导论](../introduction.md) · [快速上手](../getting-started.md) · [内核规则](../kernel-rule-spec.md) · [实现架构](../implementation/README.md) · [路线图](../roadmap/README.md)

其他语言的设计参考包括 [Lean 4](../design-references/lean.md) 和 [Rattle 与 AnTT](../design-references/rattle.md)。
