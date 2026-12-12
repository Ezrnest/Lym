# 实现结构

本目录描述当前实现和改动时须保持的架构约束。源码行为由[语言参考](../language-reference/README.md)规定，可信判断由 [kernel 规范](../kernel-rule-spec.md)规定。

- [逻辑检查器与模块安装](logical-bootstrap.md)说明独立安装、声明检查与证明重放。

- [前端上下文与快照](source-elaboration.md)：声明顺序、词法/SSA上下文、共享lowering与受检查前缀复用。
- [编译与执行架构](architecture.md)说明模块职责、[编译转换核验](architecture.md#编译转换核验)以及[共享堆与程序控制流](architecture.md#共享堆与程序控制流)。
- [Kotlin 库编译](kotlin-library.md)说明运行布局、独立导出及跨库调用约定。
- [表达式 elaboration](daily-elaboration.md)：预期类型、调用、Bool/Prop、接收者和字面量。
- [契约](function-contracts.md)、[局部状态](checked-local-state.md)、[循环](checked-while.md)、[异常](checked-exceptions.md)：程序与证明义务。
- [源码模块](source-modules.md)：名字、导入、别名和可见性。
- [项目与命令行](project-cli.md)说明清单、运行入口、测试和检查报告。
- [项目目标的原生绑定](native-execution.md)说明宿主选择、参数与结果转换以及目标公理集。
- [按名称查询已检查声明](declaration-lookup.md)说明查询范围、可见性和核心签名。
- [编译会话与模块复用](compiler-sessions.md)、[性能和资源验收](performance-validation.md)。
- [本机已检查模块工件](module-artifacts.md)。
- [参考执行设计](checked-core-execution.md)、[严格数据执行](checked-data-runtime.md)、[绑定共享](checked-source-sharing.md)。
- [深数据](core-deep-terms.md)、[依赖构造器](dependent-constructor-indices.md)、[局部上下文](recursor-local-context.md)。
- [接口](interface-accessors.md)、[law 证明](checked-interface-laws.md)、[rewrite/simp](checked-rewrite-simp.md)。
- [声明证据](declaration-evidence.md)、[标准库检查](stdlib-check.md)、[导入诊断](stdlib-import-diagnostics.md)。
- [已证明程序](proved-programs.md)。

## 组件边界与不变量

划分模块或拆分函数时，以概念、依赖的方向和需要维护的不变量为据。行数、分支数或类的数量不能单独决定拆分。 [各生产包的职责](architecture.md#前端职责)

- 核心概念由负责组件维护其权威定义与表示。下游从接口取得所需事实，避免从名字、语法或物理布局反推上游决定。值匹配与证明匹配在 `LogicElimination` 中共享构造器和字段的解析，按各自的消去目标构造分支。共享表示仍保留独立核验。elaboration 构造证明项，kernel 检查证明项。后端依据受检核心选择运行布局并核验转换。 [模式规划](source-elaboration.md) · [编译转换核验](architecture.md#编译转换核验)
- 若调用方须配合使用多个开关、可空字段或上下文参数，先列出合法组合。优先用各自带有必需数据的类型表达互斥状态，在构造或阶段交接时保证不变量。例如 `CheckedExecutable.Pure` 持有受检纯程序，`CheckedExecutable.Effect` 通过受检入口取得效果工作体。调用方按入口类型取得对应数据。
- 语言规则允许的失败按约定返回结果或诊断。外部输入由接收它的边界校验。恢复路径须指明何时可重试、凭什么重建有效状态。例如本机缓存被拒时，记录原因并用当前源码重新检查。内部不变量一旦被破坏，在发现处报告实现错误，禁止用默认值、静默回退或宽泛捕获掩盖它。 [工件恢复边界](module-artifacts.md#恢复边界)
