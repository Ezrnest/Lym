# 2. 语言分层

[值、状态与证明](#同一程序中的值状态与证明) · [编译与执行](#从源码到执行) · [执行关系](#共同执行规则) · [信任边界](#信任边界)

## 同一程序中的值、状态与证明

| 概念 | 语义 |
| --- | --- |
| 数据与对象 | `inductive class` 的构造值有固定结构，可以包含普通对象的引用。普通 `class` 每次分配产生新身份，两个别名观察同一对象。数学等式依照实际类型和证据，JVM 包装由执行布局决定。 [类型与命题](06-types-and-propositions.md) · [对象字段与引用](09-state-heap-snapshots.md#对象字段与引用) |
| 状态与快照 | 给局部 `var` 赋值改变此后该名字的值。`val saved = c.value` 保存读取时的值，`val alias = c` 保存引用，以后通过 `alias` 仍能看到对 `c` 的写入。数组快照保存当时的槽位，引用元素仍指向原对象。 [局部状态与快照](09-state-heap-snapshots.md) |
| 函数与效果 | 调用者按公开接口使用纯性、终止和异常保证。`#requires` 约束本次实参，`#ensures` 约束正常返回，异常处理器从失败时的实际状态继续。 [函数保证](08-effects-purity-termination.md) · [调用契约](10-contracts.md) |
| 类型与逻辑上下文 | `Type` 表达数据所在的类型宇宙。类型可依赖稳定值，例如 `Array<A, n>` 的类型记录长度 `n`。命题 `P : Prop` 的证明 `h : P` 可来自参数、分支或先前建立的事实。依赖某次字段读取的证明绑定到那次的值。 [类型与命题](06-types-and-propositions.md) · [程序中的证明](12-flow-proof-primitives.md) |
| 泛型与接口 | 类型参数约束可用的操作。`interface` 字典通过同一个实例提供方法和定理字段，词法上下文可提供实例。普通类支持单继承。父视图保留接收者身份，转发到回调字段的虚方法会调用该实例保存的闭包。 [接口方法与规律](../implementation/checked-interface-laws.md) |
| 阶段与表示 | 检查时可用类型索引、`ghost` 值和证据。运行时使用实际数据、控制流和对象引用。若运行要用索引的值，必须有可执行的数据来源。逻辑堆为源码中的字段访问与状态规格提供语义。 [擦除与阶段规则](18-erasure-semantics.md) |

## 从源码到执行

```text
.lym / .lymx
  → 解析语法、模块与名字
  → 确定类型、效果和证明义务，生成核心声明与证书
  → LymKernel 检查
  → 选择入口，核对可执行依赖、阶段和运行值来源
  → 擦除编译期成分、选择布局并核验 IR → Kotlin
      ├─ --emit-kotlin → Kotlin 源码
      └─ Kotlin 编译器 → JVM 产物 → lym 调用生成的 main
```

`lymc check` 核对源码声明和证明。两种源码后缀共用检查流程，`.lym` 允许编写没有终止保证的程序，`.lymx` 中的函数按 `#total` 检查。静态检查通过后，JVM 导出还要求运行数据有合法来源。选定项目宿主绑定的目标按其显式等价假设执行。 [源码后缀](04-source-files-packages.md#源码后缀) · [执行与导出](../implementation/project-cli.md) · [原生绑定](../implementation/native-execution.md)

## 共同执行规则

一次有状态调用以入口堆和闭包登记表为初态。创建闭包时，执行规则核对该站点绑定的代码及当次捕获，追加登记，将新句柄交回等待中的调用者。从字段读出句柄后，调用按该实例的登记行进入实际工作体。实参按其依赖签名代入，返回值属于本次实参决定的原生结果类型。 [程序与完成关系](../../prelude/lym/program/semantics/Program.lymx) · [闭包登记](../../prelude/lym/program/semantics/FactoryMachine.lymx)

`Step` 描述包含续体栈的一步执行，`Prefix` 允许观察尚未结束的计算。`Runs` 把同一程序的入口状态、正常值或异常以及实际后态联系起来。正常返回在该后态恢复续体，抛出时最近的处理器在异常发生后的堆中继续。终止保证另需证据。这些关系是高阶契约、字段及数组范围和终止推理的共同依据。 [单步与前缀](../../prelude/lym/program/semantics/SmallStep.lymx) · [完成对应](../../prelude/lym/program/semantics/PrefixCompletion.lymx)

给定一次已链接入口的完成推导，以及每个原子请求的回复与后态的唯一性，可以证明从实际初态出发，每个可达游标都能继续或已经结束。对持续递归的程序，可在每次进入同一闭包时选取一个检查点。若能从每个检查点走至少一个实际步骤到下一个检查点，就能证明从入口出发的每个有限前缀都有合法后继。[已完成入口的前缀](../../prelude/lym/program/semantics/PrefixEnabled.lymx) · [检查点规则](../../prelude/lym/program/semantics/CheckpointProgress.lymx)

对可重入闭包，检查点记录下一次调用所需的堆、登记表和续体栈。证明须使用从实际字段读回的句柄及其登记项。首轮能够再入不足以证明此后的各个前缀，也不能以尚未发放的句柄证明可调用性。 [检查点规则](../../prelude/lym/program/semantics/CheckpointProgress.lymx) · [发放前调用反例](../../tests/fixtures/program-contracts/rejected/unissuedhandle/WrongEnabled.lymx)

跨模块调用须在调用方的部署代码表中核对工作体绑定。创建闭包时确定实际捕获，已发放的句柄可凭登记保持的证明在扩张后的登记表中调用。若在空代码表中无法完成调用，「正常返回时成立 `False`」可空泛成立，故后件只可用于满足代码表绑定和调用前提的执行。 [任意部署表上的调用规则](../../prelude/lym/program/semantics/BoundCodeExecution.lymx) · [不同捕获和空表反例](../../tests/fixtures/program-contracts/models/deployed/Call.lymx)

发出请求时就须有相应的访问许可。两类前置条件对终止性的要求不同。

| 判断 | 要求 |
| --- | --- |
| WLP（weakest liberal precondition） | 每个可达状态都能继续执行或合法退出。每次退出的结果与后态都满足条件。 |
| WP（weakest precondition） | 在上述要求之外，还须保证终止。 |

闭包工作体的验证条件使用实际请求的回复与后态。顺序绑定接收返回值，异常处理器接收抛出的对象及当时的堆。间接调用使用实际句柄在调用入口满足的公开契约。当每个原子请求在给定入口至多有一个回复和后态时，这些条件蕴含工作体的 WLP。工作体的原生数据层级与证明所用的状态层级可以独立选择。源码契约的自动验证范围见[工具链能力表](capabilities.md)。[结构化验证条件及可靠性](../../prelude/lym/program/semantics/StructuralConditions.lymx) · [异常后重入实例](../../tests/fixtures/program-contracts/models/logicexample/ReenterOnError.lymx)

### 用库定理组合两次调用

对逻辑中可应用的全函数，[`ValueContract`](../../prelude/lym/program/semantics/ValueContract.lymx) 用一组参数和依赖结果构成的 `Signature` 作索引。`ValueSatisfies` 要求每个满足前提的 `x` 都使实际结果 `f(x)` 满足后件。`bothResults` 合取同一结果上的两个条件。用 `refineValueContract` 证明同一函数符合公开接口时，公开前提须能推出实现前提，并且在这些输入上，实现后件须能推出公开后件。

例如，若 `f` 把正数映为正数，则 `twice(f,n) = f(f(n))` 对正数 `n` 仍返回正数。[独立客户测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/ValueContractTest.kt)用 `composeValueContracts` 从首次调用的后件建立第二次调用的前提。移走提供方源码后，客户仍可用已发布的证明将这个结论应用于后继函数。只承诺结果非负、要求输入大于十或引用另一函数的证明，均无法完成这一步。

[`pureCallSatisfies`](../../prelude/lym/program/semantics/PureCall.lymx) 将全函数的满足证明用于以该函数为工作体的 `pureMachine`，得到对应句柄的 `FnSatisfies`。这台机器的调用必定终止，不发出堆请求，也不抛出异常。其他部署须另证实际工作体满足相应契约。

对带效果的句柄，[`composeCallContracts`](../../prelude/lym/program/semantics/FunctionContract.lymx) 要求两份 `FnSatisfies` 证明和原子请求的回复与后态唯一性。第一次调用正常返回时，第二次调用使用它的实际结果和后堆。第一次抛出时直接交付原异常和后堆。两次调用的请求都须在外层允许的范围内。该定理给出顺序计算的 WLP，终止仍须单独证明。上述组合定理适用于固定结果类型的两次调用，均可在证明中显式使用。

## 信任边界

规格定理由内核检查，适用于其量化的输入、声明的前提和公理依赖。独立转换核验检查候选表示与受检定义之间的关系。Kotlin 生成器、宿主编译器及 JVM 的可靠性属于执行环境的信任边界。 [可信规则](../kernel-rule-spec.md) · [编译转换核验](../implementation/architecture.md#编译转换核验) · [运行结果](18-erasure-semantics.md#182-运行结果)
