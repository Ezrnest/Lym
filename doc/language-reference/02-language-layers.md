# 2. 语言分层

## 同一程序中的值、状态与证明

| 概念 | 如何读一段 Lym 程序 |
| --- | --- |
| 数据与对象 | `inductive class` 的构造值有固定结构，可以包含普通对象的引用。普通 `class` 每次分配产生新身份，两个别名观察同一对象。数学等式依照实际类型和证据，JVM 包装由执行布局决定。 [类型与命题](06-types-and-propositions.md) · [对象字段与引用](09-state-heap-snapshots.md#对象字段与引用) |
| 状态与快照 | 给局部 `var` 赋值改变此后该名字的值。`val saved = c.value` 保存读取时的值，`val alias = c` 保存引用，以后通过 `alias` 仍能看到对 `c` 的写入。数组快照保存当时的槽位，引用元素仍指向原对象。 [局部状态与快照](09-state-heap-snapshots.md) |
| 函数与效果 | 调用者按公开接口使用纯性、终止和异常保证。`#requires` 约束本次实参，`#ensures` 约束正常返回，异常处理器从失败时的实际状态继续。 [函数保证](08-effects-purity-termination.md) · [调用契约](10-contracts.md) |
| 类型与逻辑上下文 | `Type` 表达数据所在的类型宇宙。类型可依赖稳定值，例如 `Array<A, n>` 的类型记录长度 `n`。命题 `P : Prop` 的证明 `h : P` 可来自参数、分支或先前建立的事实。依赖某次字段读取的证明绑定到那次的值。 [类型与命题](06-types-and-propositions.md) · [程序中的证明](12-flow-proof-primitives.md) |
| 泛型与接口 | 类型参数约束可用的操作。`interface` 字典通过同一个实例提供数据、方法和 law，词法上下文选择实例，父接口通过受检字段投影。普通类支持单继承。父视图保留接收者身份，转发到回调字段的虚方法会调用该实例保存的闭包。 [接口方法与 law](../implementation/checked-interface-laws.md) · [路线图](../roadmap/README.md) |
| 阶段与表示 | 检查时可用类型索引、`ghost` 值和证据。运行时使用实际数据、控制流和对象引用。若运行要用索引的值，必须有可执行的数据来源。保存共享状态的逻辑堆服务于规格和认证，源码可直接读写对象字段。 [擦除与阶段规则](18-erasure-semantics.md) |

在目标设计中，值与引用语义给出对象身份、位置和可达性。UCS 在这些概念上定义调用契约、效果、抽象状态和范围，权限规定实际访问条件，证明将这些判断与程序相联系。运行布局按数据需求实现相同观察。 [值与引用的语义层次](../roadmap/value-reference-semantics.md#值和引用) · [UCS 概念及语义](../roadmap/unified-contract-system.md#可调用值的契约)

## 共同执行规则

一次有状态调用从当前堆和闭包登记表开始。创建闭包时，执行规则核对该站点绑定的代码及当次捕获，追加登记，将新句柄交回等待中的调用者。从字段读出句柄后，调用按该实例的登记行进入实际工作体。实参按其依赖签名代入，返回值属于本次实参决定的原生结果类型。 [程序与完成关系](../../prelude/lym/program/semantics/Program.lymx) · [闭包登记](../../prelude/lym/program/semantics/FactoryMachine.lymx)

`Step` 描述包含续体栈的一步执行，`Prefix` 允许观察尚未结束的计算。`Runs` 把同一程序的入口状态、正常值或异常以及实际后态联系起来。正常返回在该后态恢复续体，抛出时最近的处理器在异常发生后的堆中继续。终止保证另需证据。这些关系是高阶契约、字段及数组范围和终止推理的共同依据。 [单步与前缀](../../prelude/lym/program/semantics/SmallStep.lymx) · [完成对应](../../prelude/lym/program/semantics/PrefixCompletion.lymx)

给定一次已链接入口的完成推导，以及每个原子请求的回复与后态的唯一性，可以证明从实际初态出发，每个可达游标都能继续或已经结束。对持续递归的程序，可在每次进入同一闭包时选取一个检查点。若能从每个检查点走至少一个实际步骤到下一个检查点，就能证明从入口出发的每个有限前缀都有合法后继。[已完成入口的前缀](../../prelude/lym/program/semantics/PrefixEnabled.lymx) · [检查点规则](../../prelude/lym/program/semantics/CheckpointProgress.lymx)

例如，普通生成器把闭包存入对象字段，每次用同一实参重入，并递增计数。检查点保留下一轮实际使用的堆、登记表和调用栈，因此也适用于每轮多出一个等待返回的栈帧。当前自动证明覆盖每轮一次字段投影写入且其余堆保持的用例。若第二轮按计数返回 `2`，则首轮再入不足以推出此后每个前缀都有下一步。发放前的句柄也无法取得调用证据。 ·  · [发放前调用](../../examples/modules/hybrid-computation/rejected/unissuedhandle/WrongEnabled.lymx)

在普通生成器 `generate<A>(seed,n)` 中，`g.action` 保存一个返回 `Vec<A,n>` 的闭包。对每个 `n`，先证明安装后从该字段读出的就是刚刚登记的实例。后继分支增加计数，在更新后的堆中再次读出该实例，以前驱 `k` 调用它，然后把 `seed` 加到返回的向量头部。沿原调用栈读回计数，得到该源码入口的 `EntryReturned` 证明。该证明量化元素类型、种子、长度、初始登记表和堆。若子调用仍传入 `Succ(k)`，依赖类型仍然成立，程序可取得有限前缀，递减证明在该调用处失效。[普通生成器](../../examples/modules/hybrid-computation/surface/DependentGenerator.lym) ·  · [原调用栈的完成规则](../../prelude/lym/program/semantics/EntryContinuation.lymx)

普通倒序生成器 `countdown(initial,n,spare)` 可以声明 `#ensures { result.first == descending(n) }`。检查器根据递归工作体和实际调用栈证明每次正常返回都给出 `n,…,1`。提供方发布的证明量化部署代码表和各工作体在表中的绑定。移除提供方源码后，客户端可以在自己的代码表中核对这些绑定，为直接返回 `countdown(7,n,17)` 的包装函数证明相同的后件。客户端也可以先把返回对绑定为 `r`，再返回 `r.first` 并证明它等于 `descending(n)`。这一步从子调用的实际退出堆继续。换成相同长度的全零序列，或把实际槽位绑定到另一个工作体，相应的证明会失败。[带契约的生成器](../../examples/modules/hybrid-computation/surface/DeclaredCountdown.lym)

调用方使用另一张代码表时，须在该表上核对代码绑定。绑定给出实际槽位和工作体，创建闭包时再确定捕获。已有登记表继续增长时，可以凭登记保持的证明调用先前保存的句柄。这个条件会影响后件是否成立。例如，某个句柄在空代码表中无法完成调用，「正常返回时成立 `False`」因此成立。在能执行该调用的表中，实际返回 `11` 就足以推翻这个后件。[任意部署表上的调用规则](../../prelude/lym/program/semantics/BoundCodeExecution.lymx) · [同一代码的两次捕获与空表反例](../../examples/modules/hybrid-computation/src/deployed/Call.lymx)

对同一个生成器，还能证明最终计数为 `initial+n+1`，并且从对象分配完毕到最后一次观察，调用栈上的每个可达前缀都保持原对象的 `spare`。客户端可以用自己的源码谓词同时表述序列、计数和兄弟字段这三个等式，在内核中核验同一初态下每个正常返回都满足该谓词。[内容与计数的归纳](../../prelude/lym/program/semantics/ProjectedResultLaws.lymx)

发出请求时即须有访问许可。WLP 要求所有可达状态都能推进或合法退出，并约束每次退出的结果与后态。WP 还要求终止。

普通闭包发布时会取得一条由内核检查的证明规则。给定请求权限和退出保证，从实际工作体计算验证条件：请求使用机器给出的回复和后态；顺序绑定接收返回值，异常处理器接收抛出的对象和当时的堆；间接调用使用该句柄在调用入口满足的公开契约。若机器的每个原子请求在给定入口至多有一个回复和后态，证明这些条件就足以得到工作体的 WLP。工作体的原生数据层级与证明所用的状态层级可以独立选择。源码契约的自动验证范围见[工具链能力表](capabilities.md)。[结构化验证条件及可靠性](../../prelude/lym/program/semantics/StructuralConditions.lymx) · [异常后重入实例](../../examples/modules/hybrid-computation/src/logicexample/ReenterOnError.lymx)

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

两种源码后缀共用检查链。`.lym` 允许普通部分程序，`.lymx` 的函数按 `total` 检查。静态检查通过后，JVM 导出还要求运行数据有合法来源。选定项目宿主绑定的目标按其显式等价假设执行。 [源码后缀](04-source-files-packages.md#源码后缀) · [执行与导出](../implementation/project-cli.md) · [原生绑定](../implementation/native-execution.md)

## 信任边界

规格定理由 kernel 检查，适用于其量化的输入、写明的前提及公理依赖。独立转换核验检查候选表示与受检定义之间的关系。实际 JVM 产物的行为用独立运行观测，Kotlin 生成器、宿主编译器及 JVM 的可靠性仍属实现边界。v0.1.0 暂停参考执行及具体输入的单次运行认证。 [可信规则](../kernel-rule-spec.md) · [编译转换核验](../implementation/architecture.md#编译转换核验) · [结果认证](18-erasure-semantics.md#182-结果认证)
