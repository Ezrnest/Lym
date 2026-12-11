# 依赖构造器字段的索引细化

固定索引匹配现在可以处理构造器内部相互依赖的字段。例如，`Meaning.value<A: Sort u>(value: A)` 把类型和值装在同一个索引中；匹配 `Expression<Meaning.value<A>(value)>` 的字面量分支时，先证明并细化载体类型，再证明并细化对应值。这条路径同时用于值 `when`、证明 `when` 和 `@induct`。

这里的 injectivity（单射性）是从同一构造器的两个构造值相等，推出对应字段相等。后一个字段的类型可以依赖前面的字段，因此不能直接套用普通的非依赖投影。

## 证书构造

实现位于 `EIndexEqualityCertificates` 和 `EIndexedElimination`，使用已有归纳消去器与 `eqElim`：

1. 从实际 constructor telescope 实例化左、右字段的类型。先前字段每完成一次细化，就重建剩余依赖上下文，再处理下一个字段。
2. 独立字段继续使用普通投影。依赖字段使用该数据类型的已检查 recursor 构造命题 `P`：对于选定构造器，要求任意 `p: leftType == fieldType` 都满足 `cast(p, leftField) == field`；其它构造器返回 `False`。这个 motive 的结果始终是 `Prop`，递归字段的 IH 也保持命题类型。
3. 在左端构造值上，`fieldType` 就是 `leftType`。利用已有 proof irrelevance 证明任意这样的类型等式证据等于自反证据，再用 `eqElim` 从字段自反等式构造 `P(left)`。
4. 沿整个构造值的等式，用 `eqElim` 得到 `P(right)`。前面的细化已使字段端点类型可转换相等，故可向它传入自反类型等式；转换随之归约，得到普通字段等式。
5. 所有生成项随完整函数或定理交由 kernel 复核。不是先相信字段相等再修改其类型，也不新增 HEq 公理或 kernel 转换规则。

可转换相等的判断复用 kernel 的 typed conversion，包括证明无关性。若前面两个字段都是同一命题的证明，后面的数据字段仍可继续细化；这不允许区分两个证明来排除本来可达的数据分支。

## 程序验收

[verified-expression-wrappers.lym](../../tests/fixtures/language/verified-expression-wrappers.lym) 定义一个小型表达式语言：任意 `Sort u` 上的字面量，以及带源码行号的透明注释节点。索引记录字面量的类型和值。

- `evaluate` 对表达式结构递归求值；`evaluateSpec` 对任意表达式证明结果等于索引中的值。
- `stripAnnotations` 递归删除注释；`stripAnnotationsSpec` 证明求值结果不变。
- `annotationCount` 计数；`strippedCount` 证明删除后注释数为零。
- `mainSpec` 检查具体入口，`main` 在同一 checked core 定义上计算得到 `true`。

这是语法树简化的起步示例，语法只有字面量与透明注释；它尚未接入 Lym 编译器，也不代表已验证解析器、完整优化器或 Kotlin 内核。把删除函数改成保留原注释时，语义保持定理仍通过，但注释数为零的通用定理失败，阻止执行。这区分了两项独立规格。

固定索引归纳的 IH 可能保留索引等式前提。示例显式调用 `ih(eqRefl(Meaning.value<A>(value)))`；当前 `@apply` 的匹配器未必能自动处理这类含转换的复杂目标，可用带实参的 `@exact` 让 kernel 检查。

## 范围与限制

- 索引载体须是非 indexed、非 mutual 且允许 large elimination 的归纳类型；可以有多个构造器、递归字段、universe 多态字段和依赖字段。字段本身可以是 `Vec<A, n>` 等 indexed 类型。
- 这里只解构造器等式和分支变量约束。先前字段尚不能细化、端点类型尚不相等或遇到一般函数等式时，保留约束；没有矛盾证书不能省略分支。
- indexed / mutual 的索引载体、任意定理驱动的索引求解和嵌套 value pattern 仍待扩展。普通源码 `HEq` 及其 8 个基础定理已经可用，见 [等式与依赖值转换](../stdlib/equality-and-transport.md)；这不等于已完成 HEq 驱动的一般索引求解。
- 仍使用 checked core 求值；尚未完成类型、索引和证明的 erasure 或优化后端。

定向回归入口为 `DependentConstructorIndexTest` 和 `CheckedCoreExecutionTest`，覆盖一般 Sort、连续依赖字段、依赖外层假设、不同构造器的矛盾、证明字段转换及错误分支省略。
