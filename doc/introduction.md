# Lym 语言导论

[English](introduction.en.md) · [Lym](../README.zh-CN.md) · [快速上手](getting-started.md)

## Lym 为什么存在

一段排序代码可能写在应用里，正确性证明放在证明助手里，背后的数学规律则记录在论文里。实现一变，就得重新核对代码、证明和数学陈述是否仍然一致。AI Agent 提出实现和证明时，同样需要核对证明是否适用于实际运行的代码，以及是否涵盖调用者关心的行为。

通用编程语言便于开发和部署软件，证明助手可以精确陈述并核验数学结论，数学计算系统让人通过运行算法探索问题。Lym 把这些活动放在同一门语言中。数学关系可以成为程序的规格，证明可以确立实现满足规格，调用者也可以把这项保证用于自己的程序和证明。检查器能够核对三者的联系，因此实现改变后，也能重新检查原有保证是否成立。

你可以从普通代码写起。当某个返回值、状态更新或异常退出对调用者很重要时，可以在程序接口声明相应的性质，并在拥有相关实现和证据的地方完成证明。

## 用 Lym 编写程序

Lym 提供日常开发常用的语言机制。函数可以接收或返回函数。类把状态和行为组织在一起，支持单继承和方法覆写。数组与循环可直接处理成组数据，递归可以沿数据结构展开，`try`、`catch` 和 `finally` 可处理异常。两个引用即使具有不同的类视图，只要指向同一可变对象，就能观察到同一份更新。 [绑定方法与别名](../examples/program-contracts/bound-slot/virtualcontainer/BoundSlot.lym)

下面的生成器把普通对象和依赖函数类型用在一起。`action` 字段可以重新赋值，但无论存入哪个函数，只要它在实参为 `n` 时正常返回，向量长度就必须为 `n`。`following` 创建的闭包捕获这个对象，调用时递增计数器，并重新读取当前的 `action` 来生成向量的尾部。

```lym source=../examples/program-contracts/dependent-generator/dependentgenerator/DependentGenerator.lym
class Generator<A: Type>(val seed: A, var calls: Nat, var action: fun(n: Nat): Vec<A, n> #nothrow)

fun <A: Type> following(g: Generator<A>): (fun(n: Nat): Vec<A, n> #nothrow) #nothrow =
    { n: Nat -> {
        g.calls = Succ(g.calls)
        when (n) {
            case Zero => Vec.nil<A>
            case Succ(k) => {
                val selected = g.action
                val tail = selected(k)
                Vec.cons<A, k>(g.seed, tail)
            }
        }
    } }
```

公开函数 `generate` 把这个闭包存入字段，再从字段取出并调用。它的签名给出长度为 `n` 的向量、一个自然数计数值和 `#nothrow` 保证。若调用者需要确立计数器的具体数值或向量元素满足的性质，则需要相应的证据。另一个包中的调用者可以转发调用，并在自己的返回类型里保留长度信息。库也可以发布受检接口供独立调用者使用，在链接执行时提供配套的 JVM 实现。 [完整生成器](../examples/program-contracts/dependent-generator/dependentgenerator/DependentGenerator.lym) · [调用方](../examples/program-contracts/dependent-generator/generatorclient/DependentGeneratorClient.lym) · [库发布](implementation/kotlin-library.md)

## 用类型表达知识

`List<A>` 以元素类型为参数。依赖类型还可以用值作为索引，因此 `Vec<A, n>` 表示某一长度的向量。长度由构造子的类型给出。空向量长度为零，在长度为 `n` 的尾部前添加一个元素，得到长度为 `Succ(n)` 的向量。

```lym source=../examples/program-contracts/dependent-generator/dependentgenerator/DependentGenerator.lym
public inductive class Vec<A: Type u, size: Nat>: Type u {
    case nil: Vec<A, Zero>
    case cons<n: Nat>(head: A, tail: Vec<A, n>): Vec<A, Succ(n)>
}
```

`vecReplicate` 对 `n` 做模式匹配时，各分支的返回类型随之具体化。零分支可以返回 `nil`，后继分支递归生成更短的向量，再在前面添加一个元素。两条路径得到的向量都符合声明的长度。定长数组也运用同一思想。`MutableArray<A, n>` 与 `Index<n>` 共享尺寸索引，因此可以把适用于该尺寸的下标传给后续程序，用于访问数组。 [向量定义与实现](../examples/program-contracts/dependent-generator/dependentgenerator/DependentGenerator.lym) · [安全下标](stdlib/conditionals-and-indexing.md)

`Type u` 中的 `u` 是宇宙参数，同一个定义由此可以在不同的类型层级使用。归纳定义可以描述程序数据和数学对象，依赖模式匹配则允许各分支细化已知的索引。命题属于 `Prop`，命题的证据是具有该命题类型的项。定理可以对值、函数和谓词量化，可以用等式在依赖类型中代换，后续参数也可以依赖前序参数提供的证据。这样，数学事实就进入了程序接口。 [类型与命题](language-reference/06-types-and-propositions.md)

## 从普通程序到经验证的程序

考虑按从零开始的下标读取列表。最简单的接口接受任意下标，返回 `Option<A>`。Prelude 的 `listLookupAt` 在找到元素时返回 `some`，下标越界时返回 `none`，由调用者处理结果。

```lym source=../prelude/lym/collections/ListIndex.lymx
public fun <A: Type u> listLookupAt(xs: List<A>, index: Nat): Option<A> #transparent = lookupAt(xs, index)
```

如果调用者已有合法下标的证据，就可以用更精确的接口。Prelude 的 `listGet` 接受 `listInBounds(xs, index)` 的证据，直接返回 `A`。证据关联的是本次调用的列表和下标。在空表分支，证据的类型是 `False`，因此合法调用不会进入该分支。列表非空时，函数返回表头，或用较小的下标递归读取表尾。 [两个下标接口](../prelude/lym/collections/ListIndex.lymx)

```lym source=../prelude/lym/collections/ListIndex.lymx
public fun <A: Type u> listGet(xs: List<A>, index: Nat, valid: listInBounds(xs, index)): A #transparent = when (xs) {
    case List.nil => falseElim<A>(valid)
    case List.cons(head, tail) => when (index) {
        case Zero => head
        case Succ(previous) => listGet<A>(tail, previous, valid)
    }
}
```

[安全下标示例](../examples/safe-indexing) 将这个操作封装在 `elementAt` 中。前置条件将合法下标的证据命名为 `valid`，供函数体传给 `listGet`。后置条件说明返回值就是指定位置上的元素。这个保证比下标合法且返回某个 `A` 更强。

```lym source=../examples/safe-indexing/verified/access/Index.lym
public fun <A: Type u> elementAt(xs: List<A>, index: Nat): A #total
    #requires (valid) { listInBounds(xs, index) }
    #ensures { listAtValue(xs, index, result) } by proof {
        @exact(listGetAt(xs, index, valid))
    }
= listGet(xs, index, valid)
```

局部的 `by proof` 块把 `listGetAt` 应用于函数体所用的实参和证据。这个 Prelude 定理对列表作归纳，证明读取算法对每个有合法性证据的下标都返回对应位置的元素。封装函数实际调用的正是定理中的 `listGet`，因此可以直接复用这项结论。[完整契约](../examples/safe-indexing/verified/access/Index.lym) · [读取定理](../prelude/lym/collections/ListIndex.lymx)

`readFlag` 跨包调用 `elementAt`。检查器使用调用方的前置条件满足本次调用的要求，再用被调函数的后置条件建立 `readFlag` 自己的返回保证。下一个包把同一保证公开为定理 `flagAt`。 [调用方](../examples/safe-indexing/verified/flags/Flags.lym) · [公开定理](../examples/safe-indexing/verified/api/Proofs.lym)

普通类型检查确定这里的下标是 `Nat`，也确定调用者收到的元素具有正确类型。编译期证明可以进一步确立这些值满足的命题。这里的普通 `#requires` 允许缺少静态证据的程序调用在进入函数体前运行已登记的判定，下标不合法时会抛出异常。函数体的 `#total` 保证在前提成立后生效，涵盖纯性、终止和无异常。若每个调用点都必须在编译期建立前提，可以声明 `#requires static`。证明及 `.lymx` 文件中的调用本来就要求静态证据。 [契约与入口检查](language-reference/10-contracts.md)

## 验证真实程序

### 对可变数组的一段区间原地排序

给数组的一段区间排序，调用者通常需要三项保证。区间内的值要排好序，重复值的出现次数要保持，区间之外的值要原样保留。持有同一个数组的其他引用也应当能读到排好序的结果。

快速排序示例把这些性质写在实际修改数组的函数上。`ordered` 和 `bounded` 提供 `lo ≤ hi ≤ n` 的证据，读写范围都是左闭右开的 `[lo, hi)`。契约比较同一个数组在调用前后的快照。`Rearranged` 保证元素重数和区间外的值保持不变，`SortedBetween` 保证区间内有序。 [快速排序完整实现](../examples/program-contracts/quicksort/sortengine/Sort.lym) · [排序性质的定义](../examples/program-contracts/quicksort/sortorder/PartitionOrder.lymx)

```lym source=../examples/program-contracts/quicksort/sortengine/Sort.lym
    public fun quicksort(n: Size, a: MutableArray<Nat,n>, lo: Nat, hi: Nat,
        ordered: natLe(lo,hi), bounded: natLe(hi,n.toNat)): Unit #terminating #nothrow
        #reads {a[lo ..< hi]} #modifies {a[lo ..< hi]} #decreases { minus(hi,lo) }
        #ensures { Rearranged(n,old(a.snapshot()),a.snapshot(),lo,hi) }
        #ensures { SortedBetween(n,a.snapshot(),lo,hi) } {
```

分区循环交换数组元素，在每一轮保持关于扫描范围、枢轴和元素重数的事实。分区完成后，两次递归调用分别排序更短的区间。每次调用的契约都为合并枢轴两侧的有序区间提供证据。`#decreases` 以区间长度为度量，证明两次递归调用都在向终止推进。可运行的客户程序通过同一个数组的另一个引用读取结果，观察已排序的区间和两端原有的边界值。 [分区循环](../examples/program-contracts/quicksort/partitionloop/Partition.lym) · [可运行的客户程序](../examples/program-contracts/quicksort/sortclient/Use.lym)

### 描述失败后的状态，并显式恢复

程序抛出异常时，部分写入可能已经发生。在账户示例中，`transfer` 先扣减源账户余额。如果此时抛出异常，调用者会收到原来的异常对象，也能观察到已扣减的余额。正常和异常后置条件分别描述两个出口。`old(...)` 引用进入函数时的值，`#requires static` 要求调用者提供两个引用指向不同账户的证据。 [账户示例完整代码](../examples/program-contracts/transactions/transactions/Transactions.lym)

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

`transferOrRollback` 先保存源账户余额，捕获异常后显式恢复余额，并在 `Option` 中返回捕获的对象。它的契约保证失败时两个账户的余额都等于入口值。这个示例用自然数表示余额，用布尔标志模拟失败。同一项目中的 `admit` 展示了如何在检查余额充足时，为本次观察到的余额提供证据。 [账户实现](../examples/program-contracts/transactions/transactions/Transactions.lym) · [可运行的结果示例](../examples/program-contracts/transactions/transactionclient/TransactionClient.lym)

### 为他人编写的程序发布证明

库作者可以为可执行模块发布受检接口。另一位作者可以导入接口，针对已公开的计算发布定理。第三个模块可以同时导入程序接口与证明接口，在自己的证明中使用该定理。

在计量器示例中，`record` 写入实际对象的字段。独立证明包给出了关于它的几项性质，其中一项是 `record` 的一次完成执行会保留调用前已经登记的闭包。调用方把这项结论与另一条定理组合起来。后者证明接收对象和参数相同时，两次调用的准备步骤得到同样的结果。定理明确指出了它描述的公开计算，因此改用其他操作时，需要为新的操作建立相应的结论。 [程序提供方](../examples/program-contracts/user-proofs/provider) · [独立证明包](../examples/program-contracts/user-proofs/proof-author/laws/Updates.lymx) · [客户证明](../examples/program-contracts/user-proofs/client/thirdparty/Use.lymx) · [构建并链接客户程序](../examples/program-contracts/README.md#第三方为已发布的工作体证明定理)

## 数学与计算

欧几里得算法反复把 `(left, right)` 更新为 `(right, left % right)`，以求最大公约数。示例用命题定义整除关系，并用商与余数的规律验证算法。循环不变量说明当前这对数与原输入恰好有相同的公约数。余数小于非零除数，由此可证明循环会终止。当 `right` 为零时，一条引理把不变量转化为后置条件 `IsGcd<result, a, b>`。 [欧几里得算法](../examples/math/loop-gcd/euclidtarget/Euclid.lym) · [整除与最大公约数的规律](../examples/math/loop-gcd/divisibility/CommonDivisors.lymx)

整除引理既是数学知识，也支撑对可执行循环的验证。`gcd` 的调用者可以使用其后置条件，其他算法也可以直接复用整除引理。在 `gcd` 的普通执行中，仅供证明使用的商通过 `ghost` 声明。循环计算余数，再更新两个变量。

长远来看，这种方式可以用于符号代数、数值分析和科学计算。表达式化简工具可以同时给出化简结果与等式证明，数值求解器可以同时给出近似解与指定模型下的误差界。这样的工具可以逐步发展成一套计算机代数环境，让使用者能够检查和复用计算所依据的数学结论。

## 可编程推理

定理记录已证明的结论。策略是寻找或构造证明的程序。用 Lym 编写策略时，库作者可以使用手写证明也能使用的函数、数据类型和引理。

列表下标示例通过归纳证明，两种查找方式在越界时使用同一个默认值，在有效位置也得到相同结果。在后继分支中，下面的策略查看当前目标中的局部绑定，找到归纳假设，再尝试将其应用到 `previous` 和 `fallback`。证明块用 `@finishReadStep(previous, fallback)` 调用它。 [完整策略及其用法](../examples/proof-tactics/listindex/Main.lym)

```lym source=../examples/proof-tactics/listindex/Main.lym
@tactic
private fun finishReadStep(previous: ProofRef, fallback: ProofRef): ProofPlan #total =
    proofStepping(unit, { _: Unit -> { goal: ProofGoal -> when (inductionHypothesis(goal.locals())) {
        case Option.some(ih) => ProofStep.perform<Unit, ProofPlan>(ProofAction.exactWith(ih, [previous, fallback]), unit)
        case Option.none => ProofStep.fail<Unit, ProofPlan>("this branch needs a list induction hypothesis")
    } } })
```

当前的源码策略接口支持查看目标和局部证据、发出受检的证明动作，以及在预算内组合步骤。策略可以失败，此时证明义务仍待完成。策略成功构造的证明由内核核验。库作者可以在这些规则上开发能力更强的搜索过程，外部求解器提出的结论也需要提供内核可核验的证据。 [证明语言与策略接口](language-reference/11-proof-language.md)

## 执行与信任

Lym 完成源码检查后，由内核核验核心定义和证明项。编译器擦除证明值、只供编译期使用的类型信息和 `ghost` 数据。如果运行时确实需要某个值，比如数组长度，就必须能在执行时取得它。擦除保留求值顺序、对象身份、状态修改和异常。对于受支持的入口，后端选择运行时表示并生成 Kotlin，再编译到 JVM。对象采用 JVM 引用，数组采用 JVM 存储，语言同时提供精确整数和固定宽度的数值类型。 [擦除与执行](language-reference/18-erasure-semantics.md) · [数值类型](stdlib/numbers.md)

| 证据 | 能说明什么 |
| --- | --- |
| 内核核验的定理 | 在定理的前提和公理下，所陈述的性质对量化的输入和状态成立。 |
| 单次计算的证书 | 核验器接受证据后，所陈述的结论对给定输入及结果成立。 |
| 独立编译转换核验 | 确认受检程序与导出所用中间表示之间的对应关系。 |
| 测试或 JVM 运行 | 给定可执行程序在本次环境和输入下呈现的行为。 |

公开的 `lym` 运行器报告的是表中最后一行所指的运行结果或异常。定理的适用范围则由命题决定，命题是否准确表达实际需求还需要审查。公理须显式声明和导入，信任摘要会列出模块及其导入依赖中的公理。项目选用宿主原生绑定时，须声明宿主实现与受检源码定义之间的等价假设。内核核验依赖用 Kotlin 实现的内核。执行导出程序还依赖代码生成器、宿主编译器和 JVM。 [语言与信任边界](language-reference/02-language-layers.md#信任边界) · [信任摘要](language-reference/19-diagnostics-trust-build.md#192-trust-summary) · [宿主原生绑定](implementation/native-execution.md)

## 人与 AI 共享的生态

设想一位研究者与一个软件团队共用一段数值计算程序。AI Agent 可以帮助写出误差界的形式化定义、寻找反例，或提出实现和证明。研究者可以审查数值假设，开发者可以评估接口是否适合实际软件。核验通过后，实现、定理和证明用到的策略都可以发布，供后续团队使用。

Lym 的长期目标是让这种协作方式在数学研究、科学计算和软件工程中变得可行。人和 Agent 可以在不同环节贡献成果，从梳理需求、设计组件，到探索猜想、实现算法或开发证明策略。成果带着可供审查的规格和依赖流转。后续贡献者可以直接检查和复用已有结论，也就无需重现最初的讨论或凭作者身份判断结论的可信度。

## 当前状态与发展方向

Lym 0.1.0 处于 alpha 阶段。现在可以检查依赖类型定义、证明定理和受支持的契约、编写源码策略、将项目编译到 JVM，以及发布受检接口和独立编译的实现。随工具链提供的 Prelude 包含核心类型和操作，匹配版本的 LymStdlib 提供更多集合与形式化数学内容。 [快速上手](getting-started.md) · [标准库指南](stdlib/README.md)

Alpha 阶段的语法、诊断和工件格式可能变化。共享编译工件时，请使用相匹配的工具链构建。回调契约与状态效果的更多组合仍在开发中，JVM 导出要求入口及其执行依赖采用受支持的运行时表示。现有组合的具体范围见能力表。 [语言支持范围](language-reference/capabilities.md)

之后的发展包括更丰富的数学库和证明自动化、面向科学计算与软件开发的工具，以及让人与 Agent 分享受检成果的基础设施。工具链的部分组件也可以逐步用 Lym 实现和验证，从能够明确陈述规格和部署边界的组件做起。 [路线图](roadmap/README.md)
