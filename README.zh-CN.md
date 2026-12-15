# Lym

[English](README.md)

**统一程序设计、数学与形式化证明的语言。**

Lym 是一门以依赖类型和机器可核验证明为基础的通用编程语言。你可以用函数、对象、可变状态、循环和异常编写软件，再用类型和契约表达代码应有的行为，为调用者关心的性质提供证明。程序、数学定义和证明可以相互引用，也可以跨模块复用。

## 为什么需要 Lym？

一个排序程序、它的数学规格以及正确性论证，常常分散在不同的工具里。实现一变，就要重新核对论证是否仍然适用。调用者如果需要确保排序保留重复元素，也得先找到相应的保证，再确认它是否适用于这次调用。

在 Lym 中，这项保证可以直接描述实际运行的排序程序，并随可调用的接口一起发布。Lym 把通用语言的日常编程机制、证明助手的数学表达能力和数学计算所需的可执行算法带入同一套语言。你可以先写普通程序，再为关键部分逐步建立更精确的保证。

## 初识 Lym

### 列表下标与返回值保证

```lym source=examples/safe-indexing/verified/access/Index.lym
public fun elementAt<A: Type u>(xs: List<A>, index: Nat): A #total
    #requires { valid: listInBounds(xs, index) }
    #ensures { listAtValue(xs, index, result) } by proof {
        @exact(listGetAt(xs, index, valid))
    }
= listGet(xs, index, valid)
```

具名前置条件提供下标合法的证据。后置条件要求返回值是指定位置的元素。证明表明，这个结论对任意元素类型都成立，调用者也可以在自己的证明中使用它。 [含导入和宇宙声明的完整源码](examples/safe-indexing/verified/access/Index.lym) · [调用方](examples/safe-indexing/demo/Main.lym)

### 可变对象也能产生依赖类型的结果

```lym source=examples/program-contracts/dependent-generator/dependentgenerator/DependentGenerator.lym
public fun generate<A: Type>(seed: A, n: Nat): Pair<Vec<A, n>, Nat> #nothrow {
    val g = Generator<A>(seed, 0, { k: Nat -> vecReplicate(k, seed) })
    g.action = following<A>(g)
    val result = g.action(n)
    return (result, g.calls)
}
```

`Generator` 保存着一个可替换的函数，其返回类型取决于实参。无论字段里存入哪个函数，对输入 `k`，结果类型都是 `Vec<A, k>`。因此，即使调用的函数从可变字段读出，`generate` 返回的第一个分量仍具有长度 `n`。 [向量和生成器定义](examples/program-contracts/dependent-generator/dependentgenerator/DependentGenerator.lym)

### 带受检契约的原地快排

```lym source=examples/program-contracts/quicksort/sortengine/Sort.lym
    public fun quicksort(n: Size, a: MutableArray<Nat,n>, lo: Nat, hi: Nat,
        ordered: natLe(lo,hi), bounded: natLe(hi,n.toNat)): Unit #terminating #nothrow
        #reads {a[lo ..< hi]} #modifies {a[lo ..< hi]} #decreases { minus(hi,lo) }
        #ensures { Rearranged(n,old(a.snapshot()),a.snapshot(),lo,hi) }
        #ensures { SortedBetween(n,a.snapshot(),lo,hi) } {
```

调用者提供 `lo ≤ hi ≤ n` 的证据。受检契约把数组访问限制在该区间，并通过比较同一数组在调用前后的快照，保证区间内结果有序且各元素出现的次数保持不变。通过指向这个数组的其他引用也能看到更新。 [实现与证明](examples/program-contracts/quicksort/sortengine/Sort.lym) · [可运行的调用方](examples/program-contracts/quicksort/sortclient/Use.lym)

## 语言特性

- **编写日常程序。** 用泛型和高阶函数复用算法，用类、单继承、数组、循环和异常处理组织可执行代码。
- **在类型里表达事实。** 类型可以记录长度、合法下标，或输入与结果之间的关系。归纳定义、宇宙多态、依赖模式匹配和等式为程序与数学证明提供共同的表达方式。
- **逐步添加验证。** 按调用者的需要，增加前置条件、循环不变量、状态修改范围或完整的正确性证明。普通类型检查始终适用。静态证明义务必须在检查时完成，符合条件的前置条件可以在运行时判定。
- **用 Lym 扩展证明自动化。** 源码级 `@tactic` 可以读取证明目标和局部证据，提出证明步骤。生成的证明由内核核验。 [策略示例](examples/README.md#证明策略与依赖类型)
- **编译并共享受检代码。** 编译时擦除执行不需要的证明和类型信息，将受支持的程序编译为 JVM 代码，并为对象、数组和数值选择相应的运行表示。库可以发布供独立调用者使用的受检签名、契约和定理，并提供配套的 JVM 实现。

## 我们的愿景

我们希望 Lym 成为数学研究、科学计算和可靠软件工程共享的环境。研究者可以把算法和误差界的证明一同发布，工程师可以复用算法，并在满足前提时使用这项误差保证。能提供可核验证据的符号计算与数值计算工具，是这一愿景中的一个方向。

人类和 AI Agent 都可以编写规格、实现程序、证明定理或开发证明策略，供其他参与者接着使用。哪些保证符合实际需求，仍需由人判断。成果能否被采纳，取决于明确的规格及其可核验的证据。

<a name="从源码安装"></a>
<a name="运行第一个程序"></a>

## 快速上手

[从源码构建工具链](doc/getting-started.md#从源码安装)。然后沿用同一个 shell，在仓库根目录执行以下命令。

```sh
out=$(mktemp -d)
"$lymc" second --project examples/safe-indexing --jar "$out/flags.jar"
"$lym" "$out/flags.jar"
```

运行器输出 `result: false`，也就是示例列表的第二个元素。 [快速上手指南](doc/getting-started.md)还会带你检查一个定理并运行自己写的第一个程序。

## 项目现状

本分支构建 Lym **0.1.2** 的 alpha 候选版，支持源码与证明检查，附带 Prelude，并提供 JVM 编译、执行和库发布。语法、诊断和工件格式可能随版本变化。共享编译工件时，请使用相匹配的工具链构建。

[集合示例](examples/verified-collections/README.md)展示客户如何凭公开契约验证可扩容列表和红黑树的更新。从较早的 0.1.2 构建迁移时，请用配套编译器重建 [LymStdlib](doc/stdlib/README.md#扩展库)，并更新客户源码。

- 读取 `xs.size`、`xs.capacity` 和 `tree.size` 时去掉圆括号。列表还支持 `xs.isEmpty` 和 `for (i in xs.indices)`。
- 导入对应的[运算符声明](doc/language-reference/07-expressions-statements.md#运算符优先级与结合性)后，可以写 `4!`、`48 gcd 18` 和 `card s`。普通函数仍用圆括号传入各组实参。

JVM 工具链使用早期访问版 JDK，入口及其执行依赖须具有受支持的运行表示。源码策略使用有预算限制的证明计划接口。受检定理依赖其声明的前提和导入的公理，执行还依赖编译器和宿主环境。 [支持范围与限制](doc/language-reference/capabilities.md) · [执行与信任](doc/introduction.md#执行与信任)

## 文档与示例

- [语言导论](doc/introduction.md)用程序、证明和案例介绍语言设计与能力。
- [语言参考](doc/language-reference/README.md)规定语法、类型、契约和执行语义。
- [示例](examples/README.md)汇总可运行项目和证明示例。
- [标准库指南](doc/stdlib/README.md)介绍随附的 Prelude 和可选的 LymStdlib。
- [文档目录](doc/README.md)收录命令行、库发布和实现文档。
- [贡献与验证](AGENTS.md)说明工程约定，并提供验证工具入口。

## 许可证

Lym 采用 [Apache License 2.0](LICENSE)。第三方组件沿用各自的许可证。
