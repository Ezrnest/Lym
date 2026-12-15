# 11. 证明语言

`by proof { … }` 为给定目标构造一个具有该类型的项。目标可以来自定理的结论、函数的结果类型、[契约](10-contracts.md)或[程序中的 `check`](12-flow-proof-primitives.md#121-局部-check)。每个目标带有自己的局部变量和已知事实。证明块结束时须完成全部子目标，由内核核验原目标的完整证明。

[应用规则与搜索](#应用规则与搜索) · [等式与计算](#112-等式与计算) · [归纳与分情况](#113-归纳与分情况) · [自定义策略](#115-自定义-tactic) · [查询证明目标](19-diagnostics-trust-build.md#查询声明与证明目标)

## 11.1 目标与局部事实

```lym
theorem keep<A: Type>(x: A): x == x by proof {
    @exact(refl)
}
```

`theorem` 的最终结论必须属于 `Prop`。上例的目标是 `x == x`，两端定义相等，`@exact(refl)` 直接完成证明。内核核验后将定理登记为不透明声明。若后续计算需要把见证归约到构造器，可用透明函数定义见证，例如 [Prelude 的 `eqRefl`](../../prelude/lym/core/EqTools.lymx)。

| 动作 | 适用条件与目标变化 |
| --- | --- |
| `@exact(term)` | 提交类型与目标匹配的项，关闭当前目标。等式两端定义相等时可用 `@exact(refl)`。 |
| `@assumption()`、`@assumption(h)` | 查找类型匹配的局部证据，或直接选用局部的 `h`，关闭当前目标。 |
| `@intro(x)` | 若目标是 `(x: A) -> B(x)`，引入 `x: A`，新目标为 `B(x)`。对 `P -> Q`，引入的是 `P` 的证据。 |
| `@have(h, P) { … }` | 在内层证明块中证明 `P`，再带着 `h: P` 继续证明原目标。内层的其他名字只在块内有效。 |
| `@apply(rule)` | 用规则的结论匹配目标。尚待提供的实参和前提成为子目标。 |
| `@solve(rule1, group, rule2)` | 在局部证据、所列规则和[规则组](13-formal-declarations.md#规则组)中递归搜索，成功时关闭当前目标。 |

内置动作使用未限定的名字，实参可以引用限定名，例如 `@apply(lib.rule)`。自定义策略按普通导入和可见性规则解析。

在程序的 `when` 分支中，若已记录匹配值与构造器的等式，`@assumption()` 会先直接匹配局部证据。直接匹配失败时，可以用一条分支等式代入已有事实。例如，已知 `n == target`，当 `current` 保存 `n` 并匹配到 `Zero` 时，就可以得到 `Nat.Zero == target`。给 `current` 重新赋值后，分支等式仍只描述匹配时的值。推导出的证明须通过内核检查。

### 应用规则与搜索

若已有 `r: P -> Q -> R`，目标为 `R`，则 `@apply(r)` 依次留下 `P` 和 `Q`。若还持有 `hp: P` 和 `hq: Q`，可用 `@exact(r(hp)(hq))` 完成证明。第一次应用得到 `Q -> R`，第二次应用得到 `R` 的证明。

`@apply` 从规则结论和目标推断实参。必要时在预算内展开透明定义，包括规则类型中隐藏的函数参数。其余实参和前提按声明顺序排列。前一个实参通过检查后，依赖它的目标使用填入的实际值。动作、组合块及分步计划看到的都是更新后的目标。

规则匹配把同一声明的实际层级和已知实参的类型一起用于[层级推断](16-elaboration.md)。例如形参的类型为 `Category.{max(u, v), u}`，目标中出现 `C: Category.{2, 1}`，则可确定 `u = 1`、`v = 2`。若 `C: Category.{2, 2}`，第二个层级没有唯一解，须给出具体实例。手写应用、规则组预览、搜索和按规则重写遵循同一要求。重写允许等价的层级表达式，仍须核对实际端点及整个替换证明。

如果待推断的函数 `P` 在绑定器下写成 `P(i, x)`，其中 `i` 和 `x` 是该处引入的不同变量，匹配器可以从目标中的对应表达式抽象出 `P`。例如目标写作 `lookup(i, x) == value`，推断出的条件可以引用客户已有的 `lookup` 和 `value`。若规则只写 `P(i)`，就不能把新引入的 `x` 带到外层。独立变量可以调换次序，依赖类型所需的变量须在前。此推断不处理对任意表达式求逆。[两层存在量词的规则](../../tests/installed-toolchain/heuristic/dependent/Select.lymx) · [客户](../../tests/installed-toolchain/heuristic/client/Dependent.lymx)

同一个函数还可以作用于待定实参。以 `And<P(a, b), Exists<A, { i: A -> Exists<B(i), { j: B(i) -> P(i, j) }> }>>` 为例，目标在存在量词内写 `lookup(i, j) == value`，第一项写 `lookup(k, item) == value`。匹配器先由绑定变量抽象出 `P`，再由第一项确定 `a = k` 和 `b = item`。两个位置必须使用同一条件，`item` 的类型须与 `B(k)` 相符。若目标另有一个位置直接给出完整的匿名函数，优先使用这个函数。函数体未用到的参数不能由该处确定，仍须从其他位置推断或作为子目标补齐。[重复条件的规则](../../tests/installed-toolchain/heuristic/verified/Certify.lymx) · [按预览选择规则](../../tests/installed-toolchain/heuristic/decide/Single.lymx)

多个函数可以相互约束。例如[复合规则](../../tests/installed-toolchain/heuristic/stages/Image.lymx)的结论含 `P(f(g(a)))`，还分别给出对 `P(k)`、`P(f(j))`、`P(f(g(i)))` 的存在量词。若目标先确定 `P`，匹配器可以据此取回 `f(j)` 对应的表达式，再依次确定 `f`、`g` 和 `a`。它优先使用不依赖其他未定函数的对应关系。每轮重试至少要新确定一个函数。没有新约束时停止，不能凭空选取参数。手写应用、规则预览、搜索和按规则重写遵循同一原则。[独立客户](../../tests/installed-toolchain/heuristic/client/Image.lymx)

`@solve()` 只查找当前局部证据。列出规则时，搜索仍优先匹配局部证据。规则组在参数所在位置按声明顺序展开。单独指定、通过别名或通过多个组引入同一定理时，保留首次出现的位置。只导入规则组不会自动启用它。局部同名绑定遮蔽导入的组名。

搜索按目标的头部和形状筛选候选，先尝试原目标，必要时展开目标头部或不匹配的透明子项。每次匹配都按 `@apply` 的规则推断实参，再用同一组规则递归处理前提。失败时恢复目标和候选实参，报告未解决的前提或搜索界限。

### 组合动作与选择目标

- `@sequence() { … }` 依次执行块内动作。
- `@first() { @try() { … } @try() { … } }` 按顺序选择第一个取得进展的备选。失败的尝试恢复原目标、局部事实和证书，已消耗的预算仍计入本次证明。
- `@onGoal(2) { … }` 单独处理当前第二个目标和由它产生的子目标。位置从 1 开始，其他目标保持原顺序。尚缺所依赖实参的目标保留编号，但须等实参确定后才能选中。独立目标可提前处理。

## 11.2 等式与计算

| 动作 | 对目标的作用 |
| --- | --- |
| `@rewrite(h)` | 若 `h: x == y`，将目标中匹配的 `x` 改写为 `y`。 |
| `@rewriteBack(h)` | 沿同一证据反向改写，将 `y` 换为 `x`。 |
| `@calc(A, x, y, z)` | 将 `x == z` 拆成 `x == y` 和 `y == z`，两项都完成后组合证书。 |
| `@simpOnly(r1, group, r2)` | 只按所列的具名定理、[规则组](13-formal-declarations.md#规则组)或局部证据化简，保留化简后的目标。没有匹配时保留原目标。 |
| `@simp()`、`@simpOnly()` | 当 `Eq` 或 `Iff` 的两端定义相等时关闭目标。`Iff` 还需要可见的 [`lym.logic.iffRefl`](../../prelude/lym/logic/Basic.lymx) 定理。 |

`@calc` 至少需要两个端点。所有端点按载体类型 `A` 定型，首尾构成的等式必须与当前目标定义相等。

重写须满足方向、载体层级和依赖类型的约束。若有 `e: x == y`、`hx: P(x)`，要证明 `P(y)`，可用 `@rewriteBack(e)` 将目标改为 `P(x)`，再用 `@exact(hx)`。也可直接写 `@exact(subst(P, x, y, e, hx))`。[`subst` 的定义](../../prelude/lym/core/EqTools.lymx) · [等式类型](06-types-and-propositions.md#66-等式类型)

重写公开函数的实参时，客户无须导入函数体内的私有证明。例如 `h: read(x) == y` 可将 `observed(read(x))` 改为 `observed(y)`。若展开 `observed` 会带入不可见的引理，定型器保留这层调用，在原实参中匹配。客户直接引用该引理仍会被拒绝。[源码与发布接口回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/ThinLibraryInterfaceTest.kt)

`@rewrite`、`@rewriteBack` 和 `@simpOnly` 也接受逻辑等价 `Iff<P, Q>`。在支持的逻辑位置，重写通过两个方向的蕴含构造证据。仅有逻辑等价无法推出命题等式 `P == Q`。 [重写与化简规则](../implementation/checked-rewrite-simp.md)

`@simpOnly` 在参数所在位置展开组，按首次出现的位置去重。改写规则中尚未确定的命题前提可以用当前局部证据和本次列出的规则证明。普通值、类型和层级仍要从匹配中确定。若前提没有证据，先尝试其他规则，整轮无进展且仍缺证据时报告失败。单步 `@rewrite` 和 `@rewriteBack` 仍要求显式补足这类前提。[条件化简用例](../../tests/installed-toolchain/simplification/client/Simplify.lymx)

## 11.3 归纳与分情况

证明中的 `when` 对每个构造器分别证明细化后的目标。`@destruct(h, Pattern)` 用单个模式拆开 `h`，后续动作直接使用拆出的字段。`@induct(x)` 还可在递归分支中用 `with` 命名归纳假设。

[Prelude 的自然数加法定理 `plusZeroRight`](../../prelude/lym/math/nat/Arithmetic.lymx)片段展示了归纳假设如何改变目标。

```lym source=../../prelude/lym/math/nat/Arithmetic.lymx
public theorem plusZeroRight(value: Nat): plus(value, Zero) == value by proof {
    @induct(value) {
        case Zero => @exact(refl)
        case Succ(pred) with ih => {
            @rewrite(ih)
            @exact(refl)
        }
    }
}
```

`plus` 对第一个参数递归。`Zero` 分支的等式直接归约为 `Zero == Zero`。`Succ(pred)` 分支展开后要证明 `Succ(plus(pred, Zero)) == Succ(pred)`。归纳假设 `ih` 的类型是 `plus(pred, Zero) == pred`，所以重写后两端都是 `Succ(pred)`。

归纳中需要随递归调用变化的参数应在目标中显式量化。固定索引或依赖计算的证明项可能需要显式等式、投影和上下文转换。分支字段保留原依赖类型，索引等式、沿等式的转换和归纳假设都须形成合法核心项。

当 `@induct` 省略与固定索引冲突的分支时，返回族可以带有索引等式前提。此时子对象的归纳假设也带有这些前提。只知道整棵树的高度是 `Succ(Succ(n))`，无法断言其子树也具有相同高度。[示例中的 `atFork`](../../tests/installed-toolchain/indexed/client/Mirror.lymx)直接使用任意高度的分叉步骤。若要对子树递归使用命题，通常应对所有高度先证明它，再取特例。

若后续局部参数依赖被匹配的对象或可单独泛化的索引，分支目标会重新量化它们，包括间接依赖的参数。手写 `when` 证明和 `@induct` 按原次序用 `@intro` 引入，索引等式由分支检查自动处理。生成策略的 `cases` 和 `induction` 直接得到分支参数。[格点例子](../../tests/installed-toolchain/indexed/client/Grid.lymx)中，`specialize` 和 `specializeByPlan` 对照了两种写法。即使第二个值和第一个值同型，也不能直接把关于第一个值的证据用于第二个值。

### 分支与不可达性

证明分支的模式须互斥。最后可用一个 `_` 覆盖剩余输入，该分支不能绑定字段或 `with` 假设。模式守卫和 `|` 备选只用于值 `when`。证明模式和 `@intro(Pattern)` 都支持嵌套构造器和整体别名 `name : Pattern`。

依赖消去有时会把后续局部证据暂时泛化为新目标的参数。连续或嵌套的 `@destruct` 会恢复同一模式作用域中已有的这些证据。显式证明 `when` 中被泛化的用户参数由 `@intro` 重新引入。

每个可达分支都要完成细化后的目标。排除分支需要矛盾证据，仅凭匹配器未能解出约束不能判定分支不可达。若能排除全部分支，可写空的 `when`。

```lym
theorem viaWhen(flag: Bool): flag == flag by proof {
    when (flag) {
        case true => @exact(refl)
        case false => @exact(refl)
    }
}

theorem impossibleFlag(impossible: False): true == false by proof {
    when (impossible) {}
}
```

以下动作都通过消去 `False` 完成当前目标。

- `@exfalso(evidence)` 直接使用给出的 `False` 证据。
- `@contradiction()` 查找局部的 `False`，或把局部证据传给可由它推出 `False` 的反证。
- `@unreachable() { … }` 在当前作用域打开一个 `False` 目标，由块内动作证明。

### 列表形嵌套归纳

`@induct(subject)` 从当前目标构造主归纳动机。互归纳和嵌套归纳的分支覆盖受检消去器中的各族及容器。目标独立于主归纳对象及其索引时，可以作为其他族的常值动机。要推导依赖型的伴随动机，在对应分支用 `with hypothesis: proposition` 标出递归字段的归纳结论。定型器从该命题抽象出实际递归字段和可泛化的索引。多个标注指定同一个动机时，它们须定义相等。

[对话与消息](../../tests/installed-toolchain/indexed/client/Conversation.lymx)相互引用。对话中的 `entry` 只可能是接收方向的消息。标注 `with earlier, incoming: mapMessage(keep<A>, entry) == entry` 时，`entry` 的类型含 `Header.pair(i, j)` 和 `Direction.receive(i, j)`。两项可作为完整索引抽象，得到对任意阶段、帧头、方向和消息的命题。单独写 `j == j` 仍依赖当前构造器的字段，不能当作伴随动机。[分支中的索引](../implementation/dependent-constructor-indices.md#互归纳中的伴随动机)

在[固定索引的互归纳](../../tests/installed-toolchain/formalization/client/client/Paths.lymx)中，`Left<1>` 可省略只给出 `Left<0>` 的分支。伴随族 `Right` 的分支仍须覆盖。若其中有一个递归字段 `tail : Left<k>`，相应假设的类型为 `Eq<Nat, k, 1> -> L(k, tail)`。从伴随族回到左族不能省掉这个前提。若手写归纳给出主族的全部分支，则仍可对所有索引证明一个更强的结论。

[树的 `mapSize` 证明](../../tests/installed-toolchain/formalization/provider/trees/Tree.lymx)要同时说明两件事。映射保持树的大小，也保持孩子列表中各棵树的大小之和。

```lym source=../../tests/installed-toolchain/formalization/provider/trees/Tree.lymx
public theorem mapSize<A: Type u, B: Type v>(transform: A -> B, tree: Tree<A>):
    treeSize(treeMap(transform, tree)) == treeSize(tree) by proof {
    @induct(tree) {
        case Tree.node(label, children) with childrenIH: sumSizes(mapChildren(transform, children)) == sumSizes(children) =>
            @exact(mapSizeNodeStep(transform, label, children, childrenIH))
        case List.nil => @exact(refl)
        case List.cons(child, tail) with childIH, tailIH =>
            @exact(mapSizeConsStep(transform, child, childIH, tail, tailIH))
    }
}
```

节点分支用 `childrenIH` 的类型指定孩子列表的动机。空列表分支直接证明该命题。非空列表分支中的 `childIH` 针对当前孩子，`tailIH` 针对剩余列表。

[混合容器的树](../../tests/installed-toolchain/formalization/client/branching/Shapes.lymx)在同一节点上取得两个独立的伴随假设，分别关于 `List` 和另一种列表形容器 `Chain`。提供 `ProofAction.inductionWith` 的伴随动机时，按容器在受检字段中首次出现的次序排列。`Option`、一对孩子、两层列表和带长度索引的行仍可用普通 `when` 检查，但没有针对内部孩子的归纳假设。

## 11.4 实现边界

通过 `@apply`、`@rewrite`、`@rewriteBack` 或 `@simpOnly` 点名源码函数时，按其 `total` 接口检查。已检查的定理和当前作用域内的证据按各自的类型使用。 [类型与证明中的调用](08-effects-purity-termination.md#83-错误类型与调用)

有些写法可以解析，但当前检查器还不能用它们构造证明。

| 尚未支持的写法 | 当前可用的写法 |
| --- | --- |
| `@show(P) { … }` | 若 `P` 与目标定义相等，用 `@have(h, P) { … }` 后接 `@exact(h)`。 |
| `@subst(e)` | 用 [`subst` 定理或沿等式重写](#112-等式与计算)完成依赖替换。 |

无论手写动作还是策略生成的动作，完成的证据都须在原目标的作用域中具有所要求的类型。搜索不能临时引入受信定理或算术公理，最终证书中也不能留下未解占位。显式使用的公理计入[信任摘要](19-diagnostics-trust-build.md#192-trust-summary)。

## 11.5 自定义 tactic

策略是返回 [`ProofPlan`](../../prelude/lym/proof/plan/Basic.lymx) 的函数。计划可以是固定的动作序列，也可以根据当前目标[分步决策](#分步计划)。生成器在可见计算规则和调用预算内求值，生成的动作与手写动作使用相同的匹配和证据检查规则。

无参数的 `@tactic` 注解把顶层、无接收者的全函数登记为策略入口。函数须显式声明 `ProofPlan` 或与之定义相等的返回类型。`.lym` 中用 `#total` 承诺纯性、终止和无语言级异常逸出，`.lymx` 的 `fun` 已要求这些保证。

泛型策略按层级、类型、值实参的顺序调用。例如，[折叠定理的证明](../../tests/installed-toolchain/formalization/client/customer/Fold.lymx)中，`@applyTo<List<Nat>>(given, suffix)` 从类型实参推断层级，也可写成 `@applyTo.{0}<List<Nat>>(given, suffix)`。

同文件策略可以组合私有辅助函数。从其他源码文件调用公开的 `@tactic` 入口时，可以省略 `#transparent`。检查器在独立的编译期求值作用域中，按本次检查的声明身份启用该入口和它依赖的本模块定义。外部依赖仍遵守各自的接口。策略不能借此展开无关的不透明定义，客户也不能引用私有名字或以该入口的实现作等式证明。若主动公开透明方程，方程只能引用公开声明。[跨文件调用与私有实现变化](../../src/toolchain/src/test/kotlin/lymc/toolchain/SourceTacticTest.kt)及[求值作用域隔离](../../src/kernel/src/test/kotlin/lymc/core/LymKernelCheckedDeltaTest.kt)分别覆盖两层边界。

从 `.lymlib` 导入时，公开 `@tactic` 入口可以使用提供方随发布物附带的受检实现。策略在独立的编译期求值作用域中执行，可以使用本实现所需的私有辅助函数和数据类型。调用方的名字解析、配置实参检查和逻辑归约继续按普通公开接口处理。公开透明方程仍由 `#transparent` 声明。提交的证书须在普通逻辑作用域中通过核验，证书引用的定理和计算方程必须在那里可用。 [发布物与核验](../implementation/logical-bootstrap.md#独立发布与无源码导入)

```lym
import lym.core.List
import lym.proof.plan.*

private fun closePlan(useLocal: Bool, evidence: ProofRef): ProofPlan #total =
    if (useLocal) ProofPlan.sequence([ProofAction.exact(evidence)])
    else ProofPlan.sequence([ProofAction.refl])

@tactic
public fun close(useLocal: Bool, evidence: ProofRef): ProofPlan #total = closePlan(useLocal, evidence)

@tactic
public fun closeWith(evidence: ProofRef): ProofPlan #total = closePlan(true, evidence)

theorem finish(flag: Bool, given: flag == true): flag == true by proof {
    @closeWith(given)
}
```

证明块以 `@closeWith(given)` 直接执行策略。调用也可以传普通配置，例如 `@close(true, given)`。调用支持导入别名、公共重导出以及 `@strategies.close(true, given)` 这样的限定名。`@exact` 等内置短名用于内置动作，同名策略可通过限定名或别名调用。普通代码调用带注解的函数时得到 `ProofPlan` 值，可用于组合其他计划。

实参按声明顺序传入。类型与 `ProofRef` 定义相等的显式值形参可以出现在任意位置，证明器将对应的局部证据或符号项转换为受调用和作用域约束的引用。供策略直接求值的类型、层级和普通配置须闭合，`context` 形参沿用词法推断和显式传递规则。使用一个引用时，证明器核对所选目标中的绑定身份和类型。调用时显式传入的引用可在保留其上下文的后继目标中使用。

`ProofPlan.sequence` 依次执行动作。`ProofPlan.first` 按顺序尝试备选，撤销失败备选对证明状态的修改。`ProofPlan.onGoal` 在从 1 起算的指定子目标执行动作。通过同名的 `ProofAction.sequence`、`ProofAction.first` 和 `ProofAction.onGoal`，可在动作列表中嵌入这些组合。执行中的证明块最多嵌套 64 层。

基本动作包括 `refl`、`assumption`，以及使用显式引用的 `exact` 和 `apply`。`proofRule(theorem)` 生成定理应用，`proofRuleAt(theorem, ref)` 先给定理传入一个调用处的参数。可用普通 `if`、`when`、循环和递归选择规则、生成动作或组合备选。

显式传给策略的组名在调用处解析。策略通过 `ProofRuleGroup` 接收仅对本次调用有效的引用。例如下面的策略使用与 `@solve(rules)` 相同的搜索，展开每个成员都消耗执行额度。

```lym
import lym.core.*
import lym.proof.plan.*

@tactic
public fun fromGroup(rules: ProofRuleGroup): ProofPlan = ProofPlan.sequence([ProofAction.solve(rules)])
```

[折叠用例](../../tests/installed-toolchain/formalization/client/customer/Fold.lymx)用 `@fromGroup(foldRules)` 调用这一策略。证书只保留实际使用的定理。当前不自动枚举导入的组，也不能把组名当作普通证明项。

### 分步计划

`proofStepping(initial, next)` 构造分步 `ProofPlan`。状态类型为 `Type` 中的普通数据类型，`next` 的类型是 `State -> ProofGoal -> ProofStep<State, ProofPlan>`，按 `next(state)(goal)` 分两组应用。`ProofStep` 的第二个类型参数指定子计划类型，`proofStepping` 使用 `ProofPlan`。

```lym
import lym.core.*
import lym.proof.plan.*

private fun next(state: Unit)(goal: ProofGoal): ProofStep<Unit, ProofPlan> #total = when (goal.target()) {
    case ProofTerm.binder(_) => ProofStep.perform<Unit, ProofPlan>(ProofAction.intro, unit)
    case _ => ProofStep.perform<Unit, ProofPlan>(ProofAction.refl, unit)
}

@tactic
fun introduceAndClose(): ProofPlan #total = proofStepping(unit, next)

theorem reflexive(): (flag: Bool) -> flag == flag by proof {
    @introduceAndClose()
}
```

`goal.target()` 返回目标结构，`goal.locals()` 按依赖顺序返回局部绑定。`ProofLocal` 提供 `name()`、`bindingType()` 和 `reference()`。`ProofTerm` 表示等式、绑定器的定义域、应用、可见声明、局部引用、自然数和文本字面量等结构。视图按实际已检查的项提供结构，无法提供的子项以 `ProofTerm.opaque` 表示。展开绑定器后可在下一步读取新引入的局部事实。重写、规则应用和证明闭合由证明器按当前目标检查转换。

| `ProofStep` 的决定 | 后续行为 |
| --- | --- |
| `perform(action, nextState)` | 执行动作。若仍有目标，用新状态和实际后继目标再次调用 `next`。 |
| `focus(position, nextState)` | 选中指定位置的目标。位置从 1 开始，`goal.position()` 和 `goal.goalCount()` 给出当前位置和总数。 |
| `finish`、`fail(message)` | 前者把剩余目标交还外层证明，后者使当前尝试失败。 |
| [`matchLocals`、`preview`、`previewWithDependencies`](#查找证据与预览规则) | 在本步查询局部证据或预览规则应用，还可读取待补项目之间的依赖。 |
| [`matchRules`](#按目标查询规则组) | 从本次调用传入的组中选择候选，取得本步可用的定理引用、原位置和预览。 |
| [`queryTerm`、`sameTerm`、`sameHeadForm`](#当前目标中的项) | 在本步的局部绑定下构造项、查询类型和比较定义相等。 |
| [`inspectHead`、`sameDeclaration`、`inspectLevel`、`compareLevels`](#符号层级与声明身份) | 读取实际的头声明、层级和实参，分别比较声明身份与层级顺序。 |
| [`openBinder`、`closeBinder`](#在绑定器内构造项) | 在查询中引入新变量，核对构造的体，并把函数带回外层。 |
| [`runPlan`](#子计划和多目标组合) | 在当前目标上运行子计划，成功和普通失败分别进入指定状态。 |
| [`runPlanWithResult`](#子计划和多目标组合) | 在当前目标上运行子计划，按成功、普通失败或耗尽的子额度选择下一状态。 |
| [`save`、`restore`](#保存和恢复分支) | 保存当前证明状态，用同一分步计划取得的句柄恢复一次。 |

从视图或查询取得的引用在本步续体和本步调度的子计划中有效。下一步须从新视图重新取得引用，即使目标和绑定未变。

分步计划可使用 `intro`、`rewrite(ref)`、`rewriteBack(ref)` 和 `simpOnly(refs)`。`exactWith(ref, args)` 用实参实例化局部证据并按当前目标检查。`applyWith(ref, args)` 和 `proofRuleWith(theorem, args)` 提供前置参数，再按实际规则类型生成子目标。构造器分支可在证明块中用 `when` 和 `@induct` 展开，再在分支中调用策略。 [分步策略示例](../../examples/proof-tactics/lym.project)

`ProofAction.simpGroups(groups, extra)` 按所给组的顺序展开成员，再追加 `extra` 中的本地引用。两项均为空时，与 `@simpOnly()` 一样尝试直接闭合。非空时使用与 `@simpOnly` 相同的条件检查、循环检测和证据构造。[独立策略](../../tests/installed-toolchain/simplification/strategy/Simplify.lymx)通过布尔配置决定是否启用第二组。

### 当前目标中的项

`ProofStep.queryTerm(request, resume)` 在客户当前目标的上下文中解释 `ProofTermQuery`。结果是 `Option<ProofRef>`，`resume` 在本步内继续选择动作。引用保留原项的类型、实参和层级。策略本身仍是闭合的计算，可以通过引用操作带局部变量的项。

| 请求 | 结果 |
| --- | --- |
| `target` | 当前目标的命题或所需类型 |
| `typeOf(ref)` | 引用项在当前上下文中的类型 |
| `functionOf(app)`、`argumentOf(app)` | 将可见的核心应用 `f(a)(b)` 拆成函数 `f(a)` 和最后一个实参 `b`。不展开定义，也不丢弃类型参数。非应用、含不可见声明或已被遮住的外层绑定时返回 `none` |
| `zeta(term)` | 顺次代入最外层连续的局部绑定，保留其余应用和定义。例如 `val a = x`、`val b = f(a)` 后的 `g(b)` 得到 `g(f(x))`，可再用 `argumentOf` 读取 `f(x)`。没有外层绑定或原项含不可见名字时返回 `none`。[局部绑定与应用查询](../../src/toolchain/src/test/kotlin/lymc/toolchain/OpenTermTacticTest.kt) |
| `project(receiver, field)` | 从实际记录读取客户可见的字段，保留依赖于接收者的类型。字段不存在或不可见时返回 `none` |
| `apply(function, arguments)` | 依次显式应用各个引用的项，允许部分应用。应用不成立时返回 `none`，不自动插入转换或字典 |
| `natural(value)` | 将策略算出的自然数作为客户项返回，保留完整位宽。不能归约为具体自然数时返回 `none`。引用不携带计算它的私有表达式 |

对于公开字段，应用拆分和 `ProofTerm.declaration` 视图按安装时核验的记录字段对应关系判断可见性。视图使用字段的逻辑名称，例如 `client.Box.value`。客户无权读取的字段仍不可见。[多项式策略](../../tests/installed-toolchain/polynomial/strategy/Ring.lymx)逐层查询构造时的字段，先用 `"super"` 取得交换半环的父记录，再用 `"addition"` 和 `"multiplication"` 分别取得两种运算的记录。

`ProofStep.sameHeadForm(left, right, resume)` 在当前上下文中把两项分别归约到弱头正规形，比较这两个结果的完整语法结构。结果为 `false` 时仍可能定义相等。例如，变量 `f` 和函数 `{ x: Nat -> f(x) }` 的弱头正规形不同，按函数类型比较则相等。策略可用这项查询筛选运算，最终证明仍需单独核验。

`ProofStep.sameTerm(left, right, resume)` 先比较两个项的类型，再按共同类型比较定义相等，把 `Bool` 交给 `resume`。此查询不产生等式证据。过期引用会报告错误。查询计入生成额度，生成的决定与载荷计入输出额度。已发布策略的私有实现只供计算策略，不能用它展开客户无权使用的方程。

[幺半群客户](../../tests/installed-toolchain/formalization/client/customer/Fold.lymx)用以下调用传入抽象类型、实际字典及参数。[策略](../../tests/installed-toolchain/formalization/provider/strategies/Apply.lymx)核对 `x` 的类型，从 `m` 读取右单位律，构造 `m.rightUnit(x)` 并核对其结论。最后由 `ProofAction.exact` 提交该项。

```lym source=../../tests/installed-toolchain/formalization/client/customer/Fold.lymx
public theorem abstractRightUnit<A: Type u>(m: Monoid<A>, x: A): m.op(x, m.identity) == x by proof {
    @applyLaw(A, m, "rightUnit", x)
}
```

### 符号层级与声明身份

`ProofStep.inspectHead(term, resume)` 查看原项的应用头，不展开定义。传给 `resume` 的 `ProofHead` 有四种情况。

| 结果 | 含义 |
| --- | --- |
| `declaration(displayName, symbol, levels, arguments)` | 可见的常量。`symbol` 是已经代入实际层级的声明引用，`arguments` 按原顺序列出全部项实参，包括类型实参。显示名只供说明。 |
| `sort(level)` | 直接读取 `Sort` 的层级。比如 `Type u` 对应 `u + 1`。 |
| `other` | 可见的其他项，例如局部变量。 |
| `hidden` | 整个项中含客户不可见的声明或被遮住的绑定。此时不返回任何子项。 |

`ProofStep.sameDeclaration(left, right, resume)` 比较两个可见常量头的声明身份，忽略层级和项实参。两者来自同一声明时返回 `some(true)`，不同声明即使可展开成相同定义，也返回 `some(false)`。任一项隐藏或没有常量头时返回 `none`。

`ProofStep.inspectLevel(level, resume)` 读取一层 `ProofLevelView`，可能是 `fixed(n)`、`parameter`、`successor(base)`、`maximum(left, right)` 或 `imax(left, right)`。策略可以继续查询子层级，不能从参数名或整数构造层级引用。`ProofStep.compareLevels(left, right, resume)` 按所有层级赋值比较。两个方向的 ≤ 都成立时返回 `equal`，只有从左到右或从右到左成立时分别返回 `atMost` 和 `atLeast`，两个方向都不恒成立时返回 `incomparable`。例如 `u` 与 `max(u,v)` 得到 `atMost`，即使它们在某些赋值下相等。

[客户](../../tests/installed-toolchain/levels/client/Relation.lymx)把以 `B` 为示例载体的定理交给[独立策略](../../tests/installed-toolchain/levels/inspect/Reverse.lymx)。策略先核对假设和目标使用同一关系，再确认 `max(v,u)` 与 `max(u,v)` 相等。它从 `swap<B>` 中取出保留层级的 `symbol`，用假设里的 `A`、`x`、`y` 和证据 `h` 重新应用声明。

```lym source=../../tests/installed-toolchain/levels/client/Relation.lymx
public theorem joined<A: Sort max(u,v), B: Sort max(v,u)>(x: A, y: A, h: related(x, y)):
    related(y, x) by proof {
    @reverseWith(swap<B>, h)
}
```

层级引用与项引用一样受当前步骤和绑定器作用域限制。层级比较扣除生成额度，包括判断 `imax` 时对参数是否为零的分类。查询结果不能直接充当证明。

### 在绑定器内构造项

`ProofStep.openBinder(term, resume)` 在客户当前可用的方程下查看项的弱头范式。打开成功时进入一层临时上下文，`resume` 取得 `Option.some` 中的以下一种结果。

| 结果 | 临时上下文内的含义 |
| --- | --- |
| `ProofBinder.pi(domain, variable, codomain)` | 函数类型的定义域、新变量和该变量下的结果类型 |
| `ProofBinder.lambda(domain, variable, body)` | 函数项的定义域、新变量和该变量下的函数体 |

其他项返回 `Option.none`，上下文不变。定义域引用属于进入前的上下文。变量和体只在本层及其内层有效。`queryTerm`、`sameTerm` 和 `sameHeadForm` 可使用外层引用，`ProofTermQuery.target` 仍指原证明目标。可以嵌套打开绑定器，打开操作本身不改变证明树。

`ProofStep.closeBinder(variable, body, resume)` 需要最内层打开时取得的变量引用。检查器用 `body` 构造函数，对照原函数类型检查。若打开的是函数项，则用该项的类型检查。无论检查是否匹配都退出本层，成功时交给续体的是外层可用的函数引用，类型不匹配返回 `Option.none`。退出后再次打开同名同类型的变量也不能沿用旧引用。

除显式失败外，须先关闭所有临时绑定器才能执行证明动作、查询真实目标的局部候选或规则、切换分支或结束本步。[跨包示例](../../tests/installed-toolchain/formalization/provider/strategies/Apply.lymx)中的 `abstractLaw` 打开一个全称目标，用新变量实例化字典中的定理，核对结果与目标的体，再返回抽象后的证据。

### 查找证据与预览规则

`ProofStep.matchLocals(pattern, resume)` 按当前目标的局部上下文查找类型匹配的绑定，并把结果按局部绑定的依赖顺序交给 `resume`。`ProofTypePattern.goal` 使用当前要求的类型，`sameType(ref)` 使用已检查引用的类型，`closed<T>` 使用闭合类型 `T`。这三种查询使用定义相等。

`ProofTypePattern.family(template, arguments)` 先用显式引用应用已检查的类型函数，再按局部类型的结构匹配余下形参。每条 `ProofLocalMatch.matched` 含绑定的引用和按形参顺序推断出的引用。证明器检查实际实参的依赖类型及实例化后的定义相等。推断不完整的候选会被略过。前缀访问示例用 `prefixBound(xs, limit)` 查找列表长度的上界证据，同时取得该证据中的 `limit`。 [前缀策略](../../examples/proof-tactics/prefix/Main.lym)

`ProofStep.preview(rule, resume)` 在当前目标上预览 `apply` 或 `proofRule` 系列动作，使用执行这些动作时相同的匹配和透明展开规则。`Option.some(ProofApplication.matched(...))` 给出推断的实参、待补项目及未定宇宙参数个数。待补项目区分值实参、证明前提和暂不能判断的类型。依赖定义域中尚未补入的实参显示为 `ProofTerm.opaque`。`Option.none` 表示规则无法匹配。实际执行仍用普通动作检查。查询及其 `resume` 在同一步内运行，返回的引用可用于这一步的后续查询和决定。它们随本步结束失效，查询工作计入生成额度，返回的决定计入输出额度。

`ProofStep.previewWithDependencies(rule, resume)` 返回 `Option<ProofPreview>`。`ProofPreview.details(application, dependencies)` 保留上述应用预览，并给出 `ProofDependency.requires(i, j)` 列表，表示要确定第 `i` 项的预期类型，须先填入第 `j` 项。编号按本次预览的待补项目从 1 起算。若依赖经过尚待检查的推断实参，列出阻塞该实参的待补项。相同依赖只列一次，先按 `i` 再按 `j` 排序。

例如规则剩下 `n: Nat`、`k: Nat`、`same: n == k` 和 `zero: k == 0` 时，第三项依赖第一、二项，第四项依赖第二项。用 `applyWith` 给出 `n` 后再次预览，剩下的两个等式都依赖现在的第一项 `k`。这些编号没有证明效力，不能用作项引用。

### 按目标查询规则组

`ProofStep.matchRules(groups, resume)` 对当前目标查询给定的 `List<ProofRuleGroup>`。可用组由调用者显式传给策略，策略可以选择子集和顺序。按组顺序和组内声明顺序检查每个定理，重复的原声明只取首次出现的位置。查询采用 `apply` 的结论匹配规则，略过层级尚未确定或无法预览的应用。没有匹配项时返回空列表。

`resume` 接收 `List<ProofRuleMatch>`。每条 `ProofRuleMatch.matched(groupPosition, memberPosition, rule, preview)` 记录原组在本次查询列表中的位置、定理在原组中的位置、按实际层级实例化的 `ProofRef` 及带依赖的 `ProofPreview`。两个位置都从 1 开始，筛掉不匹配的定理后保留原编号。规则引用遵循本步引用的有效期。预览成功仍可能缺少前提。用 `complete` 包住应用和前提求解，可以在整条路线失败后尝试下一条。

[独立搜索策略](../../tests/installed-toolchain/heuristic/search/Select.lymx)用 `@useOnly(initial)` 和 `@useBoth(initial, successor)` 区分查询范围。[客户](../../tests/installed-toolchain/heuristic/client/Select.lymx)只有 `P(1)` 时，第一条规则要求的 `P(0)` 无法满足，第二条规则可由局部证据闭合。

### 归纳分支的视图

`ProofGoal.branch()` 报告当前分支的构造器视图。`ProofLocal.origin()` 区分普通绑定和归纳假设。归纳假设记录原构造器及递归字段从 1 起算的位置，该字段在本步可引用时附有本步引用。策略可以据此选择关联的归纳假设。构造器的可见性遵循项视图规则。 [列表归纳策略](../../examples/proof-tactics/listindex/Main.lym)

`ProofAction.cases(ref)` 和 `ProofAction.induction(ref)` 用当前作用域中的受检项打开构造器目标。分支按消去器顺序排列，字段、索引细化及随后依赖参数按实际分支上下文实例化。有矛盾证书的不可达分支直接闭合。`induction` 另外使对应的归纳假设可供局部查询及 `assumption` 使用。每个分支关闭后，策略调度器把受检的证明组装到同一个消去器应用中。

[索引归纳策略](../../tests/installed-toolchain/indexed/induction/Index.lymx)用 `typeOf(field)` 取得递归字段的实际类型，再用 `argumentOf` 读取末尾索引。它约定各递归字段有共同的末尾索引，步骤定理先接收这个索引，再按构造器顺序接收各字段与相应的归纳假设。[等高树客户](../../tests/installed-toolchain/indexed/client/Mirror.lymx)中的 `@byIndex(tree, join<A>) { @exact(refl) }` 使用叶子证明和两份子树假设证明镜像的对合律。

`cases` 也能对[互归纳组里的单个族](13-formal-declarations.md#136-匹配与结构递归)分类，只显示该族的可达构造器，不引入归纳假设。`induction` 使用单族普通消去器。多动机归纳可用手写 `@induct` 的假设标注，也可用 `ProofAction.inductionWith(subject, companions)`。 [消去动作实现](../../src/frontend/src/main/kotlin/lymc/elab/LogicElimination.kt) · [源码归纳用例](../../tests/installed-toolchain/formalization/provider/trees/Tree.lymx)

主族的动机从当前目标取得。`companions` 是一列当前作用域中的项引用，按消去器的动机顺序排列并跳过主族。每个动机都要按实际索引、族参数和层级检查。给出非空列表时必须一次给齐。列表为空时，仅在主目标独立于所选对象和被泛化的索引时，才可推导常值伴随动机。主族因固定索引引入的前提不会成为伴随族的目标，但在递归回主族时仍须满足。单族没有受检嵌套消去器时，使用 `induction`。

- [互归纳](../../tests/installed-toolchain/formalization/client/client/Paths.lymx)从左族出发时传右族的命题函数，从右族出发时传左族的命题函数。两种情况下都按声明顺序打开各族分支。
- [列表嵌套归纳](../../tests/installed-toolchain/formalization/client/client/Children.lymx)传入整列子树的命题函数。[策略](../../tests/installed-toolchain/formalization/provider/companions/Induct.lymx)在节点处取得整列假设，在非空列表处分别取得孩子和尾部的假设。客户只能使用自身有权访问的消去器和构造器。

### 子计划和多目标组合

- `ProofPlan.sequencePlans` 和 `ProofPlan.firstPlan` 分别按顺序或备选方式组合固定计划和分步计划。
- `ProofPlan.onGoalPlan` 在指定目标及其后继上运行，`ProofPlan.complete` 要求关闭所选目标。
- `ProofPlan.repeat` 在指定次数内重复，遇到普通失败或无进展时交还此前成功更新的状态。

`ProofStep.runPlan(plan, onSuccess, onFailure)` 在焦点及其后继上运行一个 `ProofPlan`。成功时，下一步接收 `onSuccess` 和实际后继目标。普通失败恢复入口状态，下一步接收 `onFailure` 和恢复后的目标。子计划可以是固定计划、分步计划或调用方传入的尾随证明块，也可以由这些计划组合而成。执行使用当前活动预算，子预算耗尽由其所有者处理，外层额度耗尽继续传播到相应边界。

`ProofStep.runPlanWithResult(plan, resume)` 在相同的焦点和预算下运行子计划。`resume` 的类型是 `ProofPlanResult -> State`。如果全部目标已经关闭，证明直接结束。仍有目标时，下一步接收 `resume(result)` 和相应的目标。旧的 `runPlan` 调用保持原写法。逐项匹配 `ProofStep` 的代码需要覆盖新增的构造器。

| `ProofPlanResult` | 下一步可见的目标 |
| --- | --- |
| `succeeded` | 成功运行后的目标。要保证闭合指定目标，用 `complete` 包住子计划 |
| `failed` | 普通失败后恢复的入口目标，例如没有匹配的前提 |
| `generationExhausted`、`outputExhausted`、`executionExhausted` | 子额度耗尽后恢复的入口目标。已使用的各项额度不退还 |

[重试策略](../../tests/installed-toolchain/heuristic/strategies/Retry.lymx)读取结果后只调整耗尽的一项，最多再尝试一次。[客户](../../src/toolchain/src/test/resources/client/Retry.lymx)用尾随证明块提供行动。过期的局部引用不能作为 `runPlanWithResult` 的普通失败恢复。直接使用两路 `runPlan` 时，原有的过期引用拒绝仍可进入其失败分支。

`ProofPlan.allGoals(body)` 按进入时的顺序逐个处理入口目标。每次运行隔离该目标及其后继，所以位置变化会保留原来的遍历对象。成功时可交还新产生的子目标，普通失败时恢复整个组合的入口状态。要逐个闭合，可用 `ProofPlan.allGoals(ProofPlan.complete(body))`。下面的片段假定已导入 `lym.proof.plan.*`。

```lym
@tactic
public fun allGoals(body: ProofPlan): ProofPlan #total = ProofPlan.allGoals(body)
```

在多个前提打开后可写 `@allGoals() { @assumption() }`，让每个目标在自己的上下文中查找证据。

### 保存和恢复分支

`ProofStep.save(resume)` 保存当前分步计划可见的整棵证明树，包括选中的目标、其余子目标、局部绑定、前提之间的依赖和已经填好的证据。下一步仍在当前目标上执行，状态由 `resume : ProofBranch -> State` 给出。`ProofBranch` 的构造器私有。

`ProofStep.restore(branch, next)` 消耗句柄，放弃当前树并在保存的树上以状态 `next` 继续。要稍后返回当前分支，可先保存再恢复另一条分支。重复使用句柄或在内层分步计划中恢复外层句柄会终止检查。退出计划即释放尚未使用的句柄。

两个操作都开始新的一步。保存分支不会延长局部 `ProofRef` 的有效期。恢复后要从新视图重新取得引用。外层调用传入的引用仍受原来的上下文约束。已消耗的生成、输出和执行额度不会恢复。

[评分调度示例](../../tests/installed-toolchain/heuristic/planner/Schedule.lymx)先保存存在目标，展开第一个见证并给新前提评分。需要比较另一条路线时，策略保存第一个前提，回到存在目标，展开第二个见证。之后可直接切换两个前提。[客户](../../tests/installed-toolchain/heuristic/client/Schedule.lymx)分别提供第一种和第二种证据。

### 尾随证明块

`@name(args) { ... }` 把证明块传给策略签名中最后一个非 `context` 的值形参。该形参的已检查类型须与 `ProofPlan` 定义相等，允许使用类型别名。括号中按声明顺序提供其余实参，`context` 实参可全部显式给出，或全部由词法上下文补入。也可以在括号中将普通 `ProofPlan` 值直接传给该形参。

调用 `mustClose(plan)` 构造一个计划值，`@mustClose() { ... }` 则把尾随证明块交给策略并在当前证明中执行返回的计划。以下片段同样使用 `lym.proof.plan.*`。

```lym
@tactic
fun mustClose(body: ProofPlan): ProofPlan #total = ProofPlan.complete(body)

theorem closeIntroduced(flag: Bool): (given: flag == true) -> flag == true by proof {
    @mustClose() {
        @intro(given)
        @exact(given)
    }
}
```

策略可以选择、转交或重复执行尾随证明块。每次执行都在选中的目标上重新检查该块，成功后将后继目标交还外层组合。证书与持久工件只保存可独立核验的项。

块中的名字按调用处的词法环境解析。在兄弟目标上执行时，捕获的名字须仍指向原绑定。即使有同名的局部绑定或全局声明，引用已失效的绑定也会报错。块内 `@intro(given)` 引入的名字只在块内可见。若后继目标仍携带这项前提，块外可用 `@assumption()` 查找它。 [组合策略示例项目](../../examples/proof-tactics/strategies/Combinators.lymx)

### 预算和诊断

每次外层源码策略调用使用三项额度，嵌套调用、子计划和尾随证明块共享这些额度。可用 [`--tactic-budget`](../implementation/project-cli.md#策略检查预算) 调整。[`check --tactic-trace`](../implementation/project-cli.md#查看策略执行记录) 显示规则查询、动作尝试、回退和实际消耗。

| 阶段 | 默认上限 | 计量内容 |
| --- | ---: | --- |
| 生成 | 65536 | 实参和尾随证明块的展开与求值、分步视图的构造与查询、字面量处理 |
| 输出 | 4096 | 展开后计划和决定的节点与载荷。整数按位宽、文本按 UTF-16 码元计量。 |
| 执行 | 16384 | 调度、动作、匹配、搜索和证书试验 |

一步内的查询按实际发出的请求计量输出，包括查询种类、参数、列表元素、显式规则或类型模板、算出的字段名和数字载荷。留在生成器内等待回答的函数及其捕获值在求值时计入生成工作。同一后续函数不随每次中间查询重复输出。最终决定及其携带的动作、状态和子计划仍需计量。

`ProofPlan.withBudget(generation, output, execution, body)` 在开始运行 `body` 时设置子额度，三个 `Nat` 实参均须在 `1..2147483647`。包装节点的生成由外层计量。子计划执行中的嵌套调用、重复和备选累计使用已生效的各层额度，回滚时保留已发生的开销。把 `withBudget` 放在 `repeat` 内会在每次重复时建立新子额度，放在 `repeat` 外则所有重复共享同一子额度。

达到子额度时，从该子计划入口回滚，边界外的备选、`runPlan` 失败分支或 `runPlanWithResult` 续体可使用外层剩余额度。同一次工作触及多层上限时，以最外层不足的额度为准。它的内部组合继续传递耗尽，直至该层退出。最外层额度耗尽会中止调用。诊断给出耗尽阶段、额度、策略调用位置和当前目标，分支构造器可见时也列出该分支。`lymc goal` 可查询检查时已到达的位置及实际形成的证明目标。 [目标查询](../implementation/project-cli.md#查询当前位置的证明目标)

生成动作失败时，诊断保留调用位置及当时的目标，并报告该动作的构造位置。直接构造 `ProofAction` 或调用 `proofRule`、`proofRuleAt` 时记录构造位置。间接应用产生动作时，可使用该应用的位置补全缺少的构造位置。通过容器、分支和递归传递动作时，调用使用实际执行的那个动作的位置。
