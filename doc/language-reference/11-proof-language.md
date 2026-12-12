# 11. 证明语言

proof block 构造普通核心证书。搜索或自动化不能直接把目标标为 proved，也不能临时加入受信 theorem 或 arithmetic postulate。

函数契约用 `#` 子句声明。证明块中的 `@` 动作构造证据，由 kernel 核验生成的核心项。 [函数契约](10-contracts.md)

## 11.1 目标与局部事实

```lym
theorem keep<A: Type>(x: A): x == x by proof {
    @exact(refl)
}
```

`theorem` 的最终结论必须在 `Prop` 中。kernel 检查证明后登记不透明定理，供后续证明引用。归约到构造器所需的见证可以用普通透明定义，例如 `fun <A: Sort u> reflValue(x: A): x == x by proof { @exact(refl) }`。函数体中的证明块按声明的结果类型构造并检查函数值。

`@exact(term)` 检查项是否具有当前目标类型；`@assumption()` 查找匹配的局部证据，`@assumption(name)` 选定一个局部证据。未解 wildcard 和不匹配类型不能进入最终证书。

内置证明动作使用未限定的名字，实参可以引用限定名，例如 `@apply(lib.rule)`。自定义策略的名字按普通导入和可见性规则解析。

`@intro(name)` 引入函数/量词前提；`@apply(rule)` 按实际 rule 类型产生子目标；`@have(name, proposition) { ... }` 和 `@show(proposition) { ... }` 建立局部证明或切换到定义相等的目标。

`@apply` 先用规则的结论与当前目标匹配并推断实参。需要时，在预算内展开规则类型和目标中的透明定义，也可展开规则类型里隐藏的函数参数。剩余的实参和前提按声明顺序成为子目标。解决一个子目标后，依赖它的目标会在下一条动作、组合块或分步决策读取时使用已填入的项。

通过 `@apply`、`@rewrite`、`@rewriteBack` 或 `@simpOnly` 点名源码函数时，按其 `total` 接口检查。已检查的定理和当前作用域内的证据可按各自的类型使用。 [类型与证明中的调用](08-effects-purity-termination.md#83-错误类型与调用)

`@solve(rule1, rule2)` 优先使用当前上下文中类型匹配的证据，然后按指定顺序尝试可见的已检查定理。它沿用 `@apply` 推断实参，并按目标的头部与形状筛选候选。先尝试原目标，需要时再展开目标头部或局部不匹配的透明子项。前提使用同一组规则递归处理。`@solve()` 只查找当前局部证据。当前不能把 `rulegroup` 名称作为一组定理传给 `@solve`。失败会恢复当前目标，报告未得到的前提或搜索界限。成功生成普通证明项，由 kernel 检查。

`@sequence() { ... }` 依次执行一组动作。`@first() { @try() { ... } @try() { ... } }` 按书写顺序选择第一个使目标取得进展的备选。失败的备选恢复进入时的目标、局部事实和证书，已经消耗的搜索预算继续计入。`@onGoal(2) { ... }` 在当前第二个子目标及其后继目标上运行一组动作。位置从 1 开始，其他子目标保持原有顺序。结束时仍需关闭所有目标。

## 11.2 等式与计算

等式的 `@rewrite`、`@rewriteBack`、`@subst` 和 `@calc` 使用等式消去和转换构造证书。`@rewrite` 和 `@rewriteBack` 也接受 Iff，在逻辑位置组合双向蕴含。重写方向、载体层级和依赖上下文均要匹配。

`@calc(A, x, y, z)` 将各端点按 `A` 定型，并核对当前目标与 `Eq<A,x,z>` 定义相等。它按书写次序生成 `x == y` 和 `y == z` 两个子目标，全部完成后组合证书。最短的链需要两个端点。

`@simp()` 尝试用定义相等关闭 Eq 或 Iff 目标。`@simpOnly(rule, ...)` 按显式指定的 checked 等式或 Iff 规则化简目标，规则可以来自导入定理和当前局部证据。Iff 重写与等式重写的证书不同，见 [rewrite/simp](../implementation/checked-rewrite-simp.md)。

## 11.3 归纳与分情况

证明 `when`、`@induct` 和 `@destruct` 使用归纳消去器。构造器字段保留原依赖类型；分支证据、索引等式、transport 与 IH 都需要形成合法核心项。

这些入口与 `@intro(Pattern)` 共用嵌套构造子和整体别名 `name : Pattern`。证明分支使用互斥模式；模式守卫和 `|` 备选属于值 `when`。分支块允许唯一末尾 `_` 处理剩余输入；兜底不能绑定字段或 `with` 假设。连续 `@destruct` 会恢复同一模式作用域已拥有、被依赖消去暂时泛化的后续局部证据；内部嵌套拆分使用同一规则。显式证明 `when` 中被泛化的用户参数由 `@intro` 恢复。

无法到达的分支通过矛盾证书排除，不允许仅因匹配器没有解出约束就删除。`@exfalso(evidence)` 使用显式的 `False` 证据。`@contradiction()` 查找局部 `False` 证据，或将匹配的局部前提传给可得 `False` 的反证。`@unreachable() { ... }` 在当前作用域打开一个 `False` 目标。三者都用普通的 `False` 消去完成当前目标。

归纳目标应显式量化需要变化的参数。固定索引或计算证明项可能要求显式等式参数、投影和上下文转换，不自动获得一般定理搜索。

证明 `when` 的每个分支都必须完成细化后的目标。当所有分支都可证明不可达时，可写空分支块。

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

### 列表形嵌套归纳

`@induct(subject)` 从当前目标构造主归纳动机。互归纳和嵌套归纳的分支覆盖受检消去器中的各族及容器。目标独立于主归纳对象及其索引时，可以作为其他族的常值动机。要推导依赖型的伴随动机，在对应分支用 `with hypothesis: proposition` 标出递归字段的归纳结论。定型器从该命题抽象出实际递归字段和可泛化的索引。多个标注指定同一个动机时，它们须定义相等。

树的 `mapSize` 用 `case Tree.node(label, children) with childrenIH: sumSizes(mapChildren(transform, children)) == sumSizes(children)` 指定孩子列表的动机。`case List.nil` 证明空列表的结论。`case List.cons(child, tail) with childIH, tailIH` 分别取得当前孩子的树命题与剩余列表的列表命题。两份假设针对实际字段的值。 [完整的树证明](../../tests/installed-toolchain/formalization/provider/trees/Tree.lymx)

## 11.4 实现边界

`@apply` 与显式规则搜索 `@solve` 按相同的匹配规则实例化参数。规则前提在所依赖的实参通过检查后，以这些实际值实例化。回溯恢复候选实参，已消耗的额度仍计入本次证明。

用作 `@tactic` 的函数须为全函数，`context` 形参依普通调用规则解析。生成器在可见计算规则和调用预算内求值。生成的动作与手写动作使用相同的规则匹配和证据检查。无改写的非空 `simpOnly` 保持原目标。

分步计划支持 `perform`、`focus`、`runPlan`、`matchLocals`、`preview`、`finish` 和 `fail`。固定、分步和尾块计划可由 `sequencePlans`、`firstPlan`、`onGoalPlan`、`allGoals`、`complete` 和 `repeat` 组合，也可作为 `runPlan` 的参数。子计划成功时，父计划读取实际后继目标。子计划普通失败时，父计划从原目标继续。父计划、子计划和块内的嵌套策略共用本次调用的生成、输出和执行额度。

`ProofGoal` 视图和查询返回的 `ProofRef` 在本步续体及本步调度的子计划中有效，下一步须重新读取，即使目标和绑定相同。调用时显式传入的引用可在保留其上下文的后继目标中使用。尚未取得所需实参的依赖前提保留其编号，取得实际证据后才可选中。独立前提可提前求解。

每个目标有自己的作用域。引入、改写及规则应用完成的证据须能还原至原目标的作用域，并具有原命题的类型。显式使用的公理计入信任摘要。 [形式化声明](13-formal-declarations.md) · [信任摘要](19-diagnostics-trust-build.md#192-trust-summary)

## 11.5 自定义 tactic

计划接口支持固定的动作序列和按证明状态决策的分步计划。动作包括 `intro`、`refl`、`assumption`、`exact`、`exactWith`、`apply`、`applyWith`、`proofRule` 系列、`rewrite`、`rewriteBack`、`simpOnly`、`cases` 和 `induction`。动作可以嵌套在 `ProofAction.sequence` 或 `ProofAction.first` 中。

无参数的 `@tactic` 声明注解将顶层、无接收者的 total 函数登记为可导入的证明入口。`.lym` 用 `#total` 声明这些保证，`.lymx` 的 `fun` 已要求相同保证。函数显式声明 `ProofPlan` 或与之定义相等的返回类型，并检查纯性、终止性和无语言级异常逸出。

同文件策略可以组合私有辅助函数。直接从其他源码文件调用时，策略需要 `#transparent`，求值所需的辅助方程也须可见。公开透明方程只能引用公开声明。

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

证明块以 `@closeWith(given)` 直接执行策略。调用也可以传普通配置，例如 `@close(true, given)`。调用支持导入别名、公共重导出以及 `@strategies.close(true, given)` 这样的限定名。`@exact` 等内置短名用于内置动作，同名策略可通过限定名或别名调用。泛型策略可以使用普通类型和层级实参，例如 `@make<Nat>(1)` 和 `@make.{0}<Nat>(1)`。普通代码调用带注解的函数时得到 `ProofPlan` 值，可用于组合其他计划。

实参按声明顺序传入。类型与 `ProofRef` 定义相等的显式值形参可以出现在任意位置，证明器将对应的局部证据或符号项转换为受调用和作用域约束的引用。供策略直接求值的类型、层级和普通配置须闭合，`context` 形参沿用词法推断和显式传递规则。使用一个引用时，证明器核对所选目标中的绑定身份和类型。策略函数可以保存和传递这些引用。

`ProofPlan.sequence` 依次执行动作。`ProofPlan.first` 按顺序尝试备选，撤销失败备选对证明状态的修改。`ProofPlan.onGoal` 在从 1 起算的指定子目标执行动作。通过同名的 `ProofAction.sequence`、`ProofAction.first` 和 `ProofAction.onGoal`，可在动作列表中嵌入这些组合。执行中的证明块最多嵌套 64 层。

基本动作包括 `refl`、`assumption`、使用显式引用的 `exact` 和 `apply`。`proofRule(theorem)` 生成定理应用，`proofRuleAt(theorem, ref)` 先给定理传入一个调用处的参数。可用普通 `if`、`when`、循环和递归生成动作或组合备选。Prelude 中的 `ProofRuleGroup` 和 `ProofAction.solve` 保留了数据表示，当前没有生成受检规则组并执行该动作的源码路径。

### 分步计划

`proofStepping(initial, next)` 构造分步 `ProofPlan`。状态类型为 `Type` 中的普通数据类型，`next` 是从状态和 `ProofGoal` 到 `ProofStep<State, ProofPlan>` 的 total 函数。`ProofStep` 的第二个类型参数指定子计划类型，`proofStepping` 使用 `ProofPlan`。

```lym
import lym.core.*
import lym.proof.plan.*

private fun next(state: Unit, goal: ProofGoal): ProofStep<Unit, ProofPlan> #total = when (goal.target()) {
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

`ProofStep.perform(action, nextState)` 执行动作并按实际后继目标再次调用 `next`。`ProofStep.focus(position, nextState)` 按当前目标列表的 1 起算位置切换焦点，`goal.position()` 和 `goal.goalCount()` 报告该列表的位置和长度。`ProofStep.finish<State, ProofPlan>` 将剩余目标交还外层证明，`ProofStep.fail<State, ProofPlan>(message)` 使当前尝试失败。目标全部关闭时分步计划结束。由视图取得的引用只在当前步有效，后续步骤从新视图取得引用。

分步计划可使用 `intro`、`rewrite(ref)`、`rewriteBack(ref)` 和 `simpOnly(refs)`。`exactWith(ref, args)` 用实参实例化局部证据并按当前目标检查。`applyWith(ref, args)` 和 `proofRuleWith(theorem, args)` 提供前置参数，再按实际规则类型生成子目标。`ProofPlan.sequencePlans` 和 `ProofPlan.firstPlan` 可组合固定和分步计划。`ProofPlan.onGoalPlan` 在指定目标及其后继上运行，`ProofPlan.complete` 要求关闭所选目标，`ProofPlan.repeat` 在指定次数内重复，遇到普通失败或无进展时交还此前成功更新的状态。用证明块中的 `when` 和 `@induct` 展开构造器分支，并可在分支中调用策略。 [分步策略示例](../../examples/proof-tactics/lym.project)

### 查找证据与预览规则

`ProofStep.matchLocals(pattern, resume)` 按当前目标的局部上下文查找类型匹配的绑定，并把结果按 telescope 顺序交给 `resume`。`ProofTypePattern.goal` 使用当前要求的类型，`sameType(ref)` 使用已检查引用的类型，`closed<T>` 使用闭合类型 `T`。这三种查询使用定义相等。

`ProofTypePattern.family(template, arguments)` 先用显式引用应用已检查的类型函数，再按局部类型的结构匹配余下形参。每条 `ProofLocalMatch.matched` 含绑定的引用和按形参顺序推断出的引用。证明器检查实际实参的依赖类型及实例化后的定义相等。推断不完整的候选会被略过。前缀访问示例用 `prefixBound(xs, limit)` 查找列表长度的上界证据，同时取得该证据中的 `limit`。 [前缀策略](../../examples/proof-tactics/prefix/Main.lym)

`ProofStep.preview(rule, resume)` 在当前目标上预览 `apply` 或 `proofRule` 系列动作，使用执行这些动作时相同的匹配和透明展开规则。`Option.some(ProofApplication.matched(...))` 给出推断的实参、待补项目及未定宇宙参数个数。待补项目区分值实参、证明前提和暂不能判断的类型。依赖定义域中尚未补入的实参显示为 `ProofTerm.opaque`。`Option.none` 表示规则无法匹配。实际执行仍用普通动作检查。查询及其 `resume` 在同一步内运行，返回的引用可用于这一步的后续查询和决定。它们随本步结束失效，查询工作计入生成额度，返回的决定计入输出额度。

`ProofGoal.branch()` 报告当前分支的构造器视图。`ProofLocal.origin()` 区分普通绑定和归纳假设。归纳假设记录原构造器及递归字段从 1 起算的位置，该字段在本步可引用时附有本步引用。策略可以据此选择关联的归纳假设。构造器的可见性遵循项视图规则。 [列表归纳策略](../../examples/proof-tactics/listindex/Main.lym)

`ProofAction.cases(ref)` 和 `ProofAction.induction(ref)` 用当前作用域中的受检项打开构造器目标。分支按消去器顺序排列，字段、索引细化及随后依赖参数按实际分支上下文实例化。有矛盾证书的不可达分支直接闭合。`induction` 另外使对应的归纳假设可供局部查询及 `assumption` 使用。每个分支关闭后，策略调度器把受检的证明组装到同一个消去器应用中。

这两个生成动作使用单族的普通消去器。需要多个动机的互归纳，或需要容器内部子项假设的嵌套归纳，使用手写 `@induct` 和伴随动机所需的假设标注。 [消去动作实现](../../src/frontend/src/main/kotlin/lymc/elab/LogicElimination.kt) · [源码归纳用例](../../tests/installed-toolchain/formalization/provider/trees/Tree.lymx)

### 子计划和多目标组合

`ProofStep.runPlan(plan, onSuccess, onFailure)` 在焦点及其后继上运行一个 `ProofPlan`。成功时，下一步接收 `onSuccess` 和实际后继目标。普通失败恢复入口状态，下一步接收 `onFailure` 和恢复后的目标。子计划可以由策略在本步计算，也可以是调用方传入的尾块。执行使用当前活动预算，子预算耗尽由其所有者处理，外层额度耗尽继续传播到相应边界。

`ProofPlan.allGoals(body)` 按进入时的顺序逐个处理入口目标。每次运行隔离该目标及其后继，所以位置变化会保留原来的遍历对象。成功可交还新产生的子目标，普通失败恢复整个组合的入口状态。要逐个闭合，可用 `ProofPlan.allGoals(ProofPlan.complete(body))`。下面的组合可由任意用户模块定义。

```lym
@tactic
public fun allGoals(body: ProofPlan): ProofPlan #total = ProofPlan.allGoals(body)
```

在多个前提打开后可写 `@allGoals() { @assumption() }`，让每个目标在自己的上下文中查找证据。

### 尾随证明块

`@name(args) { ... }` 把证明块传给策略签名中最后一个非 `context` 的值形参。该形参的已检查类型须与 `ProofPlan` 定义相等，允许使用类型别名。括号中按声明顺序提供其余实参，`context` 实参可全部显式给出，或全部由词法上下文补入。也可以在括号中将普通 `ProofPlan` 值直接传给该形参。

调用 `mustClose(plan)` 构造一个计划值，`@mustClose() { ... }` 则把尾随证明块交给策略并在当前证明中执行返回的计划。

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

策略可以选择、转交或重复执行尾块。每次调度从实际选中的目标重新检查块，因此 `@intro(given)` 引入的前提可供同一块后续步骤使用。块按调用处的词法环境解析名字。尾块可在兄弟目标上运行，共有绑定依据实际上下文身份保留。使用已失效的捕获名时报告错误，即使存在同名的局部绑定或全局声明。`@assumption()` 仍可从选中目标的实际证据中查找。块内引入的源码名字只在块内绑定，实际后继携带的前提可在块外由 `@assumption()` 使用。成功时把实际后继目标交还外层组合。证书与持久工件只保存可独立检查的已检查项。 [组合策略示例项目](../../examples/proof-tactics/strategies/Combinators.lymx)

### 预算和诊断

每次外层源码策略调用的默认上限为生成 `65536`、输出 `4096` 和执行 `16384`。源码检查请求可配置这三个额度。生成计入实参和尾块的展开、求值、分步视图的构造与查询及处理字面量的工作。输出计入展开后的计划与决定的节点和载荷，整数按位宽、文本按 UTF-16 码元计。执行计入调度、动作、匹配、搜索和试验证书等工作。最终由 kernel 检查原目标的完整证书。 [检查请求选项](../implementation/project-cli.md#策略检查预算)

`ProofPlan.withBudget(generation, output, execution, body)` 在开始运行 `body` 时设置子额度，三个 `Nat` 实参均须在 `1..2147483647`。包装节点的生成由外层计量。子计划执行中的嵌套调用、重复和备选累计使用已生效的各层额度，回滚时保留已发生的开销。把 `withBudget` 放在 `repeat` 内会在每次重复时建立新子额度，放在 `repeat` 外则所有重复共享同一子额度。

达到子额度时，从该子计划入口回滚，边界外的备选或 `runPlan` 失败续体可使用外层剩余额度。同一次工作触及多层上限时，以最外层不足的额度为准。它的内部组合继续传递耗尽，直至该层退出。诊断给出耗尽阶段、额度及策略调用位置。`lymc goal` 可查询检查时已到达的位置及实际形成的证明目标。 [目标查询](../implementation/project-cli.md#查询当前位置的证明目标)

生成动作失败时，诊断保留调用位置及当时的目标，并报告该动作的构造位置。直接构造 `ProofAction` 或调用 `proofRule`、`proofRuleAt` 时记录构造位置。间接应用产生动作时，可使用该应用的位置补全缺少的构造位置。通过容器、分支和递归传递动作时，调用使用实际执行的那个动作的位置。
