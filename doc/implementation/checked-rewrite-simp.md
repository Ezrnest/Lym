# Checked rewrite 与 simp 子集

简化器使用显式受检规则。规则实例、逻辑映射和等式转换都形成普通 Core 证明项，由 kernel 检查。v0.1.0 新工具链在前端合成证明，安装器核验完整证书。 [新工具链的实现](logical-bootstrap.md#等式目标重写)

## 旧检查器的规则索引

`ECheckedRewriteRegistry` 从 module 实际持有的 checked environment 读取声明类型，再登记最终返回 `Eq` 或 `Iff` 的声明。条目包含 core 名、关系种类、声明来源和 `trusted` 标记。只有 surface binding、失败证明或未进入环境的候选不会成为规则。重名指向多个不同声明时给出歧义诊断。

这是可用性索引，不是默认全局 simp 集合。`@simpOnly(...)` 只用显式列出的规则；它也可以使用当前局部假设或已检查的 `@have` 证据。全局名字仍经过源码的导入和私有访问检查，没有通过自动扫描规则穿透模块权限。registry 不读取 Lean `[simp]` 属性，也不宣称实现 mathlib 的 `grind_pattern` 或 simproc。

显式 trusted axiom 可以由用户选作规则，原 trust summary 保留。内部逻辑证书所用的 `andLeft`、`andRight`、`iffRefl`、`rewriteAndMap`、`rewriteOrMap` 则必须来自有 checked body 的非 trusted 声明；同名公理不能自动充当这些支撑。两个 map 函数位于 `prelude/lym/logic/CheckedRewrite.lymx`，按普通源码定义检查，没有名字通关路径。

## 动作语义

```lym
@rewrite(path)
@rewriteBack(equivalence)
@rewrite(existsCongr(P, Q, pointwise))
@simpOnly(firstRule, secondRule)
@simp()
```

`@rewrite` 和 `@rewriteBack` 接受 Eq 或 Iff 的名字、局部证据和带参数的证明项。名字形式按当前目标实例化；有未解决前提时明确失败，不能凭目标猜出前提。需要显式参数的规则可以先由 `@have` 给出具体证据，再传给 `@simpOnly`。

命名规则匹配保留声明原始的参数 telescope 和结果，同时尝试原始与透明归约后的表达式。匹配 `f(x)` 时，`q(f(x))` 的外层应用和部分应用的等式构造器也可能满足这个语法形状。逐项确认推断实参符合前面参数实例化后的域，再用它们构造待证前提。类型不合的候选应跳过，继续在子项中匹配。识别 Iff 别名需要展开，但不能因此先丢弃规则左端的原始函数调用：向量、矩阵等索引类型的参数可能正是从这些调用中确定的。关系识别与匹配候选的保留是两步独立处理。

若已知的等式形如 `f == asCompute()`，且局部参数 `f` 自由出现于目标，替换所有出现处时可以直接以原目标构造等式消去的动机。匹配器对每条规则求一次自由变量集，在经过绑定器时据此避免捕获。独立编译的客户用此规则证明 `use(f,n,e) == named(n,e)`。将右侧改为 `named(Succ(n),e)` 后，替换仍然成立，随后的 `refl` 会在错误实参处失败。

`@simpOnly` 按给定顺序反复尝试规则；每一步都针对更新后的目标重新实例化。因此前一个规则产生的匹配位置，以及同一定理在不同实参上的实例，都能继续处理。已知规则不匹配时跳过，未知名字、非 Eq/Iff 证据或未解参数不会静默忽略。它保留简化后的目标，随后可用 `@simp()`、`@exact` 或其他动作完成证明。

简化检测重复目标，并限制一次调用最多 128 个实际改变目标的步骤。循环或超限是带规则名字的失败，不是成功停止。`@rewrite` 仍可用于有意执行一次的对称规则。裸 `@simp()` 关闭两边 definitionally equal 的 Eq 或 Iff；它不是一般命题判定器，也不会导入排中律、命题外延性或 choice。

若规则两端是不同的具名调用，写出的出现位置仍可替换，即使两个函数都透明且最终返回同一个值。只有在退回完整归约后才找到位置、且等式两端已经是相同的项时，`@simpOnly` 保留原目标，不把归约其他子项算作这条规则的贡献。这样下一条规则仍能看到原来的函数调用。显式的单步 `@rewrite` 和 `@rewriteBack` 仍可请求该转换。[归约和替换的对照](../../src/frontend/src/test/kotlin/lymc/elab/proof/EqualityRewriteTest.kt)

## 显式组和条件前提

手写 `@simpOnly` 和生成的 `ProofAction.simpGroups` 使用同一个[简化器](../../src/frontend/src/main/kotlin/lymc/elab/proof/RuleSimplification.kt)。成员按定义方绑定的定理身份展开。合并多个来源时保留首次位置。只导入某个组不会使其参与当前化简。

例如规则 `guard.fixed` 把 `apply(f,x)` 化为 `x`，前提是 `f(x) == x`。先从出现位置确定 `f` 和 `x`，再实例化前提。只有类型为 `Prop` 的待证命题才能交给[规则搜索](../../src/frontend/src/main/kotlin/lymc/elab/proof/RuleSearch.kt)。它可用局部证据，也可使用当前简化列表里的定理。取 `f = box<A>(flag)` 时，给出 `boxes.unpack` 可使用 `boxes.remove` 证明前提。缺失前提时继续尝试同一规则的其他出现位置以及后续规则。整轮停下后仍被该前提阻塞，才报告对应规则和待证命题。

匹配、搜索前提和改写共用执行额度。前提证明作为实际参数进入改写证书。在 `g(apply(box<A>(flag),x))` 下的等式替换仍通过等式消去构造。[独立复核](../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)分别补入两条定理，并对照直接给出局部前提时的证书。

## Eq 与 Iff 的不同证书

Eq 重写沿现有 `Eq.J` transport 证书路径。Iff 在当前源码中是 `And<P -> Q, Q -> P>` 的透明别名；逻辑重写使用这两个方向的函数，构造原目标和新目标之间的逻辑映射。它没有把 Iff 当成 Prop 的等式。

Iff 可以作为整个目标或逻辑子命题的重写规则，并在 `And`、`Or`、非依赖蕴含（包括 `Not`）中传递。保持定义域的 Pi 结论位置也可构造函数证书，例如规则 `P ↔ Q` 可改写 `((x: A) -> P)`。不会自动改变真正依赖 Pi 的定义域，也不捕获量词中新绑定的局部变量来实例化外层规则。

`Exists` 的完整命题可以由真实 checked 规则改写。例如任意 `A: Sort u` 下：

```lym
public theorem underAnd<A: Sort u>(P: A -> Prop, Q: A -> Prop, R: Prop,
    pointwise: (x: A) -> Iff<P(x), Q(x)>):
    Iff<And<R, Exists<A, P>>, And<R, Exists<A, Q>>> by proof {
    @rewrite(existsCongr(P, Q, pointwise))
    @simp()
}
```

这里使用的是已检查的 `existsCongr` 整体规则；简化器没有自动深入任意依赖谓词或 `Exists` 的 lambda 字段。如果要在任意 `F: Prop -> Prop` 中把 `P` 换为 `Q`，应提供适用的 checked congruence，或显式导入命题外延性并给出 `propExt(P, Q, same)` 得到的等式。仅有 `same: Iff<P,Q>` 不能自动证明 `P == Q`。非逻辑位置遇到 Iff 时会给出这一边界的诊断。
