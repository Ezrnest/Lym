# Rattle 与 AnTT 设计参考

整理于 2026-12-19，依据 Anthropic 的[研究预览版 3237c1496](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md)。上游注明不提供后续维护。下文核对了公开源码与定理陈述，未在本地构建 Rattle、重放其证明或复测性能。Lym 的现行规则见[语言参考](../language-reference/README.md)，后续设计见[路线图](../roadmap/README.md)。

Rattle 和 Lym 都用一次下标访问说明契约能保证什么。调用者要知道下标有效，实现者还要证明读到的是**这个位置的元素**。[Rattle](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md) 用 Rust 风格的程序操作内存，用 [AnTT](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/README.md) 表达数学模型、契约与证明。Lym 在[同一门语言](../language-reference/02-language-layers.md)中编写程序、规格与证明，满足全函数要求的可执行定义可以直接出现在定理里。

| 正在设计什么 | 优先对照的问题 |
| --- | --- |
| [下标与前提检查](#下标与前提检查) | 调用处拿不出证明时，可以运行判定吗？ |
| [可变借用与共享对象](#可变借用与共享对象) | 返回一个可写引用后，何时才能确定容器的内容？ |
| [终止、失败与回调](#终止失败与回调) | 修改传入对象的函数能否声明为 `total`？ |
| [程序与数学定义](#程序与数学定义) | 能否直接在定理中调用解释器？另写模型时，两者靠什么联系？ |
| [科学计算与误差](#科学计算与误差) | 算法收敛能为某一次浮点计算保证什么？ |
| [数学库与证明工具](#数学库与证明工具) | 交换元素后哪些运算的结果不变？改动一个定义后哪些证明需要重查？ |
| [编译与独立复核](#编译与独立复核) | 后端定理从哪一层开始，覆盖哪个可执行文件？ |

## 下标与前提检查

[Rattle 示例库的 `Vec.at`](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests/programs/vec/vec/src/lib.rt#L68-L74) 接收 `&self` 和 `usize`，返回 `&T`。它的两个子句写在 Rattle 源码里，由证明助手 AnTT 解释。

```rattle
requires { index < length self.now }
ensures { specs.IsAt self.now index result.now }
```

`self.now` 是借用的向量在规格中对应的列表。按 [`IsAt` 的定义](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests/programs/vec/vec/specs/Elements.antt#L12-L13)，在列表上查 `index` 应得到 `some(result.now)`，其中 `result.now` 是返回引用所指的值。实现直接用裸指针偏移取引用。[存储模型](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests/programs/vec/vec/specs/Buffer.antt#L28-L50)区分已初始化的元素和剩余容量。[手写的分离逻辑证明](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests/programs/vec/vec/proofs/Methods.antt#L187-L240)从前提取得下标界，证明地址可达，取出对应槽位的共享权限，再证明返回值满足后件。`unsafe` 内的操作也在证明范围内。

[Lym 的 `elementAt`](../../examples/safe-indexing/verified/access/Index.lym) 接收列表和自然数，直接返回 `A`。前提取名为 `valid`，供实现和证明共同使用。

```lym source=../../examples/safe-indexing/verified/access/Index.lym
public fun elementAt<A: Type u>(xs: List<A>, index: Nat): A #total
    #requires { valid: listInBounds(xs, index) }
    #ensures { listAtValue(xs, index, result) } by proof {
        @exact(listGetAt(xs, index, valid))
    }
= listGet(xs, index, valid)
```

假设列表为 `[10, 20]`，下标从 0 开始。若实现总取首项，访问位置 1 时下标仍合法，返回的 10 却违反两边的后件。把下标换成 2，则要先看调用规则。

| 调用位置 | 下标界如何建立 |
| --- | --- |
| [Rattle 的受验证调用](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md#contracts) | 调用方须证明 `requires`。子句本身不运行，缺少证明时无法通过验证。 |
| [Lym 的普通程序调用](../language-reference/10-contracts.md#前提何时检查) | `#requires` 优先复用证据。在允许处理或传播失败的 `.lym` 程序中，缺少证据时可执行绑定的 [`listIndexDecision`](../../prelude/lym/collections/ListIndex.lymx#L27-L34)。判定失败发生在进入函数体之前。 |
| Lym 的静态前提 `#requires static`，以及 `.lymx`、类型和证明中的调用 | 都需要编译期证据。[跨文件调用者](../../examples/safe-indexing/verified/flags/Flags.lym)把自己收到的下标前提用于 `elementAt`，[客户定理](../../examples/safe-indexing/verified/api/Proofs.lym)则直接使用 `readFlag` 的公开后件。 |

[Lean 4 的 `requires`](lean.md#函数契约) 则是应用规格定理时所需的前提。单独写下这个子句不会给普通调用插入检查。

<details>
<summary>复查同一段 Lym 调用在两种前提下的结果</summary>

按[快速上手](../getting-started.md#从源码安装)设置 `lymc` 和 `lym`。从仓库根目录复制原例中的一个文件到临时目录。

```sh
out=$(mktemp -d)
mkdir -p "$out/case/demo" "$out/case/verified/access"
cp examples/safe-indexing/verified/access/Index.lym "$out/case/verified/access/"
```

将下列客户保存为 `"$out/case/demo/Lookup.lym"`。

```lym
package demo

import lym.core.*
import lym.collections.*
import verified.access.elementAt

fun read(xs: List<Nat>, i: Nat): Nat #nothrow =
    try { elementAt(xs, i) } catch { case err: RuntimeException => 99 }

public fun main(): List<Nat> = [read([10, 20], 1), read([10, 20], 2)]
```

```sh
"$lymc" "$out/case/demo/Lookup.lym" --source-root "$out/case" --jar "$out/lookup.jar"
"$lym" "$out/lookup.jar"
```

输出为 `result: [20, 99]`。在临时副本 `"$out/case/verified/access/Index.lym"` 中仅将 `#requires` 改为 `#requires static`。再次检查时，`read` 中的调用缺少 `valid` 的静态证据。捕获异常不能满足这项义务。

```sh
"$lymc" check "$out/case/demo/Lookup.lym" --source-root "$out/case"
```

</details>

## 可变借用与共享对象

[Rattle 的借用规则](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md)允许多个读者共享借用，或由一个写者独占可变借用。同一个向量的 [`at_mut`](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests/programs/vec/vec/src/lib.rt#L76-L84) 返回 `&mut T`。`result.old` 是借出时的元素，`result.new` 是借用结束时调用者留下的值。后件 `self.new ≡ specs.set self.old index result.new` 把这次写回与整个向量联系起来。[借用的观察时点](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/REFERENCE.md#contracts) · [借出与写回证明](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests/programs/vec/vec/proofs/Methods.antt#L288-L300)

例如从 `[10, 20]` 借出位置 1，调用者先写 30，再写 40。`at_mut` 返回时调用者还没有执行这两次写入。借用结束时，向量的模型是 `[10, 40]`。这个后件也允许只写一次 40，无法据此推断写入次数。

Lym 的 [`setAndRead`](../../examples/verified-collections/array-list-client/src/app/Main.lym#L180-L195) 先保存 `val alias = xs`，经 `xs.set(i, x)` 写入，再经 `alias.get(i)` 读回。证明利用两个名字指向同一对象，以及两次调用对 [`at(i)` 的保证](../../examples/verified-collections/README.md#arraylist)。[错误后件](../../tests/installed-toolchain/collections/array-list/RejectedPosition.lym)声称写入 `i` 后任意位置 `j` 都是 `x`。在上面的例子里，写入位置 1 后，位置 0 仍是 10。

设计[作用域借出](../roadmap/value-reference-semantics.md#访问权限和资源生命周期)时，可以让回调在写入 30 后抛出，检查外层别名何时恢复读权限、处理器能读到什么。再让回调临时改写位置 0 并恢复，区分每一步的访问许可和最终内容。另见 [Lean 4 的两次追加](lean.md#两次追加)与 [Lym 异常后件](../language-reference/10-contracts.md#异常后置条件)。

## 终止、失败与回调

[Rattle 的 `Vec.push`](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests/programs/vec/vec/src/lib.rt#L40-L54) 带有 `#[total]`，同时会修改调用方的向量。把这项标记直接翻译为 Lym 的 `#total` 会额外要求纯性。

| 问题 | Rattle | Lym |
| --- | --- | --- |
| 只写后件能保证返回吗？ | `ensures` 在返回时成立。同步函数的 `#[total]` 还要求不 panic 且终止，假定线程不会饥饿，仍有资源限制。[契约条件](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/REFERENCE.md#contracts) | `#ensures` 约束正常出口。`#terminating #nothrow` 在前提满足后保证函数体正常返回，允许更新外部对象。`#total` 还要求 `#pure`。[函数效果](../language-reference/08-effects-purity-termination.md#函数效果速查) |
| 失败后调用方能继续吗？ | [panic](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/REFERENCE.md#a-panic-aborts) 终止进程，不展开栈。`panics_only_if` 限制何时允许 panic。 | 可以捕获语言级异常。`#ensures throws` 描述函数体异常退出时的状态，调用准备期间的失败另算。[异常来源](../language-reference/10-contracts.md#异常来自哪里) |
| 泛型代码的保证依赖谁？ | [`Vec.clone`](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests/programs/vec/vec/src/lib.rt#L87-L106) 用 `total_if` 将终止条件落实到各元素的 `clone`，并单列可能 panic 的条件。 | [程序回调](../language-reference/10-contracts.md#程序回调的读写和终止保证)可在函数类型中给出访问与终止保证。[契约多态](../roadmap/unified-contract-system.md#具名契约和契约多态)继续研究如何按实际回调组合这些条件。 |

[Lym 的原地转换](../../examples/verified-collections/README.md#原地转换与失败)给出了一个区分失败时点的例子。输入列表为 `[10, 20, 30, 40]`，计数从 0 开始。回调先递增计数，再决定返回新值还是抛出。第三次调用抛出后，[`recover`](../../examples/verified-collections/array-list-client/src/app/Main.lym#L1018-L1041) 看到的计数是 3，列表却只改了两项，成为 `[11, 21, 30, 40]`。设计高阶契约时，已调用次数和已写回的元素数需要分别表达。

## 程序与数学定义

[Rattle 的表达式编译器](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/exprc/src/lib.rt#L21-L37)要证明生成的文件运行时会打印解释器返回的文本。契约内[不能直接调用 Rattle 函数](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md#contracts)，所以作者在 AnTT 中另写了 [`twin.interpret`](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/exprc/specs/Twins.antt#L27-L33)。读这份证明可以从两条契约开始。

1. 解释器 `interpret` 要证明返回的字符串与 `twin.interpret` 一致，包括末尾的换行。
2. 编译器 `compile` 要证明生成的文件满足 [`Prints`](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/exprc/specs/Process.antt#L95-L109)。在约定的启动环境、写入成功等前提下，每次公平执行都向标准输出写出 `twin.interpret` 给出的文本，随后以状态 0 退出。

[两条证明](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/exprc/proofs/Compile.antt#L11-L18)通过同一个定义建立联系。只删掉解释器追加换行的操作，生成的文件仍可能满足第二条，第一条已失效。仅看编译器的后件就会漏掉这个差异。

[Lym 的 Horner 法](../../examples/math/src/horner/Horner.lym)展示了可以直接引用可执行定义的情形。`main` 运行的 `horner` 就是下面定理左边的函数。右边的 `sumOfTerms` 给出独立的按幂次求和规格。

```lym source=../../examples/math/src/horner/Horner.lym
public theorem hornerCorrect(coefficients: List<Nat>, x: Nat):
    horner(coefficients, x) == sumOfTerms(coefficients, x, 1) by proof {
    @rewrite(scale(coefficients, x, 1))
    @exact(eqSym(plus(horner(coefficients, x), 0), horner(coefficients, x),
        plusZeroRight(horner(coefficients, x))))
}
```

`#total` 让 `horner` 可用于命题，`#transparent` 允许证明展开定义。对系数 `[3, 2, 5, 1]` 和 `x = 4`，[程序](../../examples/math/README.md#运行示例)算出 155，定理则量化所有自然数系数列表和自然数输入。若改为边读文件边求值，还需说明读取顺序、已消费的输入和失败时的状态。对已有受检入口的普通程序，Lym 可通过 [`LinkedComputation`](../language-reference/10-contracts.md#107-为普通程序发布独立定理) 另行陈述定理。换成同签名的另一段程序时，原入口的证据不能直接沿用。

## 科学计算与误差

[Rattle 的光线追踪器](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/ray_tracer/README.md#the-top-level-theorems)要处理一种不连续的情形。射线擦过球面时，微小的舍入差异就能改变是否命中的判断。规格允许边界附近有多种合法结果。沿着某个像素追查，可以分清三个问题。

| 问题 | 证据和适用范围 |
| --- | --- |
| 浮点实现允许输出哪些图像？ | [直接实现](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/ray_tracer/plain/src/lib.rt#L36-L48)和使用 SIMD、分层包围盒及多线程的[快速实现](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/ray_tracer/fast/src/lib.rt#L44-L66)都保证结果属于 [`picture`](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/ray_tracer/optics/specs/Picture.antt#L40-L54) 描述的集合。采样方案不同，几何容差分别为 10⁻⁹ 和 3 × 10⁻⁵。两幅图不必逐字节相同。 |
| 集合中的像素对应什么估计量？ | [`PictureShowsEstimate`](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/ray_tracer/equation/specs/Bias.antt#L76-L88) 说明各通道的输出字节来自同一种估计过程。光线最多反弹 4 次，使用 16 位随机数，估计结果经过色调映射和量化。 |
| 哪个量收敛到物理模型？ | [`SpecConverges`](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/ray_tracer/equation/specs/Limit.antt#L19-L39) 在排中律、场景非退化和像素合法等条件下给出渲染方程的唯一像素值。反弹次数和随机数精度提高、容差趋零时，估计量对随机扰动的**期望**趋于该值。 |

快速实现的几何容差不能当作单张图像的像素误差上界。项目还给出了[相对截断方程的偏差界](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/ray_tracer/equation/specs/Bias.antt#L60-L74)。这个界依赖场景，作者只对[一个测试场景](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/ray_tracer/README.md#checking-the-specification)证明了界很小。[相关证明入口](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/ray_tracer/equation/proofs/Lib.antt#L32-L36)

### 把 Horner 法改成浮点计算

令 `a = 2⁵³`，系数为 `[a, 1, 1]`，在 `x = 1` 处求值。若将上面 `sumOfTerms` 的递归求和改为从低次到高次逐项累加，`(a + 1) + 1` 两次都恰好落在相邻可表示数的中点，按最近偶数舍入回到 `a`。Horner 法先算 `1 + 1`，得到的 `a + 2` 可以精确表示。两种写法在自然数上相等，按 [Lym 的 binary64 运算](../stdlib/numbers.md#binary64-值与比较)执行却得到不同结果。

<details>
<summary>复查两种加法顺序</summary>

将程序保存为 `Rounding.lym`，按[快速上手](../getting-started.md#从源码安装)设置工具路径。

```lym
import lym.core.*

public fun main(): Pair<Bool, Bool> #total {
    val a = float64FromNat(9007199254740992)
    val one = float64FromNat(1)
    return (((a + one) + one) == a, (a + (one + one)) == float64FromNat(9007199254740994))
}
```

```sh
out=$(mktemp -d)
"$lymc" Rounding.lym --jar "$out/round.jar"
"$lym" "$out/round.jar"
```

输出为 `result: (true, true)`。这里检验两项具体等式。

</details>

设计数值库时，可先决定客户依赖逐步舍入的确切结果，还是给定条件下的误差界。若承诺前者，改变结合顺序需要等价证据。若承诺后者，每个候选实现都要证明自己的界。对[按维度索引的矩阵](../roadmap/v0.1.1/math-library.md#向量矩阵和集合)也可用这一例检查点积的分组求和。维度匹配保证了哪些元素可以配对，浮点误差仍须单独分析。

## 数学库与证明工具

### 无序容器上的运算

[AnTT](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/README.md) 采用直谓的笛卡尔立方类型论（predicative Cartesian cubical type theory），支持高阶归纳类型和具有计算内容的 univalence。它的 [`Bag` 例子](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/README.md#example)除了空袋和添加元素，还给出交换相邻元素的路径 `swap`。定义求和时也要说明它沿这条路径如何计算，关键等式是 `x + (y + s) = y + (x + s)`。原例省略了集合截断，不能直接把它等同于通常的有限多重集。

Lym 的[核心演算 LCC](../language-reference/15-lcc-core-calculus.md#155-等式类型) 将等式置于 `Prop` 中。[多重集用例](../../tests/fixtures/language/packages/fixture/quotient/Multiset.lymx)对列表按相邻交换取商。`card` 经 `quotLift` 定义，须先证明长度在交换下不变。此后 `cardOfList` 可用 `refl`，而 `swapAdjacent` 用到显式导入的 `quotSound`。[独立复核记录](../roadmap/v0.1.1/acceptance.md#多重集的商归约与公理依赖)区分了这两条定理的实际公理依赖。

两种设计都可以试着定义“取首项”。交换 `[1, 2]` 的两个元素会改变结果，因此无法给出所需的相容性证明。

[AnTT 的 Mathlib 移植项目](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib/README.md)报告已翻译并检查超过 23 万条定理，另列[译文与原命题的差异](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib/TRUST.md)。在目标系统中检查证明，只能确认译后命题在所列假设下成立。

### 证明搜索与增量检查

- **人和 Agent 怎样检查证明目标？** [Rattle 的证明生成器](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md#proofs)把函数的剩余义务组织成记录，字段对应各个目标，`known` 提供该处可用的事实。AnTT 的 `rw`、`simp` 等策略根据期望类型和上下文构造项，没有可变的目标状态。对照 [Lym 的目标查询](../language-reference/19-diagnostics-trust-build.md#查询声明与证明目标)和[策略分支恢复](../language-reference/11-proof-language.md#保存和恢复分支)时，可在 `elementAt` 的证明处分别查看局部前提 `valid` 和目标 `listAtValue`。先试 `@exact(valid)`，再用原例中的 `listGetAt`。前者只证明下标合法，后者才给出了返回值的性质。
- **哪些改动使证明失效？** [AnTT 的声明级缓存](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/README.md)记录检查时是否展开了被调定义。Rattle 的[增量开发入口](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md#setting-up-a-crate)可只重查部分函数，完整验证仍需常规构建。对照 [Lym 现有的模块复用](../implementation/compiler-sessions.md#会话边界)和[增量检查设计](../roadmap/module-interfaces.md#增量检查与独立链接)时，可让两个客户分别依赖 `hornerCorrect` 和 `horner` 的展开方程。改写函数体并重新证明原定理后，核对两个客户各自读取了什么、哪些证据可重用，以及链接到哪份实现。

## 编译与独立复核

[Rattle 的后端定理](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/refinement/README.md)和 [Lym 的编译转换核验](../implementation/architecture.md#编译转换核验)都涉及名为 MIR 的中间表示。比较时须先找出规格在哪一层成立，再看谁来核对下一步。

| 要核对的边界 | Rattle 与 AnTT | Lym |
| --- | --- | --- |
| 源码与命题 | 函数契约产生关于 MIR 的义务。借用检查器和证明生成器的输出交给 AnTT 检查。源码到 MIR 的翻译和契约解读仍在[信任范围](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md#what-is-trusted)内。 | [LymKernel](../implementation/architecture.md#可信核心) 检查核心项、声明和证明。外部复核时另行固定[要验证的命题](../../tools/README.md#独立复核普通定理)和[实际工作体](../../tools/README.md#复核公开计算入口)。 |
| 程序与目标代码 | [`IsCompiledFrom`](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/refinement/linux/specs/Executable.antt#L369-L384) 将文件与程序、入口和运行配置联系起来。对无外部代码且满足安全条件的 MIR，在 x86-64 Linux 模型和环境假设下，将可执行文件的公平执行对应到 MIR 允许的行为。定理允许任意调用处栈溢出等情况。[限制](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/refinement/README.md#limits) | 独立检查候选 MIR 和 JVM IR 的操作数、目标、布局及控制边。部分图转换的行为保持仍靠实现与回归。生成 Kotlin 源码、K2 编译和 JVM 执行仍有实现假设。 |
| 外部代码 | [调用外部函数](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md#what-is-missing)时将其契约作为公理，后端定理不覆盖含外部代码的可执行文件。 | [原生绑定](../implementation/native-execution.md#目标公理集)显式记录宿主等价假设，固定参考定义、宿主入口和工件摘要。确认了绑定身份后，仍须信任声明的等价关系。 |

**证明检查器。** [AnTT 的信任说明](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/README.md#trusted-base)区分日常使用的快速内核和可重查核心项的第二个内核。独立复核时还要查看定型后的命题、启用的原生扩展和公理。上游对第二个内核的规则给出了一致性论证，适用范围限于无公理的定义，证明本身尚未公开。

**编译器自举。** [Rattle 的自举](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#bootstrapping)由 AnTT 运行初始编译器，再由 Rattle 编译器重建自己，最后两次 O3 构建要求字节一致。实际使用的 `rattle` 二进制静态链接 AnTT 和 musl，构建时跳过了证明检查。项目另有[用 AnTT 重查证明并编译已证明 MIR 的流程](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/bootstrap/recheck/README.md)。对照 [Lym 的工具链自举方向](../roadmap/long-term.md#数学语义与证明自动化)时，可分别记录构建能否复现、独立检查器接受了什么定理、实际部署产物与该定理如何对应。

**泛型与特化。** [Rattle 的泛型函数](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md#monomorphization-is-optional)对满足约束的类型统一验证，通用代码可以在运行时接收类型大小和方法，编译器也可以特化。对照 [Lym 的 JVM 布局特化设计](../roadmap/compiler-refactoring.md#jvm-布局特化)时，让专用入口写数组、通用入口经旧别名读回，再交换两个入口。只检查返回值可能漏掉复制整个数组导致的别名失效。

## 后续设计可对照的问题

[Rattle 列出的开放问题](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md#open-questions)中，以下三项可以结合 Lym 的用例讨论。

- **效果组合。** [Rattle 的系统调用子句](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/REFERENCE.md#each-clause)可以在每次调用后约束日志。对照 [Lym 的执行前缀](../roadmap/unified-contract-system.md#入口出口和执行前缀)，让回调写入后一直运行，检查哪些性质在没有正常出口时依然成立。
- **逐步采用验证。** [Rattle 的 Rust 方言](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md#starting-without-proofs)可从没有手写契约的程序开始验证安全性，跳过证明的构建则没有这项保证。对同一个查询函数，可依次检查能否安全执行、能否排除失败、能否证明返回指定位置的值。
- **跨语言复用。** 上游把在 JVM 等生态中逐步采用 Rattle 列为问题，当前目标为 x86-64 Linux。对照 [Lym 的独立库客户](../../examples/verified-collections/README.md#复用已编译的客户)，分别更换提供方的私有实现、公开契约和[宿主绑定](../implementation/native-execution.md)，检查哪些变化要求重新证明、重新链接或重新确认假设。
