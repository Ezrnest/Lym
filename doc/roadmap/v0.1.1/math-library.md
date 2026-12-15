# 数学结构、实例与数学库验收

v0.1.1 要解决两类常见问题。环中的两条加法父路径应给出同一份运算和规律。自然数上的加法和乘法则应允许调用者分别选用。前者由结构声明和构造检查保证，后者由实参和词法作用域决定。下面区分已迁移的结构与后续设计。

## 现有能力

- 普通 `interface` 已定型为依赖记录。可以声明多个具名父记录、普通 `val`、`context val` 和依赖前序字段的规律。继承成员可直接按名字访问。单个未命名的父记录用 `.super` 读取，具名父记录用角色名读取。[声明父记录](../../../src/frontend/src/main/kotlin/lymc/elab/InterfaceRecordElaboration.kt)时写出所依赖的前序角色。[具名构造](../../language-reference/07-expressions-statements.md#具名实参与类型推断)时可以从预期类型推断载体及依赖索引。[语言参考](../../language-reference/13-formal-declarations.md#继承成员与父记录) · [Prelude 实例](../../../prelude/lym/program/iteration/Iterable.lymx)
- [幺半群](../../../tests/installed-toolchain/formalization/provider/algebra/Monoid.lymx)已用 `Semigroup` 父记录、单位元和实际运算的单位律定义 `Monoid`。[客户](../../../tests/installed-toolchain/formalization/client/customer/Fold.lymx)在同一词法层显式选择两个实例，折叠 `[2,3]` 分别得到 `5` 和 `6`。省略实参应报告歧义。v0.1.0 在父记录和 `context val` 上的旧报错仅说明当时的限制。
- 当前 `context` 查找从显式实参、接收者和期望结果确定所需类型，随后按词法层选择。普通类的父视图有受检转换。接口已支持父投影查找、显式启用的函数和[输出参数](#由输入选择字典)。 [词法查找](../../language-reference/13-formal-declarations.md#1381-context-参数) · [受控转换](../../language-reference/16-elaboration.md#1621-隐式参数与受控转换)

## 标准库迁移与代数结构

独立仓库 LymStdlib 在本地 `v0.1.1` 分支开始正式迁移。提交 `a9492fc` 的 `tools/stdlib.py` 选入原库 208 份源码中的 40 份及新增的 20 份。幺半群、群、半环、环、域均允许 `Type u` 载体。半环用两个具名父接口区分加法和乘法，并提供两侧单位律和零吸收律。群同态、子群与核复用实际群实例。二元域约定零的逆为零，乘法消去要求非零证据。

可判定线序给出格，自然数整除偏序的下确界是最大公因数。以零为最大元构造交换幺半群后，列表折叠满足共同整除的双向刻画。整数交换环的乘法结合律和分配律化为自然数恒等式，使用库内的多项式策略生成证明。跨包客户可直接在含 `withContext` 的目标上调用该策略。[本地验收记录](acceptance.md#首批标准库源码)

### 值字段、运算与定律

LymStdlib `bbb214f` 把加、减、乘、除、余数与取负的符号直接写在[接口方法](interface-members.md)上。`Semiring.addZero` 由 `addComm` 和 `zeroAdd` 证明。构造半环时少交一条证明，构造加法幺半群时仍可直接传递 `s.addZero`。`Ring.subtraction` 与 `Field.division` 用 `instance val` 声明。反射比较仍由带证明的顶层函数提供。[发布与运行记录](acceptance.md#接口运算符和派生成员)

LymStdlib `32fabe0` 用 `LE` 和 `LT` 替换 `Ord`。预序派生严格比较，`DecidableOrder` 在可执行线序中只要求实现 `decideLe`。`Semiring` 用乘法幺半群提供自然数次幂，可用独立的 `Pow<A, B, out R>` 定义其他指数类型。[幂运算、序关系与跨库记号](acceptance.md#幂运算序关系与跨库记号)

在 LymStdlib 中，`Semiring` 的 `zero`、`one` 与 `Monoid` 的 `identity` 是普通 `val`。只有需要为后续成员提供词法候选的值才写 `context val`。带操作数的运算用 `fun`，规律用 `theorem`。域的两条无参规律写作 `theorem nontrivial: Not<one == zero>` 和 `theorem invZero: inv(zero) == zero`，所用的值都来自继承的同一个半环。

`NatSemiring` 按字段名给出运算、常量与定律。`NatAddition` 和 `NatMultiplication` 分别由 `semiringAddition(NatSemiring)` 与 `semiringProduct(NatSemiring)` 派生。两者具有相同的 `Monoid<Nat>` 类型，一起启用时调用者仍须选定其中之一。

### 泛型数字与代数分层

[泛型数字与词法派生](literal-instances.md)由语言的 [`OfNat<A, n>`](../../../prelude/lym/core/OfNat.lymx) 和定义方的 [`public instance fun`](../../language-reference/13-formal-declarations.md#实例构造函数) 共同提供。LymStdlib `e5967b5` 在 `lym.math.algebra` 中给出了半环到数字、环到减法及域到除法的构造。调用者可直接写出下列函数。

```lym
import lym.math.algebra.*

universe u

public fun affine<A: Type u>(context s: Semiring<A>, x: A): A #transparent = 2 * x + 1
```

- 由运算字典确定两个数字的目标类型 `A`。派生的 `s.ofNat(2)` 使用 `s.fromNat(2)` 构造结果。两遍尾递归先折半收集各位，再共享中间值做倍加。一般的 `n: Nat` 可用 `s.fromNat(n)` 显式映射，也可在局部启用 [`Coercion<Nat, A>`](../../language-reference/16-elaboration.md#1621-隐式参数与受控转换)。
- `Zero<A>`、`One<A>` 分别是 `OfNat<A, 0>` 和 `OfNat<A, 1>` 的别名。只需取零或一的函数可使用这些约束。半环保留原来的两个普通字段，从它派生的零和一分别与 `s.zero`、`s.one` 定义相等。
- `1 == 0` 缺少载体信息，仍按 `Int` 解释。域的非平凡性使用 `Not<one == zero>`。同一载体可以有多种不同结构，客户用内层 `withContext` 选择其中一个，不能用输出类型消除同层歧义。
- `@ring` 核对数字与所选半环的解释是否定义相等，每个单项式只存一个自然数系数。加法合并同类项，乘法直接相乘系数。[大数计算和证明](literal-instances.md#计算和证明)

### 向量、矩阵和集合

`Vec<A, n>` 的长度是自然数索引，`Matrix<A, r, c>` 保存 `Vec<Vec<A, c>, r>`。行数、列数是矩阵的统一参数。即使没有行，列数仍由类型确定。非空向量的首项、尾部和末项使用 `Nat.Succ(n)` 约束，实参类型写成 `Vec<A, 3>` 时[可以推断出前驱](../../language-reference/16-elaboration.md#162-类型与调用)。两个抽象长度由不同参数给出时，调用 `vecReindex` 仍须传递对应方向的等式证据。[运行时的等式搬运](../../language-reference/18-erasure-semantics.md)

`lym.math.linear` 在任意半环上定义点积和矩阵乘向量。点积按行中元素在左的次序相乘，空行的点积是零。矩阵与向量共用同一个列数参数。客户可按需启用 `matrixVecMul`。

```lym
import lym.collections.matrix.*
import lym.collections.vector.*
import lym.math.algebra.*
import lym.math.linear.*

universe u

public fun applyMatrix<A: Type u, r: Nat, c: Nat>(context s: Semiring<A>, m: Matrix<A, r, c>, x: Vec<A, c>):
    Vec<A, r> #transparent =
    withContext(instance matrixVecMul) { m * x }
```

`Map<K, V>` 用可判定相等比较键。将布尔比较转换成这种判定时，调用者提供比较结果与键相等双向等价的定理。已证明插入后查找该键返回新值，其他键的查找结果保持不变。`Set<K>` 以 `Map<K, Unit>` 实现，插入次序可以不同。[外延有限集](#有限集与判定)另用商构造，具有不同的相等关系。

### 线性代数与范畴

`Fin<n>` 给出合法坐标。向量和矩阵都有按坐标的外延定理。已证明转置交换两个坐标、两次转置还原原矩阵。矩阵乘法 `matMul(s, c, m, n)` 对任意半环成立，`c` 是右矩阵的列数。内维为零时无法从空的右矩阵读出这个值，显式参数使构造结果仍有正确的宽度。乘积作用在列向量上等于依次作用。把单位矩阵的各行作为输入向量，可以反过来从作用相等推出矩阵相等，进而证明矩阵乘法的单位律与结合律。方阵继承系数的半环或环结构，`2` 表示两倍单位矩阵。二元域已有一对二阶方阵不交换的具体证明。

`Semimodule<R, V, s>` 以实际半环为索引。标量在左，标量和向量允许不同的层级。在环和域上分别得到模与向量空间。线性映射保持加法和数乘，保持零与负元可以导出。向量和矩阵有逐项的半模结构。矩阵乘向量保持左数乘的证明要求标量可交换。子模上的运算复用环境空间的运算，成员证据在运行时擦除。线性映射的核是子模，映射限制到核上恒为零。

`Category` 分别给出对象和态射层级。矩阵范畴以自然数为对象，`x` 到 `y` 的态射为 `Matrix<A, y, x>`。在交换半环上，转置将矩阵乘积的因子次序反转，给出到对偶范畴的函子。函子、自然变换及其复合不要求额外公理。构造函子范畴时显式提供从逐点相等到分量函数相等的证据。[独立客户和信任摘要](acceptance.md#线性代数范畴与有限集)

### 迁移前的基线和独立用例

原库 `a98184f` 的 `Semiring<A: Type>` 将载体固定在 `Type 0`。它声明了加法、乘法、零、一、两种结合律、加法交换律和左右分配律。要支撑泛型多项式正规化，标准库还须把载体推广到 `A : Type u`，给出加法单位律、乘法单位律及零对乘法的左右吸收律。交换半环再提供乘法交换律。各规律可以复用共享父结构，证明须针对本结构的实际运算。 [现有 Semiring 声明](https://github.com/Ezrnest/LymStdlib/blob/a98184ff181a3f157ff8692ccc44f86a53c7a83b/stdlib/lym/math/algebra/Semiring.lymx) · [mathlib 的半环层级](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Ring/Defs.html)

[代数提供方](../../../tests/installed-toolchain/polynomial/algebra/Ring.lymx)已在 `A : Type u` 上给出上述规律。半环的加法幺半群是具名父记录 `addition`，乘法幺半群存放在普通字段 `multiplication` 中。只有 `CommSemiring` 要求乘法交换。定理 `squareSum` 先用右分配律，再用两次左分配律，最后交换一个交叉项的因子。[独立客户](../../../tests/installed-toolchain/polynomial/client/Ring.lymx)用 Prelude 的自然数定理构造实例，复用该定理证明平方展开，并用 `refl` 核对 `(2 + 3)² = 25`。这一用例独立于标准库迁移，可单独回归。

[多项式](../../../tests/installed-toolchain/polynomial/algebra/Polynomial.lymx)用乘积的列表表示和，每个因子保留编号和原值。零是空和，一是只含空积的和。乘法递归分配到两边的每一项，两层排序复用[插入引理](../../../tests/installed-toolchain/polynomial/algebra/SortedFold.lymx)。任意比较函数都保持交换幺半群中的折叠结果。比较函数决定能否得到相同的表示，不影响求值等式的有效性。

[正确性证明](../../../tests/installed-toolchain/polynomial/algebra/Certificates.lymx)在 `Normal<A, s>` 中一起保存原值、正规形及其求值等式。`normalizedAdd` 和 `normalizedMul` 组合左右两份证明，`agree` 再用正规形之间的等式导出原目标。[客户](../../../tests/installed-toolchain/polynomial/client/Checked.lymx)直接组合这些定理核对抽象平方展开式，作为自动策略的独立对照。

## 共享父接口

[跨包回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/SharedParentProjectionTest.kt)使用两个具名父记录。`Ring<A>` 的 `semiring` 保存半环，`additive` 的类型 `Inverses<A, semiring.addition>` 将取负和两条逆元律绑定到半环的实际加法。`asSemiring(r).addition` 和 `asAddGroup(r).super` 都归约为 `r.semiring.addition`。移走提供方源码后，客户在抽象环上用 `refl` 验证两条路径，沿加法群路径复用单位律，并结合分配律、逆元律和零吸收律证明 `x * y + x * (-y) = 0`。

[独立复核](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)再移走客户源码及库。`client.multiplyInverse` 单凭客户附件通过完整复核。`client.reuse` 先报告缺少 `algebra.unitLaw`，补入对应发布的证明后通过，两者均不依赖额外公理。

构造反例覆盖把加法逆元律用于乘法、缺少单位律或任一零吸收律、左右零吸收律调换、遗漏乘法交换律和用加法交换律代替它。客户也不能用 `refl` 合并两个运算，同时启用它们时须显式选择。两个同类型的父角色可以分别保存加法和乘法。共享由声明中对前序父记录的引用指定。

[独立客户](../../../tests/installed-toolchain/polynomial/client/Ring.lymx)用 `inverseLaws(g)` 取出以 `g.super` 为参数的逆元结构。构造时必须与 `s.addition` 定义相等，否则报告 `Ring.semiring.addition.op` 与 `Ring.additive.base.op` 冲突。另一个用例中运算相同、零元不同，定位到 `zero`。两条共享投影用 `refl` 闭合。整环拆出再构造的 `roundTrip` 分别消去环和逆元结构后用 `refl` 收尾。这里采用显式依赖的布局，以下是验收要求。

1. 结构声明标出共享的父角色。可以只存一份加法幺半群，让两条路径的其余字段依赖这份值，再由受检投影构造两个父视图。另一种布局也须给出同样的公开归约。后续规律引用这些实际投影。
2. 若构造者分别给出两个父结构，在构造处比较共享部分。不同加法或零元须报冲突，列出两条路径和首个不一致字段。仅附上一条命题等式，不能让两个独立的投影自动定义相等。
3. 客户只导入公开接口，核对抽象路径、复用幺半群定理并重放证明。若移去必要的公开方程后只能对具体构造值使用 `refl`，这一设计尚未达标。
4. 同型字段只有在声明指定时共享。半环的加法和乘法各自保留角色，即使两者的载体与字典类型相同。构造冲突与调用时有多个等优候选须在不同位置报告。

## 自动父投影

[环客户](../../../tests/installed-toolchain/polynomial/client/Ring.lymx)只写 `withContext(r) { withUnit(x) }` 即可取得 `r.semiring.addition`。实际应用与从加法群显式取得的应用由 `refl` 闭合。此前的安装版验收移走两端源码和完整库后，`client.inheritedParent` 单凭 81,094 字节的附件通过完整复核，无待证定理和公理。这次代数项目的八份附件及策略检查共用时 44.61 秒。

[父投影回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ContextParentTest.kt)核对逐段导入、别名、依赖于首个父值的第二个角色、不同长度的等优路径以及查找的深度限制。把父角色改写成同名同型的普通字段后，恢复旧缓存也会报告缺少字典。重算摘要不能让普通函数、未确定类型的字段或不连续的父字段通过接口检查。[字典查找的声明依赖](acceptance.md#字典查找的声明依赖)比较自动选择和显式选择在换库后的定型与回放。

[JVM 回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmScopedInstanceTest.kt)让取字典的表达式从计数器读 `n` 并递增一次。纯函数、带状态的调用和构造函数的前提都沿同一条两级父路径使用原值。输入 7 和 0 时，返回值与最后的计数分别为 `(7, 22)` 和 `(0, 1)`。

## 从词法上下文构造实例

[实例查找](../../../src/frontend/src/main/kotlin/lymc/elab/InstanceSearch.kt)支持定义方的自动规则，也支持 `withContext(instance f)`。后一种规则为本层显式启用的纯全函数，结果记录的输入决定泛型和层级，前提为普通记录上下文参数。函数的前置条件和结果对前提值的依赖都不在这一范围。[语言参考](../../language-reference/13-formal-declarations.md#1385-字典实参的解析)

[跨包回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ScopedInstanceTest.kt)把抽象环存在普通字段里，从该字段沿两条规则链构造加法字典。客户只写 `withUnit(x)`，证明用另一条路径取得的单位律。换成乘法规则后，调用处列出两条冲突路径。另在同一会话中修改透明投影，把原来定义相等的两个候选改成不同值，歧义诊断与干净重建一致。取消启用或恢复原投影后重新通过。

[JVM 回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmScopedInstanceTest.kt)先从可变计数器读取并递增一次。两个构造前提都使用已保存的值，一个保留它，一个取其后继。纯调用与带效果调用分别使用这两部分，输入 `7` 和 `0` 时得到 `(14, 16)` 和 `(0, 2)`。临时绑定经程序对应检查和擦除核验。

## 由输入选择字典

[输出参数回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/OutputParameterTest.kt)单独发布 `Reader<C, out A>` 和 `fetch`，移走源码。客户只导入函数及其候选，省略局部变量的类型，按容器类型得到元素类型和层级。同层两个候选分别返回 `Nat` 与 `Bool` 时，预期结果或写全泛型都不能替调用者消歧。显式字典可选定其中一个。内层唯一候选与要求不符时，诊断同时列出提供的类型和要求的类型。

输出位置还覆盖类型别名、非末尾的类型和自然数索引，索引可以决定另一个字典。输入依赖未选定的输出会使声明失败。用只改 `out` 标记的提供方检查客户缓存，失败结果与冷查相同。发布接口也拒绝越界位置和标给普通函数的输出信息。 [语言规则](../../language-reference/13-formal-declarations.md#接口的输出参数)

[JVM 回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmScopedInstanceTest.kt)从同一个本地字典调用纯函数、带状态的函数和字典方法，三次输入都从同一个计数器读值并递增。输入 7 和 0 时，返回三个结果与最终计数 `(8, (9, (10, 10)))` 和 `(1, (2, (3, 3)))`。另有带状态的调用先写依赖字典，再写提供其输入的字典，仍可推断结果类型。

[运算符的上下文参数](../../language-reference/13-formal-declarations.md#运算符的上下文参数)已覆盖泛型前缀和中缀调用。客户从薄接口得到 `Add<A, B, out R>`，在任意三个数据层级用 `refl` 核对中缀调用和实际字典的投影。用另一个形参替换比较运算的任一操作数会使反射契约失败。[JVM 回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmScopedInstanceTest.kt)把字典放在两个带状态的操作数之间，返回值由字典推断。计数器从 7 开始时得到 `((7, 8), 9)`。

词法查找按以下次序进行。构造规则由调用方显式启用，前提和结果都是普通类型。最终选中的值作为显式核心实参进入类型检查。

| 步骤 | 决策 | 失败边界 |
| --- | --- | --- |
| 1. 确定输入 | 显式实参优先，按形参顺序代入已知值。省略时先从普通实参和预期类型确定查找输入 | 显式实参错误就地报错。输入尚未确定时延迟，最终仍不确定则要求标注 |
| 2. 选择词法层 | 从内向外。每层先查类型定义相等的值，再查允许的父投影或父视图，最后查本层启用且前提可满足的构造规则 | 只有当前层确定无解才能继续外层。内层可用的父投影优先于外层直接值 |
| 3. 比较同级候选 | 在同一层、同一优先级核对所有适用结果。定义相等的字典合并，保留其来源路径 | 定义不等时报歧义，列出候选和产生路径。声明顺序不能替用户选定运算 |
| 4. 回填输出 | 例如容器类型决定成员类型。先由输入选定字典，再把成员类型代入剩余实参、依赖字段和结果 | 输出与调用约束冲突时显示两端类型。不能依靠预期输出绕过输入歧义 |

对规则前提递归查找时，记录实际目标、已确定输入和启用环境。重复的活动目标报告循环，搜索耗尽报告预算和未解决的前提。两者都不能作为“本层无候选”的依据。试探失败撤回本次解和证据，保留已读依赖。缺少前提、循环和耗尽各用一条相近的拒绝例检验。

增量检查记录查过的词法层与规则集合、匹配和被排除的候选、空查询、已读透明方程和最终声明身份。新加入一个等优候选须使先前唯一的选择重新检查，删除某个前提须能使原选择失效。改动未启用的规则应保持选择不变。将每次增量诊断与干净重建对照。 [声明级依赖路线](../compiler-refactoring.md#声明级引导和依赖)

## 子群、同态与转换

[跨包回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/SubgroupInterfaceTest.kt)依次发布代数、[子群](../../../tests/installed-toolchain/structures/subgroup/Subgroup.lymx)和[同态](../../../tests/installed-toolchain/structures/hom/Hom.lymx)，每次发布后都移走该包源码。`Subgroup<A, g, H>` 保存零元归属、加法封闭和取负封闭三条证明。派生加法群的元素是 `Subtype<A, H>`。其规律通过 `memberExt` 从底层等式得到。

[客户](../../../tests/installed-toolchain/structures/client/Subgroup.lymx)在 `withContext(g, c, instance subgroupGroup)` 内调用 `cancel(x)`。第一个前提选择原群 `g`，第二个前提须提供这个群、这个谓词的封闭性。只有别的群或谓词时报告缺少前提。原群歧义时，即使只有一个候选有相应的封闭性证明，也要在调用处列出两个候选。交换声明顺序或添加外层字典均不消除歧义。

同态的定义域和值域可以处在不同层级。客户在局部启用三项单步转换，先写 `val member: c = x`，再写 `f(member)`。前者使用子群的载体，后者分别把同态视为函数、把成员投影到底层元素。删除任一转换均在相应位置拒绝。客户用包含同态和限制同态证明加法与零元规律。

[独立审计](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ProofAuditTest.kt)移走两端源码和三个库后，`client.cancelInside` 需要 `subgroup.memberExt`。`client.imageAdd` 先报告缺 `hom.mapSubAdd`，补入后才出现 `subgroup.memberExt`。只提交第二份附件会被拒为无关证明。两份一起提交时，任一顺序均通过完整复核，无额外公理。[安装版复核](acceptance.md#代数层级子群与多项式策略)另在独立进程中核对两条链。

## 有限集与判定

LymStdlib `5575b2a` 在 `lym.collections.multiset` 中将列表按相邻交换取商。定义 `ofList`、`card` 和 `has` 时分别使用商构造、长度不变性和可判定命题的双向蕴含，无需公理。`SwapQuotient<A>` 提供交换产生等值代表元的证明。由此可将拼接提升为加法，构造交换幺半群 `multisetMonoid`，并用 `cardHom` 复用幺半群同态的定理。

`lym.collections.finset.Finset<A>` 要求每个代表列表无重复。该类型不包含比较器或任何外延性假设。将成员与无重复命题提升到商时用 `PropositionExtensionality` 将等价变为相等。插入复用 `DecidableEq<A>`，已证明成员关系、重复插入不变、新元素使基数增加一和两次插入的交换律。[客户的实际假设](acceptance.md#线性代数范畴与有限集)与下述独立验收项目分别核对。

[有限集](../../../tests/installed-toolchain/finite/finite/Predicates.lymx)由按排列取商的多重集和无重复证明组成。[外延性](../../../tests/installed-toolchain/finite/finite/Extensionality.lymx)只要求两个方向的成员包含。将等元素移到表头的存在性用于命题内的归纳，运行代码无从提取代表列表。

[插入算法](../../../tests/installed-toolchain/finite/finite/Insert.lymx)额外要求 `Equality<A> = (x: A, y: A) -> Decidable<x == y>`。先在列表上遇到相等即返回。用成员命题的相容性证明两次判定的布尔结果相等，再把布尔值提升到商。由商归纳得到 `hasIff`，恢复依赖于成员命题的判定。插入已有元素直接返回原集合。只有在得到不属于原集合的证据后，才在头部添加一个元素。

[客户](../../../tests/installed-toolchain/finite/client/Insert.lymx)用成员定理和外延性证明插入次序可以交换，另核对新元素和已有元素各自的基数定理。[安装版验收](acceptance.md#多重集与有限集)把这些普遍结论与两个具体列表上得到的检查和执行结果分开记录。

## 正反例验收

| 样本 | 应通过的组合用例 | 应有明确诊断的例子 |
| --- | --- | --- |
| 幺半群与环层级 | 加法和乘法幺半群都能传给同一折叠。独立客户从环的两条加法父路径直接复用幺半群定理。在 `A : Type u` 的交换半环和具体实例上使用同一多项式策略 | 构造违反共享约定的父结构、提交另一运算的规律、缺少单位律或零吸收律、跨包引用私有投影。只给一般半环时不能证明任意两个元素乘法可交换 |
| `Subgroup`、`GroupHom` | 成员证据形成 `x: H`。同态作用于成员并保持单位元和运算。通过 `H` 构造派生 `Group` 并复用群定理 | 把 `H` 的成员当作另一个子群的成员、漏掉原群实例或封闭性条件、两个等优规则构造不同字典 |
| 多重集与有限集 | 用列表按排列取商，验证 `card` 的代表元归约和二元提升。有限集由多重集及其无重复证明组成。证明两个有限集的成员逐点等价可推出集合相等。给出元素相等的判定后计算插入并证明插入后的成员定理 | 提升区分排列的取首元素函数、以有重复的多重集构造有限集、把经典选择当作可执行的判定、缺少所需导入时引用商等式公理 |
| 范畴、函子与自然变换 | 分别量化两端范畴的对象和态射层级。定义恒等函子、函子复合及其规律，以从 `C` 到 `D` 的函子为对象、自然变换为态射构造函子范畴。客户可按对象取分量并复合 | 复合的中间对象或函子不匹配、缺失自然性证据、以固定的小宇宙实例替代应当通用的声明 |

[两包六种导入范围](acceptance.md#导入范围与实例查找)已用同一调用核对父投影、构造函数尝试和候选合并，并分别记录首次检查、会话复查和独立进程恢复的成本。
对照[发行与性能证据](acceptance.md#发行与性能证据)归档结果。
