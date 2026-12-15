# 固定索引的返回族与分支可达性

[等高二叉树](../../tests/installed-toolchain/indexed/balanced/Tree.lymx)的叶子高度为 `Zero`。两棵高度同为 `k` 的树合成一个高度为 `Succ(k)` 的分叉。[客户](../../tests/installed-toolchain/indexed/client/Mirror.lymx)的 `innerLeft` 接收高度为 `Succ(Succ(n))` 的树，只写分叉分支，取出高度为 `Succ(n)` 的左子树。前端需要同时解释返回类型为何随分支变化，以及为何可以省去叶子。

## 从预期类型得到返回族

没有显式 `motive`、已有预期类型并且需要排除分支时，[匹配消去](../../src/frontend/src/main/kotlin/lymc/elab/LogicElimination.kt)可以给返回族加上索引等式。以固定高度 `h` 为例，先构造下面的类型，再把原树与高度的自反证据交给消去器。

```text
(i : Nat) -> (t : Tree<A, i>) -> (e : i == h) -> R(i, t)
```

[返回族构造](../../src/frontend/src/main/kotlin/lymc/elab/FixedIndexResult.kt)用索引载体的消去器定义 `R`。当 `h = Succ(Succ(n))` 时，后继分支把原树、完整的 `h`、外层构造器字段 `Succ(n)` 分别替换为 `t`、`Succ(k)`、`k`。于是 `innerLeft` 的返回类型在这个分支为 `Tree<A, k>`。在零分支保留原预期类型。内核分别检查各分支，还检查用原高度和原树实例化的结果能否与预期类型转换。

[结构替换](../../src/kernel/src/main/kotlin/lymc/core/CoreOps.kt)在一次遍历中先匹配外层项。若字段同时包含 `n` 与 `Succ(n)`，独立出现的 `n` 和整个 `Succ(n)` 可各自对应一个字段。新增绑定下按深度提升，不进入已插入的项。若两个字段在原索引中写成同一个项，不任选一个字段替换，仍可使用完整索引。匹配 `pair(n,n)` 没有赋予一般分支的两个变量定义相等的性质。

## 多个索引

[带行列的标记](../../tests/installed-toolchain/indexed/grid/Mark.lymx)有原点、两条坐标轴和内部四种构造器。[客户](../../tests/installed-toolchain/indexed/client/Grid.lymx)分别使用独立变量、固定后继和重复变量做索引。

| 已知的行和列 | 新的等式前提 | 仍需检查 |
| --- | --- | --- |
| `Succ(Succ(r)), Succ(c)` | 行等于 `Succ(Succ(r))`，列等于 `Succ(c)` | 内部 |
| `Succ(r), c` | 行等于 `Succ(r)` | 纵轴、内部 |
| `n, n` | 列等于行 | 原点、内部 |
| `r, c` | 无 | 四个分支 |

重复变量约束的是两个索引位置，区别于同一构造器内部恰好相同的两个实参。

先在返回类型中同时替换完整索引和被匹配值。若返回类型还单独使用某个构造器字段，优先把相应索引的消去器加入返回族。每层消去器返回剩余的索引参数、被匹配值及其结果类型。仅在匹配的分支继续分解下一维。进入最后一个分支时，从被匹配值的实际类型取得全部索引，按字段位置替换，防止把不同维度的同类型字段互换。每个候选都须通过类型检查和原实参的转换检查。

若按字段计算和直接替换都不成立，还会保留可见的固定构造器，包括没有字段的构造器。例如从 `x : Token<Flag.high>` 证明 `x == Token.on` 时，给任意索引 `i` 直接使用右端会要求 `Token.on : Token<i>`。在索引的 `high` 分支才可把左端替换为该分支的变量。在其他分支保留原结果类型，并用索引等式导出矛盾。两个索引同为 `high` 时分别核对两个位置。若同一索引还对应另一个构造器，仍须检查该分支。

## 后一索引依赖前一索引

在 `Packed<t, c>` 中，`c` 的类型是 `Code<t>`。若已知 `Packed<Tag.on, Code.hot>`，返回族的新索引是 `i` 和 `j : Code<i>`。`j == Code.hot` 不能直接成型。先引入 `e : i == Tag.on`，再用 [Eq 的消去器](../../src/frontend/src/main/kotlin/lymc/elab/proof/EqualityRewrite.kt)把 `Code.hot` 从 `Code<Tag.on>` 搬回 `Code<i>`，与 `j` 比较。在原实参处两条等式均用自反证据。若某个构造器也使用 `Tag.on`，但给出 `Code.cold`，第一条等式的端点相同，搬运可归约，第二条等式就能导出矛盾。另一个同为 `Code.hot` 的构造器仍须覆盖。

若实际写的是 `Packed<A, Code.left<A>>`，新索引是 `T`、`c : Code<T>`，可在 `T` 上直接形成 `Code.left<T>`。此时既不需要 `T == A`，也不能假设 `T` 与 `A` 定义相等。分支字段和返回值随 `T` 定型。含有两个相同固定标签的索引族分别使用两个位置的证据。每个新前提都在已引入的前提下检查，并在原实参和先前证据上核对其自反证明。无法形成同类型等式时，保留分支检查义务。[正反例](../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt)

### 参数和索引共用同一个类型

设 `Same<A, x, B, y>` 只有一个构造器，结果为 `Same<A, x, A, x>`。消去 `h: Same<A, x, A, y>` 来证明 `x == y` 时，前两个实参固定了 `A` 和 `x`。如果仅把 `y` 换成任意 `b: B`，那么 `x == b` 可能没有类型。

[动机推断](../../src/frontend/src/main/kotlin/lymc/elab/LogicElimination.kt)先检查逐项泛化的结果。若类型检查失败，且某个变量索引的类型依赖一个不能单独泛化的索引，就按声明次序保留这组端点。分支依次取得 `B == A` 和 `b` 等于沿此证明移到 `B` 的 `y`。在唯一构造器处，后一条证据的类型与 `x == y` 定义相等。在原调用点，每条证据都须由自反性给出。显式写出的动机仍按原文检查。[回归](../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt)同时覆盖任意层级、具体类型、两端类型各自独立和无关元素的拒绝。

### 多层依赖

在 `Packet<t, c, k>` 中，`c : Code<t>`，`k : Slot<t,c>`。比较第三项时，第二项的等式可能已经用到第一项的等式证明。直接抽象 `t` 会把这份证明留在原类型上。若已有的逐项转换不能成型，可以把第三项的完整载体也列为前提。

例如，输入的索引是 `Stage.on, Code.go, Slot.right`，则先要求 `h : Slot<t,c> == Slot<Stage.on,Code.go>`。用 `Eq.rec` 沿 `h` 把右端的 `Slot.right` 搬到左侧类型，再要求它等于 `k`。载体等式的层级由载体所在的排序决定。两个前提都要在一般上下文中成型，分别代入原实参和先前的自反证据后，必须各自能用自反性证明。

分支若已确定前两项恰为 `Stage.on, Code.go`，这个搬运可以归约。此时 `Slot.left` 与 `Slot.right` 的互斥性可排除前者。[四层回归](../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt)还让最后两种情况都使用 `Seal.stamped`，通过它们所带的两个互斥标签区分。若同一位置又增加一个符合全部索引的构造器，仍须写出它的分支。

### 分支中的编号

输入可能同时指定 `Code.go(n)` 和 `Slot.right(n)`。若一个分支给出 `Code.go(i)` 和 `Slot.left(i)`，其中 `i` 是分支新引入的编号，沿载体等式的搬运未必能归约。此时可以直接在 `Slot<t,c>` 的任意实例上检查构造器。

[构造器判别](../../src/frontend/src/main/kotlin/lymc/elab/proof/ConstructorDisjointness.kt)用该族可见的消去器构造一个命题。它在 `right` 上给出可自反证明的命题，在其他构造器上给出 `False`。这个前提只依赖新索引。检查器将原索引代回，核验自反证明，再把前提放在等式之后。进入 `left` 分支时，前提本身就给出了所需的矛盾。另一个同样使用 `right` 的分支仍须覆盖，不能据此把两个编号视为相等。

### 多个位置共同确定的字段

[传输方向](../../tests/installed-toolchain/indexed/frame/Transfer.lymx)的构造器 `Direction.receive(i,j)` 属于 `Direction<Stage.active, Header.pair(i,j)>`。在[接收函数](../../tests/installed-toolchain/indexed/client/Transfer.lymx)中，`right` 同时出现在帧头和方向。把这些位置按原来的项分组，等消去器引入分支的全部字段后，再从被匹配值的实际类型读取每处的值。只有同组各值的类型和值分别定义相等，才能同时用它们确定返回长度。数据分支的帧头和方向给出的第二个长度均为 `j`，返回类型因此为 `Piece<A,j>`。

若把左右两个长度都写成 `n`，同组中的 `i,j` 仍是独立参数。检查器撤去整组替换，并重新检查剩下的字段。若没有其他位置需要分析该构造器，就不再引入对应的消去器。这样即使分支中的索引仍是任意键，返回外部给定的 `Piece<A,n>` 也能成立。[前端回归](../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt)分别覆盖可展开的恒等函数、两个独立位置和仍然未知的键。

## 索引本身也有索引

[帧](../../tests/installed-toolchain/indexed/frame/Frame.lymx)的阶段 `s` 决定帧头类型 `Header<s>`。在 [second](../../tests/installed-toolchain/indexed/client/Frame.lymx) 中，具体帧头为 `Header.pair(left, right)`，返回类型是 `Piece<A, right>`。帧头的消去器需要同时绑定阶段和帧头。先传入统一参数，按消去器的实际签名引入新索引和新帧头，再把剩余的参数及返回类型一起抽象。消去器应用于原阶段和帧头后，数据分支可以在自己的两个字段 `i,j` 上计算返回类型 `Piece<A, j>`。

同一机制处理 `p == Frame.end<A>`。右端只属于完成帧。在给定完成帧头的分支，消去器已经确定阶段，其他分支仍须通过原索引上的矛盾证据关闭。选择返回族时先考虑独立出现的字段，再尝试直接替换。若还需要保留无字段的构造器，则先让带索引的构造器细化前面的索引，最后才尝试所有构造器。每个结果都核对原输入处的类型。 [安装版复核](../roadmap/v0.1.1/acceptance.md#阶段帧头与返回字段)

运行时，`Frame.data` 的 `i,j` 只出现在类型中，`Piece.at` 的 `index` 则是可读的值字段。[布局推导](../../src/semantics/src/main/kotlin/lymc/installation/RuntimeDataType.kt)按构造器的原始类型确认内层族有统一表示，递归收集实际存储涉及的外层类型参数。内层族的参数可以是闭合类型或直接来自外层的统一参数。索引不决定槽位，构造器局部引入的类型不能充当统一参数。[JVM 布局](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/ir/JvmValue.kt)按层擦除存储类型，投影保留逻辑实例上的读类型。检测到的两种帧共享类，只有内层泛型值槽位需要拆箱或类型转换。

## 后续参数

若后面的参数依赖被匹配值或可单独泛化的索引，按声明顺序收集这些参数，并继续跟踪依赖它们的参数。普通匹配直接把这些类型转到返回族的上下文。固定索引匹配先在原上下文中形成整个函数类型，再把各个参数的类型和最后的结果一起特化。这样，`w : W(i,j,p)`、`D : W(i,j,p) -> Type v`、`x : D(w)` 中的 `w` 仍指向同一份分支参数。

分支先取得构造器字段和递归假设，再取得索引等式，最后取得依赖参数。手写证明在分支内按顺序用 `@intro` 引入依赖参数，不能使用外层旧证据。生成动作与值分支自动恢复这些参数。应用消去器时，核心项和程序表示按相同顺序传入等式证据和原局部参数。`if` 的条件等式也先于依赖参数。见[程序、手写和生成证明的客户](../../tests/installed-toolchain/indexed/client/Grid.lymx)。

当布尔条件的两个分支都是布尔字面量，且目标就是 `Bool` 时，分支不需要后续局部参数。保留条件等式即可。这样 `!b` 在增加一个 `h : b == true` 或一项依赖 `b` 的数据后仍计算为同一个核心项。普通条件分支可以继续使用依赖证据。[布尔表达式与局部证据回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/BooleanReflectionTest.kt)

## 互归纳中的伴随动机

[对话](../../tests/installed-toolchain/indexed/frame/Conversation.lymx)的追加分支有一个递归字段 `entry : Message<A, Stage.active, Header.pair(i, j), Direction.receive(i, j)>`。从[客户](../../tests/installed-toolchain/indexed/client/Conversation.lymx)写出的 `mapMessage(keep<A>, entry) == entry` 得到伴随动机，须同时把消息及其类型里的三个索引换成新参数。

[归纳检查](../../src/frontend/src/main/kotlin/lymc/elab/LogicElimination.kt)先尝试只抽象字段和可泛化的索引变量，保留已经成立的动机。若仍引用其他字段或类型不符，按完整的索引表达式一次替换最外层匹配。相同表达式占据多个位置时不任取一处。新参数下移除本分支的字段须确认没有残留引用，标注内的量词仍绑定原变量。随后在新的参数上下文中检查命题，生成分支时还须核对归纳假设与原标注定义相等。这个过程不增加消去规则。[绑定器测试](../../src/kernel/src/test/kotlin/lymc/core/CoreTelescopeSubstitutionTest.kt) · [重复索引及捕获反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/IndexedTacticTest.kt)

## 判断分支可达性

构造器分支先取得实际字段和递归假设，再绑定索引等式。叶子分支有 `Zero == Succ(Succ(n))`。[构造器互斥证明](../../src/frontend/src/main/kotlin/lymc/elab/proof/ConstructorDisjointness.kt)利用已检查的消去器沿等式搬运证据，得到 `False`，再消去到该分支的目标。只有构造出这样的证明才能省略分支。递归字段的归纳假设也要满足相应的索引等式，通常不能直接应用于任意子树。

值 `when`、证明 `when`、手写 `@induct` 和生成的消去动作共用分支检查。若第一条等式已给出矛盾，仍须在完整的分支上下文中构造证明。检查程序与核心项的对应关系时保留全部等式及其证明，运行时擦除。[JVM 测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmIndexedMatchTest.kt)从带计数器更新的输入取得两个同类型字段，并按相反次序返回，检查输入只计算一次。[源码规则](../language-reference/07-expressions-statements.md) · [归纳](../language-reference/11-proof-language.md)

## 范围与核对

- 按字段计算返回族时，索引载体须是可见、单族且允许向相应层级消去的归纳类型。带索引的载体还须能抽象出消去器要求的完整返回族。通过内核的构造器视图读取紧凑字面量。若不能建立返回族，回到普通匹配的检查要求。
- [前端测试](../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt)覆盖后继、相互包含的字段、重复字段、局部遮蔽、显式不可达分支和仍然缺失的可达分支。
- [跨包测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/IndexedTacticTest.kt)核对实际生成的目标。把复合高度改为独立局部变量，叶子目标必须重新出现。左子树方程和依赖于树的归纳命题另有[安装版独立复核](../roadmap/v0.1.1/acceptance.md#索引归纳与多条递归假设)。
