# 8. 函数效果、纯性与终止性

普通 `.lym` 函数可以使用对象、抛出异常或持续运行。函数体始终要通过类型检查，满足调用前提和已声明的契约。调用者可依赖的保证由公开签名决定。

## 函数效果速查

满足前提后，函数体的纯性、终止性和无异常保证分别检查。三个子句可单独使用，也可以组合。

| 声明 | 函数体的保证 | 仍然允许的行为 |
| --- | --- | --- |
| `#pure` | 限制对外部状态的访问和可观察的效果 | 在经检查的封闭私有工作区中读写，或抛出允许的异常 |
| `#terminating` | 每次执行都在有限步内退出 | 修改状态，正常返回或抛出允许的异常 |
| [`#nothrow`](#84-无异常保证) | 没有语言级异常逸出 | 在内部处理异常，也可持续运行 |
| `#total` | 同时满足以上三项，每次执行都正常返回 | 在不影响纯性的前提下使用局部状态 |

例如，`#terminating #nothrow` 保证正常返回，函数仍可更新调用者传入的对象。[`#ensures`](10-contracts.md#102-ensures) 约束每次正常返回的结果，单独使用时不要求终止。访问哪些位置、对象能否发布，分别由[读写范围](#87-对象字段的读写范围)和[非逃逸契约](#89-非逃逸契约)约束。

**函数体与完整调用。** 求值实参和运行前提判定都可能先抛出异常。即便被调函数声明了 `#total`，调用者仍须对这些路径负责。分组函数的每组实参在该次应用时求值，前提判定的失败路径只计入最后一次应用。 [分组全函数的运行判定](10-contracts.md#分组全函数的运行判定) · [分组程序函数的契约](10-contracts.md#分组程序函数的契约)

**全函数。** [`.lymx` 文件](04-source-files-packages.md#源码后缀)中的函数和[裸箭头](06-types-and-propositions.md#64-函数类型)按全函数检查。类型、命题、证明和透明顶层 `val` 中的计算要求被调接口具备全函数保证。全函数调用可用作依赖类型的索引。

## 8.1 结构递归

检查直接自递归的终止性时，可以沿构造器字段下降，也可以为普通顶层函数指定[自然数度量](#自然数度量)或[良基关系](#良基关系)。[互递归](#互递归)使用自然数度量时还要考虑同组成员的次序。没有终止承诺的普通函数仍可直接递归。

下例中，`previous` 来自 `Succ` 的字段，比本次实参 `a` 小。

```lym
import lym.core.Nat.Zero
import lym.core.Nat.Succ

fun add(a: Nat, b: Nat): Nat #total = when (a) {
    case Zero => b
    case Succ(previous) => Succ(add(previous, b))
}
```

结构递归只接受能追溯到更小构造器字段的实参。给原实参、外来的同类型值或任意计算结果取别名都不能建立下降。参数、索引、层级和统一参数约束仍须满足。变化的非结构参数与 `#requires` 的证据按每次调用检查。

对带索引的族，可由递归字段的实际类型确定本次调用的索引。例如[变长链的映射](../../tests/fixtures/proofs/recursion/client/Countdown.lymx)接收 `chain: Chain<n>`。在 `Chain.push(k, item, rest)` 分支中，`rest` 的类型是 `Chain<k>`，递归调用可显式传 `<k>` 或省略。写 `<n>` 指的是当前链的长度，不能代替尾部长度。检查器按形参顺序代入新索引，固定参数仍须符合代入后的类型。若函数只接受 `Chain<Succ(n)>`，仅知道 `rest: Chain<k>` 无法满足该声明，即使省略索引也不能直接递归。

普通非虚实例方法可以用 `this.method(smaller)` 表达自身的结构递归。调用按普通成员规则选择重载，使用实际求值的接收者，并核对参数的下降证据。只声明 `#nothrow` 时，递归仍可经运行续体执行，该声明没有提供终止保证。

消去器的递归假设表达核心递归。两次源码调用各自求值。把一次调用的结果绑定为 `val` 后，对绑定的读取复用该结果。 [共享求值](../implementation/checked-source-sharing.md)

### 自然数度量

用 `#decreases { measure }` 声明普通顶层函数的递归度量。度量在形参和前提的作用域内检查为 `Nat`。每次直接自调用都用实际实参实例化度量与 `#requires`，证明 `natLe(Succ(递归调用度量), 调用者度量)`。下降证据可来自调用所在分支的局部事实或 `check`。递归保持类型参数与层级。

例如，归并排序的两半分别需要长度下降证明。当前检查器接受带 `#terminating` 的普通程序的自然数度量。对[全函数](../../src/frontend/src/main/kotlin/lymc/elab/WellFoundedProgram.kt)，度量可以依赖一个或多个普通数据形参。参与度量的形参类型须在调用之间固定，可使用泛型参数。其余形参、前提和返回类型可以依赖这些数据。适用的参数组和前提限制与下述关系形式相同。

[游标](../../tests/fixtures/proofs/recursion/route/Trail.lymx)每步重新构造并翻转标志，度量只读剩余距离。`#decreases { height(c) }` 按距离检查新游标，程序仍向下一步传递整个游标。若下降目标按定义化为自然数小于等于自身，检查器可自动给出反身性证明。

[两段序列](../../tests/fixtures/proofs/recursion/fill/Blocks.lymx)用 `#decreases { plus(left, right) }`。第一段每次减少 `left`，当 `left` 为零时，第二段每次减少 `right`。每次调用都按两个实参重算下降命题，返回的 `Series` 长度也由这两个实参决定。

### 良基关系

无异常逸出的普通顶层函数可以用 `#decreases (x, relation, witness)` 描述直接自调用的下降关系。`x` 是一个值形参，`relation(smaller, current)` 是其类型上的下降命题。载体类型和关系在递归调用间固定，返回类型仍可依赖实际形参。`witness` 在入口处检查为 `AccessibilityTree<A, relation, x>`，递归定义沿该见证取得适用于子调用的可达性见证。

每次直接自调用都要按实参检查下降及 `#requires`。需要补充下降证据时可在调用前使用 `check { relation(smaller, current) } by proof { ... }`。 [关系与递归契约示例](../../tests/fixtures/language/checked-well-founded-recursion.lym)

[有状态的直接自递归](../../tests/fixtures/proofs/worker-evidence/relations/nested/Route.lym)也可使用关系子句。例如 `#decreases (c, Nearer, access(c))` 指定按游标 `Pair<Nat,Bool>` 的第一分量下降。入口核验实参的可达性见证，每条递归边要证明新旧游标满足该关系。完成证明和访问范围证明分别对同一登记行、实际调用及到达的堆归纳。[递归调用抛出异常](../../tests/fixtures/proofs/worker-evidence/exceptions/nested/Recover.lym)时保留此前的写入。外层处理器可用 `#ensures throws` 提供的异常及字段性质，内部计算入口仍使用实际传递的异常类型。 [单工作体完成规则](../../prelude/lym/program/semantics/callable/LinkedWorkerCompletion.lymx) · [前缀权限](../../prelude/lym/program/semantics/callable/LinkedWorkerAccess.lymx)

**当前支持范围。** [全函数](../../src/frontend/src/main/kotlin/lymc/elab/WellFoundedProgram.kt)的单组普通形参可用关系形式，含前提和依赖返回值。下降参数须有数据类型。载体和关系可使用固定的泛型参数，不能依赖每次重新传入的值形参。见证在入口的完整上下文检查，递归调用沿实际子树继续。必要的下降证明可以是局部事实或定义相等的反身性证明。递归调用须传入全部普通实参，调用前提也须静态成立。[序列](../../tests/fixtures/proofs/recursion/step/Series.lymx)把下降参数放在种子值之后，返回类型带有同一长度索引。

[有状态程序](../../src/frontend/src/main/kotlin/lymc/elab/EffectProgramElaboration.kt)的关系子句用于带 `#terminating` 的单态顶层函数，含[互递归组](#互递归)。关系闭合，下降形参的类型不依赖其他实参。可逐层匹配该参数及其字段，分支内的下降证明须能沿实际匹配等式传回原参数。直接自递归已验证静态前提、显式读写范围和涉及结果与可变字段的后件。

全函数暂未接入带堆观察的前提、`ghost` 值形参、扩展方法、分组形参和互递归的关系子句。显式传递关系与可达性见证的库接口见 [`wellFoundedRec`](#库提供的递归函数与关系)。

### 互递归

同一文件内可用 `mutual { ... }` 分组。每个成员声明返回类型和函数体。组内直接点名被调成员并传齐参数，先按实际参数检查被调函数的 `#requires`。

承诺终止的组须为每个成员声明下降子句。全组使用 `#decreases (x, relation, witness)` 时，各成员指定的载体与关系须分别定义相等。每条组内调用都要证明被调成员的下降实参与调用者的入口实参满足该关系，包括调用声明在后的成员。入口见证和参数位置分别检查，未被调用的成员也要按同一关系登记。组内不能混用两种下降子句。

[游标接力](../../tests/fixtures/proofs/worker-evidence/relay/nested/Relay.lym)中，`left` 的第一个参数是当前游标，`right` 的第二个参数是旧游标，第三个参数是新游标。调用 `right(m, c, (k, !light))` 时须证明 `Nearer((k, !light), c)`，其中 `c` 已匹配为 `(Succ(k), light)`。交换两个同类型的游标会让这条边停在原处，检查失败。

全组使用 `#decreases { ... }` 时，按自然数度量和成员阶段的字典序检查下降，排在前面的成员阶段较高。

| 被调成员相对调用者的位置 | 字典序下降所需的度量关系 |
| --- | --- |
| 靠后 | 可相等或更小 |
| 同一成员或靠前 | 必须严格更小 |

带度量的普通程序互递归组要求每个成员显式声明 `#terminating` 和 `#decreases`。例如[三阶段程序](../../tests/fixtures/proofs/worker-evidence/phases/nested/Phases.lym)先以同一度量依次调用两个靠后的成员，最后在后继分支以直接前驱调用首个成员。检查器可以用反身性证明同度量边和直接前驱的下降。更一般的界可由静态前提或局部证明提供。[跨成员的完成性证明](../../src/semantics/src/main/kotlin/lymc/installation/MeasuredGroupCompletion.kt)在一组共享的函数句柄上按所选关系做良基归纳。各成员保留自己的参数和结果类型。当前跨成员组只允许组内调用句柄，尚未接入组外调用句柄、虚方法和需要共同证明的堆后件。 [组内声明](../../src/frontend/src/main/kotlin/lymc/elab/SourceElaborator.kt) · [组内调用](../../src/frontend/src/main/kotlin/lymc/elab/EffectProgramElaboration.kt)

带度量的组内调用可声明直接字段的 `#reads` 和 `#modifies`。调用者有范围约束时，每个被调成员都须给出能证明调用者范围的契约。检查器将被调成员的范围代入实际对象，分别检查读、写许可。组内未被这些调用到达的成员不必声明范围。[计数器示例](../../tests/fixtures/proofs/worker-evidence/relay/nested/Relay.lym)中，`left` 自己只增加左计数，但调用 `right` 还会写右计数，所以两条声明都要包含右计数。跨成员的访问证明当前不支持需要冻结入口选择器的路径。

下例两个方向都从 `Succ(k)` 降到 `k`。Prelude 的 [`ltSucc`](../../prelude/lym/math/nat/order/Strict.lymx) 直接证明这一步下降。

```lym
import lym.core.*
import lym.math.nat.order.*

mutual {
    fun first(n: Nat): Nat #terminating #nothrow #decreases { n } = when (n) {
        case Zero => 0
        case Succ(k) => {
            check { Lt<k, Nat.Succ(k)> } by proof { @exact(ltSucc(k)) }
            second(k)
        }
    }
    fun second(n: Nat): Nat #terminating #nothrow #decreases { n } = when (n) {
        case Zero => 1
        case Succ(k) => {
            check { Lt<k, Nat.Succ(k)> } by proof { @exact(ltSucc(k)) }
            first(k)
        }
    }
}
```

[自然数阶段秩](../../prelude/lym/math/nat/recursion/Phase.lymx)将组内调用的度量与阶段合为 `度量 × 组大小 + 阶段`。阶段从 `组大小 - 1` 逐个降到 `0`，由声明次序决定。调用较靠后的成员时，即使度量相等，阶段也会下降。其他方向由度量严格减小保证整个秩下降。

有状态成员可以采用不同的参数和依赖结果类型。实际调用须选中本组安装的工作体并带入它需要的堆位置。调用者在该次正常或异常出口产生的堆上继续。每条递归边分别核对下降、入口前提及公开访问范围。例如排序的第二个子区间可以使用分区返回后已证的边界。[良基递归](../../prelude/lym/logic/wellfounded/Accessibility.lymx) · [带依赖结果和共享计数器的互递归](../../tests/fixtures/program-contracts/surface/MeasuredHeapPeers.lym) · [JVM 回归](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt) · [两次实际子区间调用](../../examples/program-contracts/quicksort/sortengine/Sort.lym)

### 虚方法的递归限制

虚方法槽可声明终止保证，不能声明 `#decreases`。通过父视图调用时，调用方使用公开槽的保证。方法的声明限制和派发规则见[虚方法和绑定](09-state-heap-snapshots.md#虚方法和绑定)。

通过父视图保存的 `val saved = active.store` 绑定当时的接收者。随后调用 `saved` 时，派发、写入位置及该调用的契约实例化均使用这次保存的接收者。独立客户可以依据公开的范围及后件检查实际调用。[绑定方法与独立客户](../../examples/program-contracts/bound-slot/virtualcontainer/BoundSlot.lym)

### 库提供的递归函数与关系

`lym.math.nat.recursion` 提供受检函数 `natStrongRec`。它向步骤函数传入递归回调。对任意计算得到的 `smaller`，调用方须提供 `natLe(Succ(smaller), current)`，才能得到该索引上的依赖结果。库先对自然数上界做结构递归，构造严格序的 `AccessibilityTree`，再调用一般的 `wellFoundedRec`。 `natStrongRecRelated` 从一般的 `wellFoundedRecRelated` 得出。

`lym.logic.wellfounded` 的普通函数 `wellFoundedRec` 接收索引值 `x`、`x` 的 `ghost` 可达性见证和递归步骤。递归步骤接收每次调用的索引作为普通实参。调用递归回调时须证明子索引相对于本次索引下降，返回值可依赖子索引。构造器上的展开方程由 `wellFoundedRecStep` 证明。任意可达性树都能用 `wellFoundedRecUnfold` 展开，此时回调在 `accessibilityBelow(tree, y, edge)` 指定的实际子树上计算。 [库定义](../../prelude/lym/logic/wellfounded/Accessibility.lymx)

若希望在每个子位置 `y` 都直接使用 `access(y)`，须证明 `RespectsCalls`。它要求在同一位置给步骤函数两组递归回调，若它们在每个更小的输入及相应下降证据上结果相等，则两次步骤的结果也相等。`wellFoundedRecIndependent` 据此证明换树不改变递归结果，`wellFoundedRecEquation` 给出使用 `access` 的展开方程。自然数情形使用 `natStrongRecUnfold`。对数据上的自然数度量，[`measureRecUnfold`](../../prelude/lym/math/nat/recursion/Measure.lymx) 给出相同形式的方程。[倒数序列](../../tests/fixtures/proofs/recursion/stride/Countdown.lymx)只需要比较实际使用的那次调用，没有假设回调函数本身相等。[一步展开的客户证明](../../tests/fixtures/proofs/recursion/client/Countdown.lymx)

`lym.logic.wellfounded.product` 的 `ProductDecrease` 要求两个分量都下降。给定两个分量各自的 `AccessibilityTree` 见证，`productAccessibility` 构造积关系的见证。 [积关系定义](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/logic/wellfounded/product/Basic.lymx)

`lym.logic.wellfounded.lexicographic` 的字典序允许首分量下降时任意改变次分量，首分量相等时要求次分量下降。`lexicographicAccessibility` 接受两个分量的可达性树生成器和首分量的等式判定。执行由已检查的等式判定选择分支，关系证明用于核验该分支的下降。 [字典序定义](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/logic/wellfounded/lexicographic/Basic.lymx)

### 终止见证

`#decreases (x, relation, witness)` 中的见证和 `#decreases { measure }` 中的度量用于编译期终止检查。编译器核验入口见证及每次调用在实际递归实参上的下降证明。编译后的递归按源码顺序求值数据实参，`mutual` 的组内调用进入已检查的成员。参考定义保留度量、见证和子树的计算，用于逻辑归约与核验。若函数体也用同一表达式计算数据，该处按源码求值。 [Ghost 与执行转换](18-erasure-semantics.md)

`AccessibilityTree` 仍是 `Type` 中的归纳类型。树作为 `wellFoundedRec` 的终止见证时在编译期使用。递归步骤在运行期接收实际索引，回调用更小的实际索引继续执行。作为普通数据构造、传递或匹配的树按普通数据处理。 [可达性树与良基递归](../../prelude/lym/logic/wellfounded/Accessibility.lymx)

### 索引变化的结构递归

若函数直接匹配一个归纳值，递归调用可以选择该构造器的直接递归字段。例如 `Fork<A,Nat.Succ(m)>` 的左右子树类型都是 `Fork<A,m>`。内核按实际子树的索引检查归纳假设。编译器在调用处转交选定子树和本次调用的其他参数，不需要在运行时把高度减一。

这个转换要求变化的索引各自对应独立的泛型值参数，例如 `n: Nat`。复用的消去器参数、返回族和分支不能捕获原索引或原值形参，其他泛型参数的类型也不能依赖变化的索引。子树及结果的运行布局仍须一致。若某个分支要用入口高度计算结果，可以把它显式传给递归调用。仅能在逻辑中归约的定义不会因此自动得到可执行入口。[入口捕获反例](../../src/semantics/src/test/kotlin/lymc/installation/ProgramInstallationTest.kt) · [两层树的 JVM 执行](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmReturnIntegrationTest.kt)

### 间接递归的终止证明

在共同执行规则中，对间接递归按自然数归纳时，可以用 `descendingReturns` 证明每个输入均返回指定结果并到达指定后态。后继分支须先给出一段实际执行前缀，到达较小计算、它的入口状态及调用方等待结果的续体。归纳假设给出这次调用的返回值与后态。续体从该状态继续。

递归生成器模型的前缀逐步读出槽、进入登记的回调、读取并增加计数器，再把构造结果的续体压栈。普通源码生成器的安装前缀还须证明，实际读回的句柄选择了满足这条归纳规则的工作体。[共同执行的归纳规则](../../prelude/lym/program/semantics/PrefixCompletion.lymx) · [生成器的证明](../../tests/fixtures/program-contracts/models/cycle/Generator.lymx)

普通 `generate<A>(seed,n)` 的返回证据覆盖全部源码实参及入口表中任意合法的初始登记表和堆。`completedEntryTerminates` 将实际完成的执行与同一链接机器的单步确定性组合，证明从该入口状态出发的每条执行路径都有限。正常返回或异常退出由原执行证据给出。

若把这个工作体放进调用方的代码表，公开 `#terminating` 承诺还须覆盖实际选择的代码、登记许可和状态。仅有代码与槽位的对应关系时，登记策略仍可禁止创建闭包。 [入口终止规则](../../prelude/lym/program/semantics/EntryTermination.lymx) · [登记反例](../../tests/fixtures/program-contracts/models/validityexample/DeniedRegistration.lymx)

## 8.2 局部状态与循环

局部 `var` 通过不可变核心状态传递实现。终止性按每层循环分别检查，内层正常退出的证据可以用来证明外层下降。

- [`while`](07-expressions-statements.md#78-while) 在普通 `.lym` 函数中可省略下降量。承诺终止时，要证明守卫与循环体会终止，并给出 `Nat` 下降量。每条回边上的下降与不变式义务见[循环契约](10-contracts.md#105-循环)。
- [`for`](07-expressions-statements.md#79-有限-for-与解构) 要保证终止，须限制可交付的项数，并保证每次可达的取项和循环体都会结束。有限遍历自然耗尽时可以使用完整遍历的证据。 [循环的检查与执行](../implementation/checked-while.md)

普通 `.lym` 的 `#terminating` 函数可以在可证明终止的循环中读写对象。每个有状态被调函数都须提供已检查的终止保证。有限 `for` 可使用 `Traversal`、`TraversalWithLaws` 或 `SpecifiedTraversal`。使用 [`RankedTraversal`](../stdlib/checked-for.md#带度量的下标遍历) 时，检查器对每条回边核验自然数度量严格下降，堆不变式约束本轮实际读写后的状态。例如，取项函数已检查为全函数的迭代器可以用 `take(k)` 构造最多交付 `k` 项的有限遍历。

在 `for (i in xs.indices)` 中，数组的[索引范围](../../prelude/lym/collections/array/Basic.lymx)从零开始，到数组长度为止，右端点不包含在内。长度可以在运行时给出。空数组不执行循环体。每一轮都从上一轮留下的堆开始。若回调先写入再抛出异常，外层处理器能看到这次写入，后面的元素不会执行。 [动态长度与空范围测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/RankedTraversalJvmTest.kt#L17 "theProgressBinderShadowsOuterStateEvenInsideCleanup") · [ArrayList 回调写入后抛错测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/ArrayListCallbackJvmTest.kt#L26 "independentlyPublishedUpdateCommitsOnlyTheSuccessfulPrefix") · [带位置的有限遍历](../../prelude/lym/program/iteration/TraversalLaws.lymx)

### 循环的运行数据与终止见证

编译后的循环按实际守卫、迭代数据和循环体推进，并保留源码的回边和退出。仅用于核验的循环不变式、下降证明和终止见证留在编译期。程序用于实际步进的状态和迭代预算进入运行表示。 [循环定义与定理](../../prelude/lym/program/loop/Basic.lymx)

循环也可以用跨轮更新的 `ghost var` 定义 `#decreases`。例如，令 `budget` 为 `Type 3` 中的记录，通过 `#invariant { budget.left == rest }` 把逻辑预算与实际计数器联系起来。给定入口的预算后，每条回边都要在交付新不变量的同时证明新预算严格下降。即使实际计数器变小，若声明的度量保持不变，检查仍会失败。[程序和字段写入](../../tests/fixtures/program-contracts/surface/GhostLoopMeasure.lym) · [有见证的良基关系](../../prelude/lym/program/loop/WitnessedRank.lymx)

有限遍历将终止见证保存在 `ghost` 位置。见证与本次选定的迭代器和起始游标关联，取项函数须在被终止性保证覆盖的路径上结束。`for` 在每次迭代中用实际游标取一项，沿实际回边继续或退出。数组长度、游标、改变遍历行为的限额和循环体读取的进度都属于运行数据。终止见证及其专用计算用于编译期检查。 [阶段规则](18-erasure-semantics.md#ghost-形参与字段)

## 8.3 错误类型与调用

普通 `.lym` 函数的异常上界限定了可从函数体逸出的语言异常。每条异常路径都须满足上界，调用方按公开签名检查处理器。直接执行和带状态的可继续执行遵循同一规则。

| 函数签名中的子句 | 可逸出的异常（含所列类型的子类） |
| --- | --- |
| 省略异常声明 | `RuntimeException` |
| `#throws ReadFailure` | `RuntimeException`、`ReadFailure` |
| `#throws { ReadFailure, FormatFailure }` | `RuntimeException`、`ReadFailure`、`FormatFailure` |
| `#nothrow` 或 `#total` | 无 |

`#throws` 与 `#nothrow` 不能同时声明。每种公开异常都须为 `Exception` 或其子类，能由签名中的参数表达，并满足可见性规则。类型别名按定义相等性归并。实参求值和前提判定产生的异常见[异常来自哪里](10-contracts.md#异常来自哪里)。 [throw 与 try/catch](07-expressions-statements.md#712-throw-与-trycatch)

`lym.core.Exception(message: String)` 是标准异常根类。它的子类 `RuntimeException` 包含 `IllegalArgumentException`、`IllegalStateException`、`ArithmeticException`、`IndexOutOfBoundsException` 和 `ArrayIndexOutOfBoundsException`。业务异常通过继承 `Exception` 或 `RuntimeException` 声明。归纳数据仍可作为 `Result<A,E>` 的失败值。

处理器 `case failure: IndexOutOfBoundsException` 也捕获数组越界，可通过 `failure.message` 读取消息。Kotlin 使用对应的 JVM 异常类传递同一对象。动态调用 `int32DivRem` 或 `int64DivRem` 检出零除数时抛出 `ArithmeticException`。 [异常类型定义](../../prelude/lym/core/RuntimeException.lymx) · [异常表示](../implementation/checked-exceptions.md#错误接口与表示)

`Error` 和以 `Error` 结尾的类型名保留给容量限制、内存耗尽等系统资源错误。宿主在语言异常机制与形式化模型之外报告这类错误。源码可处理的失败类型用 `Failure`、`ReadFailure`、`ParseFailure` 等名称。这项命名约定同时适用于 `#throws` 声明的异常类型和 `Result` 的失败类型。

显式返回 `Result<A, E>` 的函数按普通数据类型检查。调用方可以保存、返回或匹配该值。`Result.err` 构造本身不会启动异常传播。 [Result](../stdlib/result-data.md)

**分组程序函数。** 无论是否声明前提和后置条件，`#throws` 都约束最后一组执行的函数体。保存前几组时，调用方只需考虑当前实参求值产生的异常。把带契约的[部分应用作为程序回调](10-contracts.md#部分应用作为程序回调)时，检查器还会核验其余各组的前提和异常上界。

### 泛型程序调用

在声明了 `B: Type` 的程序中，可以直接调用 `pass<Option<B>>(item)`，也可以把 `pass<Option<B>>` 绑定为回调。两种写法都在当前静态参数的作用域中核对复合类型实参，再按实例化后的签名检查前提和后件。调用方声明 `#terminating` 时，仍可使用这次调用的正常后件证明自己的返回值性质。

程序函数的尖括号参数也能传递契约值和证明。例如 [`relay`](../../tests/fixtures/program-contracts/surface/IndexedProtocol.lym) 接收 `law: Protocol<A,B>` 和 `ready: (x: A) -> law.accepts(x)`，用 `ready(x)` 满足另一次调用的前提。声明中可交错排列类型、规格、引理和值索引。检查器按它们在源码中的顺序处理依赖。

类型、证明、层级高于 `Type 0` 或层级尚未确定的实参在登记函数实例时固定。它们依赖的前置索引也一同固定。这些实参可使用调用者的静态参数，不能依赖运行时的局部值。其余 `Type 0` 值索引可以随每次调用变化，例如从本次输入取得数组长度。两类静态信息都不占用 JVM 值参数。重放时会核对固定模型的实参次序，即使返回类型中没有出现这些模型。 [重放反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallReplayTest.kt) ·[独立客户](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt) · [混合索引](../../src/toolchain/src/test/kotlin/lymc/toolchain/IndexedEffectProgramTest.kt)

### 回调签名与异常上界

[程序回调类型](06-types-and-propositions.md#程序回调类型)与具名函数使用上表中的异常上界。省略异常声明允许 `RuntimeException`，`#throws E` 或 `#throws { E, F }` 额外允许列出的异常及其子类。每一项都须解析到已检查的 `Exception` 或其子类。类型别名与局部绑定保留签名的异常上界。

**绑定时检查实现，调用时检查异常出口。** 声明 `#throws Missing` 的回调可以在调用时实际抛出 `Missing`。调用者须捕获它或允许它逸出。处理器接收原异常对象，并能看到抛出前已完成的写入。

```lym
public class Missing(var count: Nat): Exception("missing")

private fun read(cell: Missing)(fail: Bool): Nat #throws Missing {
    if (fail) {
        cell.count = 29
        throw cell
    }
    return cell.count
}

private fun apply(f: fun(Bool): Nat #throws Missing, fail: Bool): Nat #nothrow =
    try { f(fail) } catch {
        case caught: Missing => caught.count
        case other: Exception => 99
    }

public fun entry(): List<Nat> {
    val cell = Missing(7)
    val saved = read(cell)
    val before = apply(saved, false)
    val caught = apply(saved, true)
    return [before, caught, cell.count]
}
```

`read(cell)` 只保存引用。第一次调用读出 `7`。第二次调用把同一对象的 `count` 改为 `29` 再抛出，处理器和调用者读到相同的值，`entry()` 返回 `[7, 29, 29]`。

上例的 `apply` 处理两类异常，包括隐含的 `RuntimeException`。普通非递归程序和方法也可以原样转交。例如，`fun relay(f: fun(Nat): Nat #throws Missing, n: Nat): Nat #throws Missing = f(n)` 允许这两类异常。若只捕获 `Missing`，剩余的 `RuntimeException` 已在默认上界内。要声明 `#nothrow`，仍须证明剩余路径没有异常逸出。

当多种异常共用 `Exception` 传递时，检查器分别核对[判定失败](10-contracts.md#程序回调的运行判定)、回调体的异常出口和处理器未捕获的异常。转交已发布的调用时，客户按公开签名中的各项上界检查。若回调本身声明 `#throws Exception`，只写 `#throws Missing` 就不足以直接转交，即使某个具体实现只抛出 `Missing`。[传播与漏接反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/CallbackExceptionBoundTest.kt) · [跨库判定失败](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/CallbackExceptionBoundJvmTest.kt)

**当前检查器对绑定的要求**

| 目标回调签名 | 绑定要求 |
| --- | --- |
| `#nothrow` | 须证明没有异常逸出。直接绑定的具名程序函数须声明 `#nothrow`。 |
| 省略异常声明，或只列出 `RuntimeException` 及其子类 | 当前仍要求实际绑定的函数具备无异常证明。直接绑定具名程序函数时同样要求 `#nothrow`。 |
| `#throws` 额外列出业务异常 | 可绑定 lambda、具名顶层程序函数和符合要求的部分应用。异常类型须可见，目标上界须覆盖所绑定函数的公开异常范围。 |

目标回调类型可以声明[静态前提](10-contracts.md#程序回调的静态前提)和[可执行前提](10-contracts.md#程序回调的运行判定)。直接绑定时，目标签名提供的证据须足以为每组合法实参建立实现的前提。需要额外运行判定时，用[显式包装](10-contracts.md#直接绑定与显式包装)承担判定和失败，失败须符合包装函数的异常上界。调用时，按目标签名的前提名传证。

例如，`fun identity(x: Nat): Nat #nothrow = x` 可以绑定给 `val f: fun(Nat): Nat = identity`。去掉 `identity` 的 `#nothrow` 后，这个绑定就会被拒绝。反过来，实际绑定的函数没有异常逸出，也不会给调用它的函数自动加上公开的 `#nothrow` 保证。跨模块调用按已发布的签名检查。 [跨模块检查](../../src/toolchain/src/test/kotlin/lymc/toolchain/CallbackExceptionBoundTest.kt) · [JVM 执行](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/CallbackExceptionBoundJvmTest.kt)

逐组返回回调的程序函数可以跨模块连续调用。发布接口记录已核验的返回层数。本地检查和跨模块导入都在每一层的参数作用域内展开透明类型别名，包括泛型实例化后才显露的回调。展开别名不会增加已核验的层数。例如，调用三组函数需要两层已核验的返回回调，缺少任意一层都不能仅凭类型继续应用。调用方可以用这些证据逐层证明自己的 `#nothrow`。例如，先保存 `val g = pick(a)`，再分别调用 `g(b)(c)` 和 `g(d)(e)`，两次调用都沿用 `g` 捕获的 `a`，后续各层的证明分别对应本次调用交回的函数。其他调用即便有相同的返回类型，也不能借用这份证据。 [跨模块检查与证明重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/PublishedClosureDepthTest.kt)

转发函数可以直接交回一次工厂调用的结果，也可以逐层调用后交回最后一次取得的句柄。每次调用消耗一层保证。例如，[分层工厂](../../tests/fixtures/program-contracts/factories/provider/factories/Layers.lym)中的 `start` 有四层，`factory` 有三层，`selectFor` 剩两层，`selectWriter` 剩一层。分支可以在构造前选择本次要捕获的对象。发布时核对最后一次调用的实际回复及其登记表，不能凭另一个同型句柄填上缺失的层数。

直接交回新建闭包的工厂还可以发布一项独立保证。构造闭包本身会完成，交回的闭包保有实际工作体的调用契约，构造时的程序堆保持不变。调用是否终止取决于回调自己的签名。证明会把工作体需要的每个接收者与公开参数对应起来，核对实际捕获的次序。省略未捕获的参数或多次使用同一个对象，都不能将一个对象的位置证明转给另一个对象。[工厂证据重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectInterfaceReplayTest.kt) · [公开接口检查](../../src/toolchain/src/test/kotlin/lymc/toolchain/PublishedClosureDepthTest.kt)

**其他限制。** 程序回调类型要求普通数据形参，可以使用空参数组。可声明[正常后件](10-contracts.md#程序回调的正常后件)，允许抛出时也可以声明[异常后件](10-contracts.md#程序回调的异常后件)。绑定时可检查 [`#terminating` 和读写范围](10-contracts.md#程序回调的读写和终止保证)。还可用 [`#noescape`](#89-非逃逸契约) 保护实参或捕获对象。具名函数声明的规则见[函数效果速查](#函数效果速查)。 [函数类型检查](../../src/frontend/src/main/kotlin/lymc/elab/LogicTerms.kt)

### 纯且终止的回调如何保留对象身份

带异常的纯终止函数能为其私有计算发布可归约的成功值或实际异常。投影的证明绑定原工作体、入口堆以及两种出口。

若实参或局部闭包捕获已有对象，私有分配须避开它们的身份。对可能在不透明数据中保留的身份，检查器在任意传入堆上核验同一个结果。调用者的处理器仍可读到调用前已有的私有状态。自动生成该投影的适用范围是无需安装其他工作体且无外部入口堆前提的函数。其他入口可继续按其公开的计算契约接受检查。

若一个纯终止回调接收多个对象，它可以比较任意两个实参、比较实参与捕获、返回比较结果或抛出其中一个对象。调用方可以在处理器中继续比较实际异常与先前保存的对象。传入两个新对象时，证明同时关联两个身份。把同一对象传两次时，两处实参沿用同一关联。捕获界、名称关联和完成证明都在编译时擦除。[多实参与别名](../../tests/fixtures/program-contracts/surface/FreshArguments.lym) · [捕获与转发](../../tests/fixtures/program-contracts/surface/NativeCaptureSupport.lym)

### 回调实例的终止证据

当函数经回调形参承诺终止时，调用方须能提供该句柄的登记凭证。把句柄取别名、连续调用或转发给另一个函数时，凭证随当前登记表的增长传递。在实际调用处，凭证给出每个可达前缀的进展及该次调用的终止证明，两者共同给出正常或异常的有限出口。不能把缺少终止保证的回调传给要求终止的形参。[登记凭证与完成定理](../../prelude/lym/program/semantics/callable/ReceiptCompletion.lymx)

在共同执行模型中，一次实际完成的执行可用于证明该入口在相同初态和实参下终止。赋予闭包 `fun(Nat): Nat #terminating #nothrow` 类型还须有能随该实例传递的终止契约。类型标注本身不能建立这项保证。 [入口终止规则](../../prelude/lym/program/semantics/EntryTermination.lymx)

### 回调的返回保证

回调类型中的 `#ensures` 约束本次调用的正常返回值。以下规格片段中的工厂返回一个承诺保留实参的一元闭包。当前检查器的限制见[回调签名与异常上界](#回调签名与异常上界)。

```lym
public type Id = fun(n: Nat): Nat #nothrow #ensures { result == n }
public type Plain = fun(n: Nat): Nat #nothrow
public fun make(): Id #nothrow = { n -> n }

public fun read(): Nat #nothrow {
    val f = make()
    val plain: Plain = f
    return plain(4)
}
```

发布工作体须证明该谓词。把工厂体改成 `{ n -> 0 }` 就无法证明任意实参都等于返回值。带保证的闭包可以存入字段，复制或赋给 `Plain` 都保留同一个已登记实例及其捕获。公开返回类型仍为 `Nat`。给要求 `Id` 的字段赋值时，提供的闭包必须具有相应保证。

闭包的正常返回保证可以引用前面的实参。例如，工厂发放的回调接收长度和两个同长度数组，保证返回第三个实参。调用方把两个数组交换后，即使类型仍然相同，原来的返回断言也无法通过。[依赖参数与返回保证](../../tests/fixtures/program-contracts/surface/DependentReturnLaw.lym)

### 有状态回调的返回值证明

闭包可以先执行堆请求再证明返回值。例如工厂返回的闭包先执行 `cell.value = n`，再返回 `n`，即可证明 `result == n`。检查器沿受检工作体的续体对任意原生回复证明该谓词。若先写入零，再把读回的值作为结果，同一保证会被拒绝。

有异常出口时，检查器可按实际分支证明正常返回值的保证。例中 `proceed` 为真时返回 `true`，为假时在共享对象上写入 29 并抛出该对象。[带异常的工厂](../../tests/fixtures/program-contracts/surface/GuardedValueLaw.lym)

若工作体调用一个只声明返回类型的回调，续体须对该类型的任意返回值证明自己的保证。工厂中的 `observeThenEcho` 允许该调用写入共享单元，随后返回自己的实参。要使用特定位置写后读的等式，还需证明该堆的读写规则。

谓词可以引用实际捕获的值，也可以引用只出现在规格里的工厂参数。[只用于后件的参数](../../tests/fixtures/program-contracts/surface/ProofOnlyCapture.lym)随工厂的实际参数实例化。即使夹在两个运行时捕获之间，这个参数也不会成为闭包字段或调用时的新实参。显式声明为 `ghost` 的参数不能用于计算返回值。输入和依赖结果可以处于不同层级。即使工厂只返回一个句柄，或转交函数只收发低层级的值，验证调用时仍须容纳该句柄的实参和依赖结果。契约以能容纳两者的层级说明返回保证，去掉保证后仍可按原参数和结果类型调用同一个实例。捕获也可处于更高层级。[普通工厂](../../tests/fixtures/program-contracts/surface/StoredValueLaw.lym) · [跨层级的返回值与调用方](../../tests/fixtures/program-contracts/surface/MixedRankReturn.lym) · [返回条件与可靠性证明](../../prelude/lym/program/semantics/ValueConditions.lymx)

数组闭包先执行 `arr[1] = value` 再返回 `arr[1]` 时，可以声明 `#ensures { result == value }`。检查器将实际工作体与同一堆位置的两次操作核对。写入的回复确定本次访问的有效引用，随后在更新后的堆上读取。调用方可用该实例的返回保证证明 `reply == value`，包括从工件恢复的工厂和调用方。换一个数组或下标，就须另证两次访问之间的关系。仅有请求回复的唯一性无法推出写后读等式。

对于内置可变数组，若调用处已证明下标在范围内，检查器会沿用公开读写函数中受检的构造过程，把下标和本次证明一起传给槽位操作。若仍需运行时判定，则保留判定、失败出口和成功分支上的原调用。对 `setIndexed(i,v)` 和 `getIndexed(i)`，只证明正常返回的后件时，可以从[实际请求的回复](../../prelude/lym/program/semantics/LiveHeapStep.lymx)取得该类型在当前堆的位置。即使数组藏在记录里也可使用这条规则。承诺 `#terminating` 时仍需预先证明请求能够完成。[别名和终止性测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/IndexedEffectProgramTest.kt) · [源码工厂与调用](../../tests/fixtures/program-contracts/surface/SlotReadBack.lym) · [与实际登记和调用相连的证明](../../prelude/lym/program/semantics/LinkedProjectedValue.lymx) · [丢弃写入的确定性解释器](../../tests/fixtures/program-contracts/models/heapcontracts/DiscardedWrite.lymx)

### 回调保证如何随实例传递

`fun forget(f: Read): Plain #total = f` 可以去掉 `#nothrow` 回调的值后件。两个签名须保留相同的调用参数、前提和依赖结果。直接返回形参且没有另写后件时，编译器为公开接口生成等式，指出结果是哪个形参的视图。客户据此沿用该实例的登记与正常退出证明。通过 `Plain` 调用时不能再使用已去掉的后件。这个转换不会去掉动态判定，也不能把可能抛异常的回调改成 `#nothrow`。[独立客户](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/CallbackReplyJvmTest.kt) · [同一句柄的证明](../../prelude/lym/program/semantics/callable/LinkedNormalExits.lymx)

创建时检查实际捕获下的依赖签名与公开签名相等。普通函数 `use(f: Id,n: Nat)` 若在 `val r = f(n)` 后检查 `r == n`，检查器会给这次调用生成入口条件。同一实例可以连续调用。在 `twice` 中，第二次调用的实参是第一次实际返回值的后继，两次返回分别提供各自的等式。另一个函数也可以转交入口条件。

调用方写 `val f = make()` 再把 `f` 传给 `use` 或转交函数时，工厂的实际返回证明给出所需的登记项。若调用时传入另一个同签名实例，却仍提供 `f` 的登记证据，入口检查会拒绝该调用。[普通调用方](../../tests/fixtures/program-contracts/surface/OpenCallbackCheck.lym) · [工厂发放规则](../../prelude/lym/program/semantics/SourceFactoryEntry.lymx)

形参 `f` 和 `g` 可以各自带有返回保证。在 `both(f,g,n)` 中，`f(n)` 完成后的堆与登记表就是 `g` 的调用起点，`g` 的实参可以使用 `f` 的实际返回值。两个形参可以取自同一次工厂发放，也可以分别捕获两个不同的对象。调用方须为传入的每个实例提供相应的发放依据。普通工厂、带断言的函数和客户端可以分别编译，客户端可从已发布接口核对这些条件。[两次发放与一次复制](../../tests/fixtures/program-contracts/surface/TwoCallbackEntries.lym)

工厂的返回值可以继续是工厂。每一层的保证属于本次返回的那个句柄，实例记录当时选中的代码及捕获。调用者可以在最后一层直接声明自己的结果后件，或先用 `check` 核对同一事实。三级与四级工厂共用同一条规则。末层若只声明正常值后件，客户可以直接使用这份后件，不需要构造过程的终止承诺。转发时核对各层实际返回的句柄，调用另一家工厂后，原句柄仍可再次使用。若两个形参实际引用同一对象，写入仍反映在原对象上。[移走源码后的独立执行](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/CallbackReplyJvmTest.kt) · [快照重放](../implementation/module-artifacts.md#返回回调的发布与重放) · [普通工厂](../../tests/fixtures/program-contracts/factories/provider/factories/Layers.lym) · [独立客户端](../../tests/fixtures/program-contracts/factories/client/factoryclient/Use.lym)

证明代码也可以用 `closureCall` 指称同一次调用。`SelectedNormalEntry` 记录入口处登记表选中的工作体，`Returns` 给出实际正常返回值与后态，两者共同支持调用方的断言。异常后置条件描述实际逸出的错误及其后态。异常后件的可用形式见[异常路径](10-contracts.md#106-异常路径)。[显式使用入口证据](../../tests/fixtures/program-contracts/models/returnclient/Call.lym) · [跨两次工厂发放的依赖结果证明](../../tests/fixtures/program-contracts/models/returnclient/ClosedWord.lymx) · [错换实例的反例](../../tests/fixtures/program-contracts/rejected/exchangedcallback/Entry.lymx)

### 捕获、别名与绑定方法

后置条件可以证明结果中的引用与传入引用相同。例如 `#ensures { result.cell == target }` 允许调用方在正常分支按 `target` 的读写范围检查 `result.cell` 上的访问。用于建立身份的等式须比较引用本身。

带共享状态的回调在调用方的当前堆上执行。调用按实际句柄找到工作体和创建时捕获的对象。分配、读取和写入沿用同一堆中的对象身份与字段类型。源码无需标注堆层级。例如，普通类的字段可以保存一个只更新 `Counter` 的回调，调用该字段时，回调写入捕获的原对象。

回调可以捕获存放它的对象，并从该对象的可变字段读回句柄进行递归调用。调用时使用读取得到的实例，覆盖字段后，先前保存的句柄仍可调用。要求 `#terminating` 时，还须针对实际选中的递归调用建立终止证据。[自捕获生成器](../../tests/fixtures/program-contracts/models/lowersample/RunGenerator.lym) · [覆盖后调用已保存的实例](../../tests/fixtures/program-contracts/models/lowersample/ReplaceGenerator.lym)

运行时选中的回调可作为实参、数据字段或递归参数传递。调用按实际签名传递参数并取得结果。闭包保留它所捕获对象的身份，正常返回和抛出遵守与直接调用相同的状态规则。处理器可观察抛出前已完成的写入。

有预期回调类型时，可以绑定接收者的方法。例如 `fun bind(c: Counter): Next #nothrow = select(c).bump` 中，`Next` 为 `fun(): Nat #nothrow`。绑定时先求值 `select(c)`，保存得到的接收者。以后每次调用该闭包都会进入选中的方法，访问同一对象的当前字段。方法的可见性、重载和依赖签名在绑定处检查。要求额外的终止、纯性或访问范围保证时，须为实际方法提供相应证据。

## 8.4 无异常保证

满足调用前提后，`#nothrow` 要求所有完成的执行均正常返回。建立该保证有两种方式。

- 函数体没有异常逸出路径，例如处理器覆盖了所有可能逸出的异常。
- 对能证明终止但仍有潜在异常的执行，证明 `outcome.isOk() == true`。编译器先尝试使用已有证据，也可显式写 `#nothrow by proof { ... }`。

显式证明中，`outcome` 是对应实参与前提证据的实际 `Result`，其中 `ok` 携带源返回类型的值。形参、类型参数或命名前提不能占用 `outcome`。

**当前检查器的限制。** [普通程序函数](../../src/frontend/src/main/kotlin/lymc/elab/EffectProgramElaboration.kt)可用 `#nothrow` 声明保证，尚不接受显式的 `#nothrow by proof`。在函数内处理异常的写法见[恢复与无异常保证](10-contracts.md#恢复与无异常保证)。

在已检查的终止函数中，实际执行从同一次结果投影成功载荷。遗漏的处理分支、处理器再次抛出和无效证书仍可能留下失败路径，编译器会拒绝错误的 `#nothrow` 保证。 [成功规格](10-contracts.md#106-异常路径) · [降低与认证](../implementation/checked-exceptions.md)

返回回调的工厂可以声明 `#nothrow`。该保证约束工厂交回函数值的过程。调用返回的函数值时，按回调自身的签名检查。若回调本身也声明了 `#nothrow`，则必须在绑定时证明这项保证。[全函数类型](06-types-and-propositions.md#全函数与参数分组)还要求纯性和终止性。 [回调签名与异常上界](#回调签名与异常上界) · [入口无异常证明](../../prelude/lym/program/semantics/NormalExits.lymx)

## 8.5 普通计算与局部函数

普通 `.lym` 函数可执行无终止承诺的直接递归、`while` 和回调。具名自递归函数作为回调传递时沿用其公开签名。类型、证明和全函数中的调用须有终止保证。

通过接口取得的方法值须满足接口的全函数签名。通过类的父视图调用虚方法时，调用方使用公开槽声明的保证。 [接口声明](05-declarations.md#55-接口对象与-context) · [父视图](09-state-heap-snapshots.md#普通类的父视图)

普通计算的块内可声明 `fun local(...)` 或 `mutual { ... }`。名字从声明处到本块末尾可用于直接调用，互递归组的每个工作体都可调用组内成员。调用使用声明处已有的词法值与本次实参，参数和返回仍可依赖前面的值。捕获对象时保留同一对象身份，工作体在调用方的当前堆中读写。局部递归可以发散，局部调用的异常上界须与所在计算相容。

## 8.6 对象的局部访问契约

以下规格片段并列展示读写范围和非逃逸保证。普通程序函数可以分别声明 `#reads`、`#modifies` 和 `#noescape`。省略 `#noescape(c)` 后，调用者不能单凭读写范围推断 `c` 不会被发布。 [函数检查](../../src/frontend/src/main/kotlin/lymc/elab/EffectProgramElaboration.kt)

```lym
class Counter(var value: Nat)

fun bump(c: Counter): Unit #nothrow #noescape(c)
    #reads { c.value } #modifies { c.value }
{
    val alias = c
    alias.value = Nat.Succ(alias.value)
}
```

`#reads` 和 `#modifies` 声明 `bump` 的访问范围。`#noescape(c)` 约束 `c` 的发布。[读写范围](#87-对象字段的读写范围) · [非逃逸](#89-非逃逸契约)

普通程序创建回调时登记实际工作体和捕获。调用方使用公开保证时，证明与本次调用选中的句柄、实参和堆状态绑定。 [共同执行规则](02-language-layers.md#共同执行规则) · [回调和堆证明范围](capabilities.md)

## 8.7 对象字段的读写范围

```lym
class Cell(var value: Nat, var spare: Nat)

fun copy(dst: Cell, src: Cell): Unit #nothrow
    #reads { src.value }
    #modifies { dst.value }
{
    dst.value = src.value
}
```

直接函数、普通实例方法、有状态虚方法和程序回调可分别用 `#reads` 和 `#modifies` 声明读写范围。两者各自独立，限制本次调用对入口时已有对象的可变字段访问。

在逻辑层，[`Footprint<S>`](../../prelude/lym/program/semantics/Footprint.lymx) 是同一个世界 `S` 中的位置谓词 `PlaceAddress<S> -> Prop`。`singlePlace`、`receiverPlaces` 和 `slotPlaces` 分别选择单个位置、接收者和半开槽位区间。`footprintUnion`、`footprintIntersection`、`footprintDifference` 可组合范围，`Within`、`Disjoint` 表示包含和不相交。`placeUnion`、`receiverUnion`、`slotUnion` 证明向冻结范围加入这些位置等于取并。`aliasesOverlap` 证明两个范围各含一个地址且地址相等时，声称它们不相交会推出矛盾。集合本身不授予字段访问权限。

| 范围写法 | 允许访问的位置 |
| --- | --- |
| 省略或写 `*` | 该项不受限 |
| `{}` | 仅本次调用中新分配的对象 |
| `{c}` | 另允许 `c` 的所有直接可变字段。若 `c` 是可变数组，包含数组整体和各个槽位 |
| `{c.f}` | 另允许入口时 `c` 所指对象的字段 `f` |
| `{c.property}` | 允许逻辑属性依赖的直接可变字段 |
| `{c.contents[i]}` | 若 `contents` 直接观察一个数组字段，选取该字段的第 `i` 个槽位 |

普通类的分配只初始化新对象。对隐藏字段的构造器，生成的分配程序单独证明终止、无异常以及 `#reads {} #modifies {}`。传入已有引用并不授予访问其字段的权限，也不保证这些引用不会被新对象保存。实参求值的访问依然计入调用者的范围。[创建可变数组](../../prelude/lym/collections/array/Mutable.lym)也公开这两项空范围，客户可以据此证明原对象的字段保持。

构造后可以把新对象交给有界读写的辅助函数。例如在 `#reads {} #modifies {}` 的函数里，`val dst = Slot(7)` 之后可以执行 `update(dst)`，其中 `update` 只读写它的参数。核验直接分配时使用这次分配的实际回复。经过隐藏字段的构造器时，还要把注册表中实际选中的程序、分配结果和返回对象的地址对应起来。普通函数即使声明了空的读写范围，也可能原样返回一个入口参数，因此单凭空范围不能把它的结果当作新对象。[分配、调用及反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt)

[定长缓冲区](../../examples/program-contracts/buffer/buffers/Buffer.lym)把私有数组公开为 `contents`，用 `synced` 观察两个标记是否相等。`#modifies {b.contents[i], b.changed}` 允许更新一个槽位和一个标记，`#modifies {b.synced}` 允许更新两个标记。范围使用属性定义的全部可变输入，包含只在某个分支用到的输入。没有可变输入的属性不能用来选择位置。只有直接观察单个可变字段的属性才能继续选择下标或后续路径，避免把计算结果当作原存储。[独立客户](../../examples/program-contracts/buffer/bufferclient/Main.lym)可以在函数和回调类型里使用这些名字，仍须通过公开方法执行读取和更新。

[可变数组的范围](../../src/toolchain/src/test/kotlin/lymc/toolchain/IndexedEffectProgramTest.kt)区分接收者和单个槽位。例如 `#reads {src} #modifies {dst}` 允许从 `src` 的下标读取并写入 `dst` 的下标。两次调用仍各自需要合法下标。反过来，仅有 `#reads {src[i]}` 不能取得整个数组的快照。用 `Index` 直接读写槽位时，若要同时证明来源数组的快照保持，还需证明目标写入不会影响该快照。例如 `sameRef(src,dst) == false` 能在两个数组的长度参数不同的情况下也给出所需分离依据。

对一个数组字段的槽位写入，证明时可以把它表示成用写入前的实际数组更新该槽位，再将结果写回原字段。这样可证明同一对象的其他字段保持，包括另一个数组字段。这一逻辑等式无需在运行时复制原数组。

以客户的 `roundTrip<A: Type,m: Size>` 为例，`put(i,v)` 保证更新后的 `contents.getIndexed(i) == v`，`peek(i)` 保证返回当前下标的值且不写入。后者的空写范围可证明两次观察到的数组相同，在相同下标应用同一读取函数，便得到 `result == v`。此时客户只需写返回值后件。若中间另写一次，或第二次访问的下标可能不同，原证明就不再适用。

字段位置由对象身份和字段声明共同确定，别名或父视图可指向同一位置。因此 `copy(c, c)` 合法。每个可达执行前缀都须遵守权限，即使调用永不返回。示例中读取 `dst.spare`、写入后再恢复 `dst.spare` 都违反契约。 [对象字段与引用](09-state-heap-snapshots.md#对象字段与引用)

函数直接写入字段时，检查器也可以依据实际堆请求及位置证据，证明该次写入范围外的对象字段保持。保存的字段值来自该次读取所在的堆。若先分配对象或写入其他字段，检查器可以沿执行中的保持证据证明这次读取仍等于入口时的值。 [共同执行的字段访问](../implementation/checked-core-execution.md#认证与显示)

### 组合读写范围

`#effects(E)` 为一次调用同时指定读取和写入上界。同一组再写 `#reads`、`#modifies` 或第二个 `#effects` 会报告冲突。异常、终止和非逃逸保证仍需分别声明。

```lym
import lym.core.*
import lym.program.semantics.*

public ghost fun transfer<S: Type>(a: Footprint<S>, b: Footprint<S>): Effect<S> #transparent =
    joinEffects(readEffect(a),writeEffect(b))

public class Cell(var left: Nat, var right: Nat)
public fun transferCell(c: Cell): Nat #nothrow #terminating
    #effects(transfer([c.left],[c.right])) {
    val n = c.left
    c.right = n
    return n
}
```

这次调用可以读 `c.left`，可以写 `c.right`。改写 `c.left` 或读取 `c.right` 都会被拒绝。`#effects` 的构造器实参中，方括号列出入口时确定的实际位置，例如 `[c]`、`[a.value,b.value]` 或 `[box.store.xs[0..<3]]`。它们和单独书写的读写范围使用相同的接收者、字段、数组和下标检查。每次回调在当次入口重新确定位置。

[效果库](../../prelude/lym/program/semantics/Effect.lymx)用同一个世界 `S` 中的两个位置谓词表示 `Effect<S>`。`readEffect`、`writeEffect` 和 `editEffect` 分别允许读、写和读写。`emptyEffect()` 两项均为空。`readEffect(allPlaces())` 允许任意读取，禁止写已有位置。`joinEffects` 对两个上界分别取并。`EffectWithin` 表示逐项包含，`effectsJoinWithin` 等定理可用于证明某个合并的上界仍在给定范围内。

[签名检查](../../src/frontend/src/main/kotlin/lymc/elab/DeclaredAccessBounds.kt)在任意世界和任意地址上检查两个谓词。当前支持能展开为给定位置的并集、空集或全集的表达式。无法从公开定义确定范围时报告缺少哪一项上界。交集与差集仍可用于独立的逻辑证明。发布接口只需保留已确定的范围，客户调用时无须生成位置列表或执行规格函数。[手写与组合对照](../../tests/fixtures/program-contracts/surface/EffectBounds.lym) · [独立客户](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt)

### 回调与覆写的访问范围

回调类型也可声明范围，例如 `fun(target: Cell, n: Nat): Unit #terminating #nothrow #reads {} #modifies { target.value }`。在类型中命名形参，或引用定义处稳定绑定的对象。返回带范围的回调类型时，用括号括起回调类型。检查器按回调的范围检查函数体，在调用时把范围中的形参换成实际对象。

闭包创建时分配的对象，在后续调用入口已存在，须由回调的范围覆盖。范围随回调类型传给别名和跨模块调用者。

对连续的直接写入，也可以只在后件中给出分离条件。例如先执行 `x.cell = a`，再执行 `y.cell = b`，可证明 `#ensures { sameRef(x,y) == false -> x.cell == a }` 和 `#ensures { y.cell == b }`。第一条后件的前提只用于证明它自己的结论。它不给函数体增加写权限，也不能在其他后件中排除别名。若随后又写了 `z.cell`，第一条还需要排除 `x` 和 `z` 同址，或证明这次写仍满足结论。[连续写入、条件后件与独立重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalObservationTest.kt)

调用方可以用回调的 `#modifies {}` 证明已有字段保持，连续调用时每一步都按各自的入口和实际句柄取证。只有正常后件时不需要假设回调终止。若回调可以更新参数 `x` 所在的整个对象，要证明另一对象 `c` 的字段保持，可以使用 `sameRef(c,x) == false` 的静态前提，或在排除同址的分支中调用。仅有不同变量名不够。把同一个对象传给回调，或只限制读取范围，原证明均不再成立。[两次调用、分离与证书重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallbackContractTest.kt)

虚方法可用 `this` 或形参命名对象。覆写的范围必须落在基方法承诺的范围内，形参可改名，位置须对应。槽调用在实参求值后按公开槽范围检查调用方的许可。 [虚方法和绑定](09-state-heap-snapshots.md#虚方法和绑定)

## 8.8 数组的槽位模型

用字段中的数组调用泛型函数时，即使被调用者的写范围是参数确定的半开区间，也可以由不同分配的证据保留外层对象的字段。这个结论不会保留区间内的旧值。若写范围还包括所有者的计数字段，该字段也需要单独的保持证明。[保持、反例与重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalObservationTest.kt)

对 `MutableArray<A,n>`，读写范围可指定单个槽位 `a[i]` 或半开区间 `a[lo ..< hi]`。区间包含 `lo`，不含 `hi`，`a[hi ..< hi]` 为空。例如 `exchangeIn` 通过别名调用 `swap`，须证明两个下标都落在公开的读写区间内。 [交换两个槽位](../../examples/program-contracts/quicksort/swap/Swap.lym) · [区间内的调用](../../examples/program-contracts/quicksort/sortrange/Window.lym)

LymStdlib 的 `lym.program.array` 提供 `arraySlotLens`，以 `Index<n>` 选择不可变数组的槽位，并提供读取、更新和写后读取证明。`arraySlotOutsideWriteRangePreserved` 证明写入半开区间内的下标时，区间外的槽位保持原值。 [共同计算的回调证明](../../prelude/lym/program/semantics/IndexedWorker.lymx)

## 8.9 非逃逸契约

`#noescape(c)` 约束普通函数对运行时对象形参 `c` 的发布。对于程序回调形参 `f`，`#noescape(f)` 保护传入的句柄本身。当前检查器的限制见[局部访问契约](#86-对象的局部访问契约)。

非逃逸检查沿实际控制流核对旧堆上的写入、正常返回和逸出异常，包括入口前提失败时抛出的载荷。当其他入口引用可能与 `c` 互为别名时，经其他参数发布同样违反承诺。写入旧堆后恢复原值仍会产生一次写入。函数可声明多个受保护的形参。

### 别名与局部对象的可达性

[引用发布检查](../../src/semantics/src/main/kotlin/lymc/installation/ReferencePublication.kt)在核验程序与核心计算的对应关系时检查各个操作。对每个受保护形参，检查器从数据类型的各个构造器追踪字段，检查封闭类的存储和继承链。互不相交的封闭类仍须排除字段携带受保护引用的可能。函数值可能捕获引用，抽象类型也可能包含引用。仅凭这些类型无法排除发布。

在同一直线执行片段中，检查器可以识别[实际分配的局部对象](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt)及其直接赋值形成的别名。此时允许把受保护引用暂存在新对象的字段中。写入旧堆时仍须检查整个值，包括携带该引用的新对象。即使马上撤销写入，也无法挽回已经发生的发布。

只有经过核验的分配、字段和下标操作及纯求值延续这一判断。经过调用或控制流分支后，不能继续假定宿主仍属局部。工厂调用返回的对象也不自动取得这一保证。清空字段后再发布宿主、凭身份比较分支排除别名等程序仍可能被拒绝。抛出点和公开结果类型也须排除发布。这些检查不会向逻辑环境加入关于引用可达性的公理。

### 直接调用和方法的非逃逸保证

封闭的实例方法可用 `#noescape(this)` 保护实际接收者，也可保护显式对象形参。调用另一函数或方法时，若实参可能带出受保护对象，必须把这个对象本身交给对方承诺保护的位置。受检的局部别名保留身份。其他实参即使恰好同型，也不能替代该对象。接口保留各保护位置，导入本地快照时重新核验程序。参见[正反例和篡改检查](../../src/toolchain/src/test/kotlin/lymc/toolchain/ReferencePublicationTest.kt)。

互递归组的每个成员可以保护不同位置。例如 `first(c,n)` 保护第一项，`second(n,c)` 保护第二项，前者可以转交给后者。每个实现都按自己的签名核验。少了接收方的保证，传递便无法成立。

程序回调可以保护本次实参，也可以保护定义处已有的对象。前者写作 `fun(target: Cell): Unit #nothrow #noescape(target)`，后者写作 `fun(): Unit #nothrow #noescape(c)`。捕获和实参在绑定时与实际工作体逐项核对。调用点还须用本次传入的对象实例化保证。若外层函数保护 `c`，则即使回调不接收数据参数，也要排除通过它已经捕获的别名发布 `c`。绑定方法和函数值转换遵守同一规则。不能靠转换加强非逃逸保证。

当回调带有运行判定时，公有签名的失败载荷和私有工作体分开检查。即使工作体只接收已建立的证明，工厂也不能通过返回的回调发布受保护的对象。见[跨库执行](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt)。

带受检堆计划的虚槽不接受 `#noescape` 子句。

### 保护回调句柄

[计数示例](../../examples/program-contracts/composition/actions/Once.lym)的 `counted` 在函数上声明 `#noescape(f)`。它可以经局部别名调用 `f`，也可以把同一句柄传给另一函数承诺保护的形参。返回句柄、把句柄或携带它的对象写到旧堆、调用后先保存再恢复都会违反保证。不能借用另一形参的非逃逸保证。

当前直接调用受保护句柄时，核验器要求调用的正是该形参，回调有 `#nothrow` 和明确的写范围，且没有可能在入口失败的运行判定。需要逐个排除写范围接收者经字段或构造参数携带句柄的可能。封闭计数器只保存自然数时可写，可能保存回调的对象不满足要求。返回值的后续使用仍受检查。捕获对象的发布需另用该对象自己的非逃逸约束。非逃逸本身不限制调用次数。
