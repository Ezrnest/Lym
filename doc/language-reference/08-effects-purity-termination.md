# 8. 函数效果、纯性与终止性

普通 `.lym` 函数可以使用对象、抛出异常或持续运行。即使没有终止承诺，函数体也须通过类型、调用前提和已声明契约的检查。普通 `while` 或直接自递归可按受检的程序步骤执行。成功后置条件约束实际正常退出，单独声明它不要求每次调用都能返回。

函数接口可分别承诺三件事。`#pure` 限制可观察的外部状态和效果，允许经检查封闭的私有工作区。`#terminating` 要求在前提成立时有限退出，出口可以是正常值或语言异常。`#nothrow` 约束逸出异常。`#total` 同时要求三项保证，可选的 `.lymx` 函数和裸函数箭头按这一标准检查。 [源码后缀](04-source-files-packages.md#源码后缀)

在 UCS 目标设计中，Effect 是可调用契约的结构化投影。高阶接口可对回调的效果上界参数化，终止等保证仍按实际执行建立。 [效果多态设计](../roadmap/unified-contract-system.md#效果是可参数化的契约投影)

本章给出效果与终止的语言规则。各类回调的源码检查、执行和证明覆盖见工具链支持表。 [当前工具链范围](capabilities.md)


无参全函数值写作 `fun(): A #total`，可传入 `{ -> e }` 或符合该签名的具名函数。在工厂返回函数值的情况下，`val f = obtain()` 取得返回的函数，`f()` 才调用它。全函数调用可以用作依赖类型的索引。声明 `#pure #terminating #throws E` 的无参回调有正常和异常两个出口，调用方按真实出口执行后续代码。

## 8.1 结构递归

```lym
fun add(a: Nat, b: Nat): Nat #total = when (a) {
    case Zero => b
    case Succ(previous) => Succ(add(previous, b))
}
```

使用结构递归时，递归调用必须沿归纳构造器字段下降。参数、索引、层级和 uniform 约束仍需满足；变化的非结构参数和 requires 证明逐次检查。局部别名不能把原输入、外来同类型值或任意计算伪装成更小的构造器字段。

普通非虚实例方法可以用 `this.method(smaller)` 表达自身的结构递归。调用按普通成员规则选择重载，使用实际求值的接收者，并核对参数的下降证据。只声明 `#nothrow` 时，递归仍可经运行续体执行，该声明没有提供终止保证。

消去器的递归假设表达普通核心递归；源码数据调用有独立激活边界。两次源码调用分别执行，一次调用后保存为 val 则复用该结果。见 [共享](../implementation/checked-source-sharing.md)。

`lym.math.nat.recursion` 提供普通 checked 函数 `natStrongRec`。它向步骤函数传入递归回调；对任意计算得到的 `smaller`，调用方须提供 `natLe(Succ(smaller), current)`，才能得到该索引上的依赖结果。库先对自然数上界做结构递归，构造严格序的 `AccessibilityTree`，再调用一般的 `wellFoundedRec`。 `natStrongRecRelated` 从一般的 `wellFoundedRecRelated` 得出。

`lym.logic.wellfounded` 的普通函数 `wellFoundedRec` 接收当前值、该值的 `ghost` 可达性见证和递归步骤。当前值是普通形参，递归步骤可使用它计算。每次调用递归回调都要给出实际两个索引之间的下降证明，返回值可依赖较小索引。构造器上的展开方程由 `wellFoundedRecStep` 证明。 [库定义](../../prelude/lym/logic/wellfounded/Accessibility.lymx) · [用户关系示例](../../examples/fixtures/checked-well-founded-recursion.lym)

普通顶层函数可写 `#decreases (x, relation, witness)`。`x` 是一个值形参，`relation(smaller, current)` 是其类型上的下降命题。载体类型和关系在递归调用间固定，返回类型仍可依赖实际形参。`witness` 在入口处检查为 `AccessibilityTree<A, relation, x>`，当前参考定义沿这棵树取得子树。每个直接自调用用实际实参检查下降及 `#requires`。需要补充下降证据时可在调用前使用 `check { relation(smaller, current) } by proof { ... }`。 [用户关系及递归契约](../../examples/fixtures/checked-well-founded-recursion.lym)

`lym.logic.wellfounded.product` 的 `ProductDecrease` 要求两个分量都下降。给定两个分量在当前值上的 `AccessibilityTree`，`productAccessibility` 构造积关系的见证。 [积关系定义](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/logic/wellfounded/product/Basic.lymx)

`lym.logic.wellfounded.lexicographic` 的字典序允许首分量下降时任意改变次分量，首分量相等时要求次分量下降。`lexicographicAccessibility` 接受两个分量的可达性树生成器和首分量的等式判定。执行由已检查的等式判定选择分支，关系证明用于核验该分支的下降。 [字典序定义](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/logic/wellfounded/lexicographic/Basic.lymx)

普通顶层函数可写 `#decreases { measure }`。度量在形参和前提的作用域内检查为 `Nat`。每次直接自调用都用实际实参实例化度量与 `#requires`，证明 `natLe(Succ(子调用度量), 当前调用度量)`。下降证据可来自当前分支的局部事实或 `check`。递归保持类型参数与层级。编译器用源码库的 `natStrongRec` 和等式传输构造核心项。例如，归并排序的两半分别携带长度下降证明。

有状态的直接自递归可以使用结构下降、自然数度量或 `#decreases (x, relation, witness)`。后一种写法允许作者指定记录上的关系，例如按游标 `Pair<Nat,Bool>` 的第一分量下降。入口核验这次实参的可达性见证，每个实际递归边要证明新旧游标满足该关系。完成证明和访问范围证明分别对同一登记行、实际调用及到达的堆归纳。抛出异常时保留此前的写入。 · [完成规则](../../prelude/lym/program/semantics/MeasuredGroup.lymx) · [前缀权限](../../prelude/lym/program/semantics/GroupDataAccess.lymx)

同一文件内可以用 `mutual { ... }` 分组。每个成员声明返回类型和函数体。组内调用先按实际参数检查被调函数的 `#requires`。承诺终止的组中，每个成员还须声明 `#decreases { ... }`，靠前成员的阶段较高。调用较低阶段时，`Nat` 度量可保持相同或变小。调用同阶段或较高阶段时，度量必须变小。

```lym
mutual {
    fun first(n: Nat): Nat #decreases { n } = second(n)
    fun second(n: Nat): Nat #decreases { n } = when (n) {
        case Zero => Zero
        case Succ(previous) => Succ(first(previous))
    }
}
```

组内递归直接点名被调成员并传齐参数。纯函数的组内调用可使用显式结果数据表达错误，核心以 `度量 × 组大小 + 阶段` 作强归纳。有状态成员可以采用不同的参数和依赖结果类型；实际调用须选中本组安装的工作体并带入它需要的堆位置。调用者在该次正常或异常出口产生的堆上继续。每条递归边分别核对下降、入口前提及公开访问范围。例如排序的第二个子区间可以使用分区返回后已证的边界。[纯递归下降](../../prelude/lym/math/nat/recursion/PhaseRank.lymx) · [有状态互递归](../../examples/modules/hybrid-computation/surface/MeasuredHeapPeers.lym) · [两次实际子区间调用](../../examples/modules/hybrid-computation/quicksort/src/sortengine/Sort.lym)

固定类参数的 `#nothrow` 虚方法在构造时登记工作体。`this.method(...)` 在当前堆中按接收者身份选中覆写，`super.method(...)` 按词法选择父实现，两种调用共享同一接收者。父实现的动态调用仍可选中该接收者的覆写。承诺终止的虚递归须在实际调用边上检查下降或阶段约束，并保持所声明的读写范围。 · [终止性验收](../roadmap/unified-contract-system.md)

通过父视图保存的 `val put = base.put` 绑定当时的接收者。覆写方法可以先计算并保存局部实参，再以 `super.put(advanced, ...)` 调用父实现。该调用沿用原对象，独立客户端可在正常路径使用绑定方法的公开后件，在异常路径观察该对象在抛出前的写入。绑定方法的写权限也随原接收者确定。[提供方、独立客户及反例](../../examples/modules/object-contracts/README.md)

### 终止见证

在共同执行规则中，对间接递归按自然数归纳时，可以用 `descendingReturns` 证明每个输入均返回指定结果并到达指定后态。后继分支须先给出一段实际执行前缀，到达较小计算、它的入口状态及调用方等待结果的续体。归纳假设给出这次调用的返回值与后态；续体从该状态继续。递归生成器模型的前缀逐步读出槽、进入登记的回调、读取并增加计数器，再把构造结果的续体压栈。普通源码生成器的安装前缀还须证明，实际读回的句柄选择了满足这条归纳规则的工作体。[共同执行的归纳规则](../../prelude/lym/program/semantics/PrefixCompletion.lymx) · [生成器的证明](../../examples/modules/hybrid-computation/src/cycle/Generator.lymx)

普通 `generate<A>(seed,n)` 的返回证据覆盖全部源码实参及入口表中任意合法的初始登记表和堆。`completedEntryTerminates` 将实际完成的执行与同一链接机器的单步确定性组合，证明从该入口状态出发的每条执行路径都有限。正常返回或异常退出由原执行证据给出。若把这个工作体放进调用方的代码表，公开 `#terminating` 承诺还须覆盖实际选择的代码、登记许可和状态。仅有代码与槽位的对应关系时，登记策略仍可禁止创建闭包。 · [入口终止规则](../../prelude/lym/program/semantics/EntryTermination.lymx) · [登记反例](../../examples/modules/hybrid-computation/src/validityexample/DeniedRegistration.lymx)

`#decreases (x, relation, witness)` 中的见证和 `#decreases { measure }` 中的度量用于编译期终止检查。编译器核验入口见证及每次调用在实际递归实参上的下降证明。编译后的递归按源码顺序求值数据实参，`mutual` 的组内调用进入已检查的成员。参考定义保留度量、见证和子树的计算，用于逻辑归约与核验。若函数体也用同一表达式计算数据，该处按源码求值。 [Ghost 与执行转换](18-erasure-semantics.md)

`AccessibilityTree` 仍是 `Type` 中的归纳类型。树作为 `wellFoundedRec` 的终止见证时在编译期使用。递归步骤在运行期接收实际索引，回调用更小的实际索引继续执行。作为普通数据构造、传递或匹配的树按普通数据处理。 [可达性树与良基递归](../../prelude/lym/logic/wellfounded/Accessibility.lymx)

有限遍历将终止见证保存在 `ghost` 位置。见证与本次选定的迭代器和起始游标关联，取项函数须在被终止性保证覆盖的路径上结束。`for` 在每次迭代中用实际游标取一项，沿实际回边继续或退出。数组长度、游标、改变遍历行为的限额和循环体读取的进度都属于运行数据。终止见证及其专用计算用于编译期检查。 [阶段规则](18-erasure-semantics.md#ghost-形参与字段)

## 8.2 局部状态与循环

局部 `var` 通过不可变核心状态传递实现。普通 `.lym` 函数可执行无下降量的 `while`。承诺 `#terminating` 时须给出 `Nat` 下降量，并检查守卫及循环体的终止性。已声明的不变式在进入时成立并在每条回边保持，显式下降量在每条回边严格下降。有限 `for` 自然耗尽时可用源码 runner 的完整遍历规律。

循环 `#decreases` 描述本层循环的下降义务。内层循环拥有独立的终止性检查，其正常退出证据可用来证明外层下降。 [循环](../implementation/checked-while.md)

编译后的循环按实际守卫、迭代数据和循环体推进，并保留源码的回边和退出。仅用于核验的循环不变式、下降证明和终止见证留在编译期。程序用于实际步进的状态和迭代预算进入运行表示。 [循环定义与定理](../../prelude/lym/program/loop/Basic.lymx)

普通 `.lym` 的 `#terminating` 函数可以在可证明终止的循环中读写对象。每个有状态被调函数都须提供已检查的终止保证。有限 `for` 可使用 `Traversal`、`TraversalWithLaws` 或 `SpecifiedTraversal`。例如，取项函数已检查为全函数的迭代器可以用 `take(k)` 构造最多交付 `k` 项的有限遍历。

对 `for (i in xs.indices)` 中依赖堆的更新，一轮从上一轮产生的真实堆开始。空数组只执行循环前的计算。某轮写入再抛出时，外层处理器能看到这次写入；后面的元素不会执行。数组长度可由调用者在运行时给出，正常与异常出口都使用实际索引对应的回调。[逐轮执行与异常](../../prelude/lym/program/semantics/traversal/FoldRuns.lymx) · [带位置的有限遍历](../../prelude/lym/program/iteration/TraversalLaws.lymx)

## 8.3 错误类型与调用

`Error` 和以 `Error` 结尾的类型名保留给容量限制、内存耗尽等系统资源错误。宿主在语言异常机制与形式化模型之外报告这类错误。源码可处理的失败类型用 `Failure`、`ReadFailure`、`ParseFailure` 等名称。这项命名约定同时适用于 `#throws` 声明的异常类型和 `Result` 的失败类型。

普通 `.lym` 函数默认允许 `RuntimeException` 及其子类逸出。`fun read(flag: Bool): Bool #throws ReadFailure` 在此基础上允许 `ReadFailure` 及其子类。`#throws { ReadFailure, FormatFailure }` 可增加多种业务异常。每种类型都须为 `Exception` 或其子类，类型别名依据定义相等性归并。声明决定调用者所见的错误上界，直接执行与带状态的可继续执行遵循相同规则。逸出类型须能由签名中的参数表达并满足可见性规则，每条失败路径都检查其错误类型是否在上界内。 [throw 与 try/catch](07-expressions-statements.md#712-throw-与-trycatch)

`lym.core.Exception(message: String)` 是标准异常根类。它的子类 `RuntimeException` 包含 `IllegalArgumentException`、`IllegalStateException`、`ArithmeticException`、`IndexOutOfBoundsException` 和 `ArrayIndexOutOfBoundsException`。业务异常通过继承 `Exception` 或 `RuntimeException` 声明。归纳数据仍可作为 `Result<A,E>` 的失败值。处理器 `case failure: IndexOutOfBoundsException` 也捕获数组越界，可通过 `failure.message` 读取消息。Kotlin 使用对应的 JVM 异常类传递同一对象。动态调用 `int32DivRem` 或 `int64DivRem` 检出零除数时抛出 `ArithmeticException`。 [异常类型定义](../../prelude/lym/core/RuntimeException.lymx) · [异常表示](../implementation/checked-exceptions.md#错误接口与表示)

调用表达式的错误还包括实际参数的错误和缺少证据的 `#requires` 判定失败。默认失败类型为 `RuntimeException`，定制类型来自该前提的 `else throw`。已有证明可以排除相应失败路径。 [前提的静态证据与运行时判定](10-contracts.md#101-requires)

裸箭头 `Bool -> Bool` 表示 total 映射。具名函数和绑定方法须凭公开接口取得三项保证。编译器也检查 lambda 的函数体，按相同规则处理括号内实参和尾随 lambda。传递别名、少传参数和接口投影都会受到同一边界约束。

当形参与返回类型相符、纯性和终止性满足目标签名时，回调的实际异常集合须为目标上界的子集。例如，`fun(Bool): Bool #throws { ReadFailure, WriteFailure }` 可以接收只声明 `#throws ReadFailure` 的 `Bool` 回调，也可以接收不抛异常的 total 映射。适配保留正常结果和异常的实际载荷。

将普通函数、普通方法或有作用的 lambda 用作回调时，由接口或局部类型标注提供程序回调签名。已有程序回调的别名保留原签名。

带状态的回调可写 `fun(Nat): Unit #nothrow`，加上 `#terminating` 才向调用者保证终止。省略 `#nothrow` 时允许 `RuntimeException` 逸出，`#throws E` 可增加业务错误。结果若依赖实参，可写 `fun(n: Size): Array<Nat, n> #terminating #nothrow`。传入的 lambda 按接口检查，可以写在括号内，也可作为尾随实参。同时声明 `#pure` 和 `#terminating` 的函数在每次调用中封闭自己的私有状态，正常值和声明的错误都可用于接续调用方的计算。

带异常的纯终止函数能为其私有计算发布可归约的成功值或实际异常。投影的证明绑定原工作体、入口堆以及两种出口。若实参或局部闭包捕获已有对象，私有分配须避开它们的身份。对可能在不透明数据中保留的身份，检查器在任意传入堆上核验同一个结果。调用者的处理器仍可读到调用前已有的私有状态。自动生成该投影现覆盖无需安装其他工作体且无外部入口堆前提的函数。其他入口可继续按其公开的计算契约接受检查。

若一个纯终止回调接收多个对象，它可以比较任意两个实参、比较实参与捕获、返回比较结果或抛出其中一个对象。调用方可以在处理器中继续比较实际异常与先前保存的对象。传入两个新对象时，证明同时关联两个身份。把同一对象传两次时，两处实参沿用同一关联。捕获界、名称关联和完成证明都在编译时擦除。[多实参与别名](../../examples/modules/hybrid-computation/surface/FreshArguments.lym) · [捕获与转发](../../examples/modules/hybrid-computation/surface/NativeCaptureSupport.lym)

当函数经回调形参承诺终止时，调用方须能提供该句柄的登记凭证。把句柄取别名、连续调用或转发给另一个函数时，凭证随当前登记表的增长传递。在实际调用处，凭证给出每个可达前缀的进展及该次调用的终止证明，两者共同给出正常或异常的有限出口。弱回调不能替代承诺终止的实参。[登记凭证与完成定理](../../prelude/lym/program/semantics/callable/ReceiptCompletion.lymx)

共同执行入口已经能从一次实际完成的执行证明该入口在相同初态和实参下终止。普通局部绑定中的 `fun(Nat): Nat #terminating #nothrow` 还需要一份可以随闭包传递的终止契约。当前编译器在该类型标注处报告缺少受检契约。[入口终止规则](../../prelude/lym/program/semantics/EntryTermination.lymx) · [当前程序逻辑范围](capabilities.md)

回调类型中的 `#ensures` 约束本次调用的正常返回值。例如下面的工厂返回一个承诺保留实参的一元闭包。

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

编译器在发布工作体时检查该谓词。把工厂体改成 `{ n -> 0 }` 会因无法证明任意实参都等于返回值而被拒绝。带保证的闭包可以存入字段，复制或赋给 `Plain` 都保留同一个已登记实例及其捕获。公开返回类型仍为 `Nat`。给要求 `Id` 的字段赋值时，提供的闭包必须具有相应保证。

闭包的正常返回保证可以引用前面的实参。例如，工厂发放的回调接收长度和两个同长度数组，保证返回第三个实参。调用方把两个数组交换后，即使类型仍然相同，原来的返回断言也无法通过。[依赖参数与返回保证](../../examples/modules/hybrid-computation/surface/DependentReturnLaw.lym)

闭包可以先执行堆请求再证明返回值。例如工厂返回的闭包先执行 `cell.value = n`，再返回 `n`，即可证明 `result == n`。检查器沿受检工作体的续体对任意原生回复证明该谓词。若先写入零，再把读回的值作为结果，同一保证会被拒绝。有异常出口时，检查器可按实际分支证明正常返回值的保证。例中 `proceed` 为真时返回 `true`，为假时在共享对象上写入 29 并抛出该对象。[带异常的工厂](../../examples/modules/hybrid-computation/surface/GuardedValueLaw.lym)

若工作体调用一个只声明返回类型的回调，续体须对该类型的任意返回值证明自己的保证。工厂中的 `observeThenEcho` 允许该调用写入共享单元，随后返回自己的实参。要使用特定位置写后读的等式，还需证明该堆的读写规则。谓词可以引用实际捕获的值，也可以引用只出现在规格里的工厂参数。后者随证明实例化，运行中的闭包只保存执行所需的捕获。输入和依赖结果可以处于不同层级。契约以能容纳两者的层级说明返回保证，去掉保证后仍可按原参数和结果类型调用同一个实例。捕获也可处于更高层级。[普通工厂](../../examples/modules/hybrid-computation/surface/StoredValueLaw.lym) · [跨层级的返回值与调用方](../../examples/modules/hybrid-computation/surface/MixedRankReturn.lym) · [返回条件与可靠性证明](../../prelude/lym/program/semantics/ValueConditions.lymx)

创建时检查实际捕获下的依赖签名与公开签名相等。普通函数 `use(f: Id,n: Nat)` 若在 `val r = f(n)` 后检查 `r == n`，检查器会给这次调用生成入口条件。同一实例可以连续调用。在 `twice` 中，第二次调用的实参是第一次实际返回值的后继，两次返回分别提供各自的等式。另一个函数也可以转交入口条件。调用方写 `val f = make()` 再把 `f` 传给 `use` 或转交函数时，工厂的实际返回证明给出所需的登记项。若调用时传入另一个同签名实例，却仍提供 `f` 的登记证据，入口检查会拒绝该调用。[普通调用方](../../examples/modules/hybrid-computation/surface/OpenCallbackCheck.lym) · [工厂发放规则](../../prelude/lym/program/semantics/SourceFactoryEntry.lymx)

形参 `f` 和 `g` 可以各自带有返回保证。在 `both(f,g,n)` 中，`f(n)` 完成后的堆与登记表就是 `g` 的调用起点，`g` 的实参可以使用 `f` 的实际返回值。两个形参可以取自同一次工厂发放，也可以分别捕获两个不同的对象。调用方须为传入的每个实例提供相应的发放依据。普通工厂、带断言的函数和客户端可以分别编译，客户端可从已发布接口核对这些条件。[两次发放与一次复制](../../examples/modules/hybrid-computation/surface/TwoCallbackEntries.lym)

数组闭包先执行 `arr[1] = value` 再返回 `arr[1]` 时，可以声明 `#ensures { result == value }`。检查器将实际工作体与同一堆位置的两次操作核对。写入的回复确定本次访问的有效引用，随后在更新后的堆上读取。调用方可用该实例的返回保证证明 `reply == value`，包括从工件恢复的工厂和调用方。换一个数组或下标，就须另证两次访问之间的关系。仅有请求回复的唯一性无法推出写后读等式。[源码工厂与调用](../../examples/modules/hybrid-computation/surface/SlotReadBack.lym) · [与实际登记和调用相连的证明](../../prelude/lym/program/semantics/LinkedProjectedValue.lymx) · [丢弃写入的确定性解释器](../../examples/modules/hybrid-computation/src/heapcontracts/DiscardedWrite.lymx)

工厂的返回值可以继续是工厂。每一层的保证属于本次返回的那个句柄，实例记录当时选中的代码及捕获。调用者可以在最后一层直接声明自己的结果后件，或先用 `check` 核对同一事实。三级与四级工厂共用同一条规则，依赖接口和执行库可分别恢复。若两个形参实际引用同一对象，写入仍反映在原对象上。[普通工厂](../../examples/modules/hybrid-computation/factories/provider/factories/Layers.lym) · [独立客户端](../../examples/modules/hybrid-computation/factories/client/factoryclient/Use.lym)

证明代码也可以用 `closureCall` 指称同一次调用。`SelectedNormalEntry` 记录入口处登记表选中的工作体，`Returns` 给出实际正常返回值与后态，两者共同支持调用方的断言。异常后置条件描述实际逸出的错误及其后态，自动证明 `#ensures throws` 仍待接入。[显式使用入口证据](../../examples/modules/hybrid-computation/src/returnclient/Call.lym) · [跨两次工厂发放的依赖结果证明](../../examples/modules/hybrid-computation/src/returnclient/ClosedWord.lymx) · [错换实例的反例](../../examples/modules/hybrid-computation/rejected/exchangedcallback/Entry.lymx)

后置条件可以证明结果中的引用与传入引用相同。例如 `#ensures { result.cell == target }` 允许调用方在正常分支按 `target` 的读写范围检查 `result.cell` 上的访问。用于建立身份的等式须比较引用本身。

带共享状态的回调在调用方的当前堆上执行。调用按实际句柄找到工作体和创建时捕获的对象。分配、读取和写入沿用同一堆中的对象身份与字段类型。源码无需标注堆层级。例如，普通类的字段可以保存一个只更新 `Counter` 的回调，调用该字段时，回调写入捕获的原对象。

回调可以捕获存放它的对象，并从该对象的可变字段读回句柄进行递归调用。调用时使用读取得到的实例，覆盖字段后，先前保存的句柄仍可调用。要求 `#terminating` 时，还须针对实际选中的递归调用建立终止证据。[自捕获生成器](../../examples/modules/hybrid-computation/src/lowersample/RunGenerator.lym) · [覆盖后调用已保存的实例](../../examples/modules/hybrid-computation/src/lowersample/ReplaceGenerator.lym)

运行时选中的回调可以作为实参、数据字段或递归参数传递。Kotlin 后端以普通函数值调用它，按实际签名传参并接收结果。回调捕获原来的 JVM 引用。正常返回和原生异常都遵循与直接调用相同的写入语义，异常处理器可观察抛出前已完成的写入。需要栈安全的递归控制由递归体处理，普通调用接口使用同步函数类型。

有预期回调类型时，可以绑定接收者的方法。例如 `fun bind(c: Counter): Next #nothrow = select(c).bump` 中，`Next` 为 `fun(): Nat #nothrow`。绑定时先求值 `select(c)`，保存得到的接收者。以后每次调用该闭包都会进入选中的方法，访问同一对象的当前字段。方法的可见性、重载和依赖签名在绑定处检查。要求额外的终止、纯性或访问范围保证时，须为实际方法提供相应证据。

显式返回 `Result<A, E>` 的函数按普通数据类型检查。调用方可以保存、返回或匹配该值。`Result.err` 构造本身不会启动异常传播。类型、命题、证明和透明顶层 `val` 的计算要求被调接口具备 `total`。 [Result](../stdlib/result-data.md)

## 8.4 无异常保证

`#nothrow` 保证满足 `#requires` 的调用没有语言级异常逸出。函数体无逸出路径时可直接建立该保证，例如处理器覆盖全部会逸出的错误。对于已能证明终止且仍有潜在错误的执行，须证明结果满足 `outcome.isOk() == true`。编译器尝试用已有证据关闭目标，也可显式写 `#nothrow by proof { ... }`。在该 proof block 内，`outcome` 是当前参数和前提下的实际 `Result`，其中 `ok` 携带源返回类型的值。显式证明作用域中的形参、类型参数或命名前提不能占用 `outcome`。

普通 `#nothrow` 入口可以完整捕获回调抛出的异常。递归回调先把共享计数从 38 改到 40，再把 40 放进异常对象。处理器从别名和异常对象分别读到 40。编译器为该入口证明，每次完成的执行都正常返回。证明使用本次调用的登记表和退出状态，允许回调持续运行。当前支持同一执行中采用同一内部异常载荷的工作体。[普通递归回调与处理器](../../examples/modules/hybrid-computation/surface/RecursiveArguments.lym) · [入口无异常证明](../../prelude/lym/program/semantics/NormalExits.lymx)

返回回调的工厂可以声明 `#nothrow`。独立编译的调用方可以凭工厂的公开证明转交这个句柄。随后调用句柄时须满足回调自己的异常规格。例如 `make(cell)` 正常交回一个 `Action`，而 `Action` 的调用可以抛出 `Failure`。工厂的终止保证还须证明本次登记能够完成。[工厂源码](../../examples/modules/hybrid-computation/surface/RecoverCallback.lym)

在已检查的终止函数中，实际执行从同一次结果投影成功载荷。遗漏的处理分支、处理器再次抛出和无效证书仍可能留下失败路径，编译器会拒绝错误的 `#nothrow` 保证。 [成功规格](10-contracts.md#106-异常路径) · [降低与认证](../implementation/checked-exceptions.md)

## 8.5 当前边界

普通 `.lym` 入口的可继续执行覆盖直接自递归、`while` 和程序回调。具名自递归函数可以按公开签名传给普通回调接口。调用可以跨模块，并支持依赖返回类型和逐次实参前提。成功退出检查 `#ensures`，调用者可在成功路径使用该次返回的事实。若错误逸出，调用者可捕获实际错误并从当时的堆继续执行。类型、证明和全函数拒绝可能发散的调用。

承诺 `#terminating` 的递归每次检查下降及实际前提。直接调用按公开的纯性和终止性保证检查。接口实现须满足接口方法的保证，调用方按公开接口调用和转换方法值。实例可提供更窄的错误类型，调用者按接口声明处理错误。程序员通过实参或闭包共享对象，调用接续当时的状态。 [接口方法](../implementation/checked-interface-laws.md) · [堆与快照](09-state-heap-snapshots.md)

普通计算的块内可声明 `fun local(...)` 或 `mutual { ... }`。名字从声明处到本块末尾可用于直接调用，互递归组的每个工作体都可调用组内成员。调用使用声明处已有的词法值与本次实参，参数和返回仍可依赖前面的值。捕获对象时保留同一对象身份，工作体在调用方的当前堆中读写。局部递归可以发散，异常上界须与所在计算一致。当前语法支持直接调用局部函数。

## 8.6 对象的局部访问契约

```lym
class Counter(var value: Nat)

fun bump(c: Counter): Unit #nothrow #noescape(c)
    #reads { c.value } #modifies { c.value }
{
    val alias = c
    alias.value = Nat.Succ(alias.value)
}
```

`#reads` 和 `#modifies` 声明 `bump` 的访问范围。`#noescape(c)` 约束 `c` 的发布。[读写范围](#87-对象字段的读写范围) · [非逃逸](#89-非逃逸契约) · [私有工作区设计](../roadmap/value-reference-semantics.md#快照冻结与私有工作区)

普通程序创建回调时登记实际工作体和捕获。调用方使用公开保证时，证明与本次调用选中的句柄、实参和堆状态绑定。 [共同执行规则](02-language-layers.md#共同执行规则) · [现行回调和堆证明范围](capabilities.md)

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

`#reads` 和 `#modifies` 分别限制函数对入口已有对象的可变字段读取和写入。每一项可独立省略，省略或写 `*` 表示该项不受限。`{}` 允许访问本调用新分配的对象，`{c}` 还允许访问 `c` 的所有直接可变字段。`{c.f}` 以入口时的对象身份及 `f` 的字段声明确定位置，父视图和别名可引用同一位置。`copy(c, c)` 合法。访问 `dst.spare` 或先写入再恢复 `dst.spare` 都违反示例的契约。

函数直接写入字段时，检查器也可以依据实际堆请求及位置证据，证明该次写入范围外的对象字段保持。保存的字段值来自该次读取所在的堆。若先分配对象或写入其他字段，检查器可以沿执行中的保持证据证明这次读取仍等于入口时的值。 [共同执行的字段访问](../implementation/checked-core-execution.md#认证与显示)

回调类型也可声明范围，例如 `fun(target: Cell, n: Nat): Unit #terminating #nothrow #reads {} #modifies { target.value }`。在类型中命名形参，或引用定义处稳定绑定的对象。返回带范围的回调类型时，用括号括起回调类型。检查器按回调的范围检查函数体，在调用时把范围中的形参换成实际对象。闭包创建时分配的对象，在后续调用入口已存在，须由回调的范围覆盖。范围随回调类型传给别名和跨模块调用者。

直接函数、普通实例方法、有状态虚方法和程序回调可以声明范围。虚方法可用 `this` 或形参命名对象。只访问 `this.count` 时，范围可以只含 `this.count`。即使赋值后恢复原值，该赋值也需要写入许可。覆写的范围必须落在基方法承诺的范围内，形参可改名，位置须对应。槽调用在实参求值后按公开槽范围检查调用方的许可。`super` 调用使用选定父实现的契约。

模块工件将摘要绑定到对应的受检函数体。源码检查跟随控制流核对每次字段访问，参考认证按分配位置和已注册的名义字段视图核对实际请求、后堆及退出值。 [字段证据](../implementation/checked-core-execution.md#保留分配位置的堆视图) · [共同交付要求](../roadmap/README.md#共同交付要求)

普通接口的非纯方法可以声明读写范围，并由类或命名 `object` 实现。方法范围可命名实际参数，也可命名接口中先声明的稳定 `context val`，例如 `#modifies { target.value }`。字典中的受检方法绑定实际实现，调用方从选中的字典取得 `target`，据此核对调用的范围。实现须满足接口范围，公开前提须足以建立实现所需的前提。经过另一个字典调用时，需要证明它的实际访问对象同样在调用方允许的范围内。

## 8.8 数组的槽位模型

`arraySlotLens` 以 `Index<n>` 选择槽位。它以长度为 `n` 的不可变数组为内容，提供对该槽位的读取、更新和写后读取证明。`arraySlotOutsideWriteRangePreserved` 证明写入半开区间内的下标时，区间外的槽位保持原值。 [槽位投影](../../prelude/lym/program/array/Slots.lymx) · [共同计算的回调证明](../../prelude/lym/program/semantics/IndexedWorker.lymx)

## 8.9 非逃逸契约

`#noescape(c)` 约束普通函数对运行时对象形参 `c` 的发布。检查器跟随实际控制流，核对旧堆上的写入、正常返回和逸出异常，包括入口前提失败时抛出的载荷。当其他入口引用可能与 `c` 互为别名时，经其他参数发布同样违反承诺。写入旧堆后恢复原值仍会产生一次写入。函数可声明多个受保护的形参。

带终止契约的有状态互递归组可保护各自的不同形参位置。例如第一个成员保护第一项 `c`，第二个成员保护第二项 `box` 时，前者可调用 `second(n,c)`。每条组内调用将本次实参同目标成员承诺保护的位置对应，每个成员的全部出口及可观察写入均需履行承诺。去掉第二个成员的保护条件会在调用处被拒，直接返回所保护的对象则在该出口被拒。

对封闭类对象，若它与每个受保护对象身份均不同，且实际布局的字段与捕获均无法携带引用，便可证明其独立。身份不同可由比较的分支证据证明，也可由互不重叠的类继承关系确定。含引用的字段仍须核对可达关系。

检查保留本次调用中已分配对象的可达关系。局部对象可暂存受保护引用，返回值和外部写入仍须遵守非逃逸约束。闭包返回时同样检查其捕获。访问范围继续由 `#reads` 和 `#modifies` 分别约束。直接调用可按实际实参使用与受检函数体绑定的非逃逸摘要，模块工件恢复核对同一绑定。 [非逃逸设计与后续工作](../roadmap/long-term.md#共享状态的规格与证明)

对尚未发布的局部分配，检查器从受检初始化结果记录各可变字段和稳定内容的可达关系。后续写入更新实际选中字段的关系。即使引用来自初始化，只要经实际字段清除后其余字段和稳定捕获均独立，就可发布对象。对外部已可观察对象的写入在发生时接受发布检查。

程序回调用具名形参声明同样的保证，例如 `fun(target: Cell): Unit #terminating #nothrow #noescape(target)`。回调类型也可以保护定义处的稳定对象绑定。检查器按该签名核对回调实现，调用时以实际实参和捕获对象的身份核对保证。保证随可调用类型通过别名、返回值和跨模块调用传递。适配为承诺更强保证的类型时也须核验对应条件。

封闭的实例方法可用 `#noescape(this)` 保护实际接收者，也可保护显式对象形参。直接方法调用用实际接收者及实参核对保证。绑定方法时，可通过类型中的 `#noescape(c)` 保留对已绑定接收者 `c` 的承诺。方法值仍携带该引用，返回方法值时须遵守当前调用的非逃逸约束。

有状态虚方法的覆写须按形参位置保留公开的非逃逸条件，`super` 调用使用选定父实现的保证。

带堆请求的引用协议方法可保护实际接收者或对象形参。协议适配核对实际实现的保证。通过协议调用时，调用方可将该保证与方法的前提、后置条件、范围和异常上界一同使用。

发布结构化字典时，检查器核对实际运行字段以及方法值保留的引用。与受保护对象无关的字典仍可返回。如果字典方法保留了该对象作为接收者，返回整个字典也会发布该引用。
