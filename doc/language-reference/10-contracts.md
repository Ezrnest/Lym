# 10. 函数契约与循环义务

普通函数和 `total` 函数共用契约检查。契约约束实际函数体，调用者按实际前提和成功结果使用已检查的证据。

本章规定现行函数契约与循环义务。内置契约统一使用 `#` 子句。具名规格、契约合成和契约多态由统一设计页维护。 [现行语法](14-ebnf.md) · [统一契约系统](../roadmap/unified-contract-system.md)

程序契约量化共同执行的前缀和实际完成。成功与异常各自使用该出口的结果和后堆。字段或数组的保持性质约束同一个位置在本次执行中的观察。部分正确性允许执行持续进行，终止承诺需要为合法执行提供终止证据。普通源码的自动证明正在迁移。 [共同执行规则](02-language-layers.md#共同执行规则)

## 10.1 requires

```lym
fun keep(flag: Bool): Bool
    #requires (accepted) { flag == true }
= flag
```

普通函数中允许动态判定的 `#requires` 在声明处绑定可执行的判定。布尔条件必须是纯、终止且无异常的表达式，其证据类型为该条件等于 `true`。命题条件须有相应的 `Decidable<P>`，与 [命题作为条件](#命题判定) 使用同一套解析规则。一般数学假设可以写成普通证明参数 `h: P`，由调用者显式提供。

`ghost fun` 的前提在每次调用处静态建立，声明处只检查其命题。 [编译期函数](18-erasure-semantics.md#ghost-fun)

`#requires (accepted : flag)` 也将证据命名为 `accepted`，匿名形式为 `#requires { flag }`。调用按从左到右的顺序取得实际参数，再按声明顺序建立前提。已有证据时直接使用。

重载已经选定后，才使用本次实际接收者、实参与上下文值实例化并检查所选声明的 `#requires`。前提证明和运行判定都不参与重载排序。所选调用缺少必须的证明时，诊断指向该调用的前提。运行前提失败则按该声明的失败规则处理。 [调用和上下文重载](07-expressions-statements.md#76-调用)

**在 `.lymx` 文件中，每个调用点都必须在编译时为每条 `#requires` 取得针对实际实参的证据。** 缺少证据时，编译器拒绝该调用。类型与证明中的调用也遵循这条规则。

证据可以来自当前函数的前提、分支事实或用 `using` 显式传入的证明。例如 `if (flag) keep(flag) else false` 在运行时根据 `flag` 选择分支，编译器检查真分支时可用 `flag == true` 的证据。规则以调用所在的源码为界。`.lymx` 调用在 `.lym` 中定义的 `total` 函数时，按其公开接口检查调用，函数体内的异常处理由定义处检查。

`.lym` 中的程序调用可以在缺少证据时运行声明绑定的判定，成功后带证据进入函数体。失败默认抛出 `RuntimeException`。可在前提后写 `else throw payload`，使用已绑定的参数构造纯、终止且无异常的错误载荷。声明了 `#reads` 或 `#modifies` 的调用者也可以执行这种构造。构造过程的可变字段读写限于它新分配的对象。函数的 `#nothrow` 和 `total` 保证从满足前提后开始。调用者须允许、处理或证明排除前提判定可能产生的错误。

在使用准备堆执行的 `.lym` 程序中，错误载荷可由普通类构造器产生。判定失败时，受检构造过程使用本次调用的堆，处理器接收该次分配的对象。判定成功或已有前提证据时，跳过错误载荷构造。

普通函数的运行前提可以读取当前堆中的可变字段，例如 `#requires { Valid(cell.count) }`。实参求值后，实参前提和堆前提按声明顺序执行，后续前提可以使用已经建立的具名证据。只有所有前提成功后才进入函数体。判定中实际发生的读取计入公开读范围和完整调用的读范围。

普通扩展方法可用 `#requires { Valid(this.count) }`。绑定方法值保存实际接收者，每次调用都在当时的堆中判定前提。即使方法体可能发散，前提失败的调用仍在进入函数体前抛出声明的异常。

有状态非递归虚方法也可声明这类运行前提，包括抽象槽。抽象槽在声明处检查前提判定使用的公开范围。直接调用、绑定方法和 `super` 调用在实参求值后读取实际接收者。覆写沿用原槽的公开前提，按参数位置绑定本次实参。判定的读取计入公开读范围，公开前提通过后才执行相应实现。

带读写范围的普通字典方法也可声明堆前提。公开入口在实际字典、实参和本次堆上按顺序检查前提，通过后才进入该字典选中的方法体。前提的读取计入公开范围，直接调用与绑定方法都使用这一入口。

引用协议方法也遵循同一入口规则。`#modifies { this }` 以实际协议接收者代表的堆对象为范围。前提可读取公开读范围中的实参字段，通过后才执行该接收者的实现。

带 `#nothrow` 的函数体仍可声明这类运行前提。完整调用的默认前提失败上界为 `RuntimeException`。显式指定载荷时，完整调用的上界为 `Exception`，处理器接收实际声明构造的异常。失败路径跳过函数体及其出口保证。将已检查的具名函数用作程序回调时，保留同一入口检查及其异常上界。

`#requires static (valid) { P }` 在所有调用位置要求编译期证据，无需为 `P` 声明判定。可从遍历、条件或调用者自己的前提取得证据，也可用 `using (valid = h)` 显式提供。

普通函数可同时声明只依赖实参及已有静态证据的静态前提和读取本次堆的运行前提。调用处先核验静态证据。函数入口使用这些证据，按声明顺序执行运行前提。

普通直接自递归在每次调用时重新检查本次堆前提。例如入口要求 `cell.count == 4` 时，外层先写入 3 再递归，内层会抛出前提声明的异常，处理器看到的值仍为 3。带 `#terminating` 的递归还须证明实参下降。只承诺访问范围的递归可以持续运行，每个可达前缀都须遵守该范围。独立编译的调用方使用提供方签发的入口和权限证据。

`#requires static (matches : cell.value == expected)` 可为普通直接调用声明堆前提。证据对应实际接收者、实参和函数体入口堆，函数体可以使用 `matches`。共享堆和封闭私有堆均可根据实际读写建立字段事实。使用读取结果时，检查器把该值与本次读取的位置及堆版本绑定。经过读取、不同位置的写入或其他调用时，检查器用实际位置和已核验的写范围证明该事实仍成立。库端放宽范围后，调用方重新核验依赖这项保证的前提。

对字段读回的值做 `when` 时，分支可以使用该次读取与所选构造器的等式。静态堆前提使用本次调用时仍有效的字段值，重放时核对读请求、字段和接收者。 [字段匹配与独立调用](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectFieldPostTest.kt)

非递归有状态虚方法的静态堆前提也使用实际入口的证据。通过父视图直接调用时，动态选中的覆写接收这一证据。普通有状态方法中的 `super` 调用将同一规则用于父实现。静态观察仅用于规格，方法体的实际读写仍受公开范围约束。

通过 `val inspect = receiver.inspect` 推断方法值时，会保存当时的接收者及其静态前提。保留该方法值类型的积类型或不可变字段可以传递这一入口要求。经可变字段取得方法值时，写后读的受检等式可以证明这次读取取得了哪个接收者。调用时先求值方法值，再按顺序求值实参，随后核验实际入口。之后给 `receiver` 赋新值，`inspect` 仍调用原对象，对原对象的实际写入会影响前提。转换类型时须保留原调用要求。

```lym
fun verify(flag: Bool): Unit #total #requires (accepted : flag) #ensures { flag == true } = unit
fun keep(flag: Bool): Bool #total #requires (accepted : flag) = flag

fun example(flag: Bool): Bool {
    verify(flag) gives (checked : flag)
    return keep(flag) using (accepted = checked)
}
```

`verify` 正常返回时，`gives` 把其后置条件引入调用者的作用域。省略 `gives` 与 `using` 时，`keep(flag)` 自动复用验证建立的事实。也可以直接调用两次 `keep(flag)`，第一次正常返回后，第二次复用对同一值已经建立的前提证据。

`using (h)` 给唯一的前提传证。`using (accepted = h)` 按声明中的名字传证，可用逗号分隔多个映射。编译器核验指定的证据，未指定的条件按普通调用处理。

### 命题判定

编译器先查匹配的词法 `context`。词法范围缺少候选时，才查默认判定。最佳词法候选有歧义时，诊断定位到本次判定。默认判定是返回 `Decidable<P(…)>` 的 `total` 函数，用 `@decisionFor(P)` 指明关联。命题 `P` 或其直接名义类型实参的定义包可以声明该接口，也可以通过 `public import` 重导出。公开接口随该命题或类型进入自动查找，包内和私有接口按可见性使用。多个可用默认判定同时匹配本次命题时，编译器报告歧义。

第三方可定义普通函数返回 `Decidable<P>`。调用者可把该值显式传给 `context decision: Decidable<P>`，也可以直接匹配该值，在分支中使用所得证据。普通导入不会登记默认判定。

## 10.2 ensures

```lym
fun keep(flag: Bool): Bool
    #ensures { result == flag } by proof { @exact(refl) }
= flag
```

`result` 是实际返回值的别名。`#ensures` 针对实际函数体证明，再关闭为可复用 theorem。没有取得证书时不能导出该后置条件。每条正常返回路径都必须满足规格。可失败函数的规则见 [异常路径](#106-异常路径)。

对已签发普通后置条件的纯调用，局部值绑定保留关于本次实际结果的证据。证明项 `f.ensures(args)` 使用同一公开签名和前提取得该次调用的后件。 [跨源码包的安全下标](../../examples/modules/verified-index/lym.project)

普通计算入口可以发布只依赖实参与返回值的后置条件。例如 `observe(f,n)` 先调用可能修改共享对象的 `f(n)`，随后返回 `n`。独立客户端可在自己的 `#ensures` 中使用该次返回的等式。入口定理接受这次调用的执行证明，其中包含实际入口、起始状态、返回值和退出状态。当前自动规则要求对外部请求的每个可能回复证明后续保证。依赖具体堆或递归工作体的性质还需要相应的机器证明。[普通回调与效果](../../examples/modules/hybrid-computation/src/valuepost/Entry.lym) · [入口后置条件](../../prelude/lym/program/semantics/EntryValuePost.lymx)

`old(e)` 在后置条件中用调用入口解释 `e`。`result` 和 `error` 分别只在对应的退出规格中可用。通过准备堆执行的普通顶层函数可以在后置条件中观察可变字段。`old(c.value)` 从入口堆读取字段，`old(c).value` 从实际退出堆读取入口引用指向的字段。`#ensures throws` 使用异常退出时的堆，包括抛出前完成的写入。编译器用实际请求的应答和完成轨迹生成证书，由内核核验。

堆观察在显式类型实参中沿用同一规则。例如 `And<c.value == result, c.value == old(c.value)>` 与用 `&&` 写出的后件使用相同的受检观察。`Eq<Nat, a.getIndexed(i), result>` 取得实际数组和带类型下标对应的槽位。证明内声明的同名局部绑定按词法作用域解析。 [字段后件复验](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectFieldPostTest.kt) · [数组证明重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectTerminationTest.kt)

读写范围在每个可达前缀上检查。函数已写入某个位置、执行随后继续等待或循环时，已发生的写入仍须在声明范围内。后置条件在实际退出处检查。[读写范围与终止保证](08-effects-purity-termination.md#87-对象字段的读写范围)

以数组槽位为输入的纯模型函数遵循同一规则。`model(old(buffer.slots)[i])` 从实际退出堆读取入口数组的第 `i` 个槽位。`model(buffer.slots[i])` 则读取退出时选中的数组。用调用范围证明模型稳定时，需分别证明位置选择和选中槽位的值保持。由多个槽位区间组成的写范围可以保留区间间隙中的槽位。

普通直接调用完成后，调用方的堆后置条件可使用库方该次正常或异常退出的堆条款。有绑定本次执行的写范围证书时，调用方也可证明范围之外的字段保持。编译器按本次实参、入口堆、退出堆和结果载荷实例化证书，并核对条款使用的字段位置证据。库方修改所依赖的公开条款后，调用方重新检查这些义务。 [字段保持](08-effects-purity-termination.md#87-对象字段的读写范围)

两个对象参数可以是别名。`#ensures { dst.target == old(src.source) }` 引用调用入口堆的源值。在先读源字段再写目标字段的程序中，检查器分别核对读的位置、实际回复和目标字段的类型。

返回新对象时，后置条件可读取 `result` 的可变字段，包括继承的字段。检查器按实际分配位置、字段注册和退出堆核验所声明的值。例如工厂可用 `#ensures { Valid(result.count) }` 检查发布时的状态。独立调用方以本次实际返回的引用取得签发的字段事实。  · [薄接口重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/ThinLibraryInterfaceTest.kt)

共享对象也可用同一个谓词声明调用前提和两类后置条件。经别名恢复 `Valid(cell.count)` 后，如果实际选中的虚方法只获准写 `cell.visits`，调用方可用公开写范围和实际字段保持证据证明 `Valid(cell.count)` 在正常和异常退出时都成立。方法的公开写范围扩大到包含 `count` 时，调用方须重新证明该条件。

调用后的 `gives (h)` 命名唯一一条已核验的值后置条件。`gives (h : C)` 按本次实参和返回值实例化后的类型唯一选中一条。`val x = f(a) gives (h : Q(x))` 中可用 `x` 或 `result` 引用该次返回值。一次调用同时使用两种子句时写作 `f(a) using (p) gives (h)`。证据名在调用成功后进入当前块，函数照常返回自己的值。

## 10.3 局部证明与控制流

`check (h) { C }` 为局部证明命名，可接 `by proof { … }`。自动推导使用定义相等、值绑定和逻辑结构。比如合取为真时可以取出两项，分别证得两项也可以建立合取。Bool 条件与模式守卫提供实际分支的等式，命题条件提供肯定或否定证据。分支合流后的事实须在每条可达路径上成立。数学关系的推导使用对应的 checked 定理。

局部状态更新后，调用前提以新的实际值建立。可变字段作为实参时，证据针对该次读取的值。即使通过别名修改字段，下一次调用也要针对新读取值取得证据。保存在 `val` 中的旧快照仍可使用它自己的证据。安全索引前提须同时对应本次调用的列表和索引。

`ghost val saved = cell.value` 在当前堆建立只供证明使用的快照。`check { saved == expected } by proof { @exact(refl) }` 可在核验该次快照的实际值后使用定义相等。有局部堆证明的有限工作体可以在编译时建立完成证据，公开的终止承诺由 `#terminating` 声明。 [局部快照与重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/ThinLibraryInterfaceTest.kt)

## 10.4 递归

每次递归都按本层的实际实参实例化前提和依赖索引。结构递归须建立子调用的结构下降证据。带 `#decreases` 的直接自调用须按声明证明 `Nat` 度量严格下降或满足给定的良基关系。可在递归前用 `if` 判断新实参，或用 `using` 提交针对新实参的证明。函数自身的后置条件不能在函数体中提前假设。需要归纳的 `#ensures` 使用显式归纳并量化适当参数。 [递归与终止](08-effects-purity-termination.md#81-结构递归)

同一 `mutual` 组的有状态函数可以有不同数量的参数，结果类型可以依赖实参。对带 `#terminating #nothrow`、静态前提和 `Nat` 下降量的成员，编译器先核对实际调用的前提，再按“度量、成员阶段”的字典序证明下降。同一度量下可以进入组中靠后的成员，返回靠前成员时需要更小的度量。调用返回后可以继续访问之前获准的位置。示例的两个成员都给出 `Vec<n>`，改变 `n`、漏掉调用前提或写错回边会产生不同义务。[有状态的异签名互递归](../../examples/modules/hybrid-computation/surface/MeasuredHeapPeers.lym)

调用者可以在一个堆上先调用不抛异常的递归组，再调用可能抛出异常的递归组。每组的完成定理必须能在调用者的异常类型、当前堆和实际登记表中使用。处理器看到最后一次写入及这次实际抛出的异常。独立客户端可从已部署成员的接口重放该定理，三个成员的私有工作体可保持不透明。 · [异常类型的解释](../../prelude/lym/program/linking/ExceptionCarriers.lymx)

## 10.5 循环

以下为 [倒计数示例](../../examples/fixtures/verified-loop-countdown.lym) 的循环头片段。

```lym
while (countdownActive(remaining))
    #invariant { mirror == remaining }
    #invariant { remaining == mirror }
    #decreases { remaining }
```

已声明的不变式在初始化和每条回边检查。`while` 参与终止性保证时须有下降量。写出 `#decreases` 时，每条回边都须证明严格下降。`#exits` 把提前退出与自然退出的事实汇合。`break` 穿过 `finally` 时，出口命题使用清理结束后实际传给循环出口的状态。清理可用新的转移替换待恢复的 `break`，此时按新转移检查契约。有限 `for` 的不变式可把状态关联到已处理前缀，自然耗尽时可使用完整遍历的证据。具体限制见 [while](../implementation/checked-while.md) 与 [for](../stdlib/checked-for.md)。

`#invariant { counter.count == current }` 可以把实际堆中的字段与局部变量关联。进入循环时须由该次读取或已有事实建立等式。每条 `continue` 或自然回边须在本轮全部写入后重新建立等式。同时观察同一对象的多个字段时，更新一个字段要保留其他仍被观察的字段。省略下降量的循环也可用这样的不变式证明每个可达前缀安全，`break` 后的语句照常检查。[多个字段](../../examples/modules/hybrid-computation/surface/FramedFieldInvariants.lym) · [可持续运行的循环](../../examples/modules/hybrid-computation/surface/UnmeasuredFieldInvariant.lym)

循环只承诺基础安全时，可以省略手写不变量和下降量。函数内新建对象的位置由该次分配建立。若循环退出后读取字段并在 `#ensures` 中约束返回值，证明使用实际退出堆和此时成立的不变量。例如 `countDown` 的 `#ensures { result == 0 }` 对每次正常返回成立，无论有没有声明终止。

## 10.6 异常路径

先求值实参，再建立前提证据。较早的实参抛错时，本次前提判定和函数体都未执行。处理器可以使用失败时仍成立的事实和模式绑定的实际错误数据。前提判定失败的路径没有对应的成功证据。若要从错误推出其他性质，需要相应的已证定理。

可失败函数的 `#ensures` 约束每个成功返回值。处理器恢复并返回成功值时也须提交证书。若异常逸出，`#ensures` 对该路径没有成功值可约束。调用方在本次调用成功后可使用相应后置条件，作为当前结果的事实满足后续 `#requires`。

```lym
class Failure() : Exception("failed")

fun read(flag: Bool, failure: Failure): Bool #throws Failure
    #ensures { result == true }
= if (flag) true else throw failure

fun recovered(flag: Bool): Bool #nothrow
    #ensures { result == true }
= try { read(flag, Failure()) } catch { case failure: Exception => true }

fun certified(failure: Failure): Bool #nothrow by proof { @exact(refl) }
    #ensures { result == true }
= read(true, failure)
```

上例中的一般路径规格由实际结果证明。`recovered(false)` 从处理器取得返回值，若处理器改为返回 `false`，检查会拒绝。`certified` 的 proof block 证明 `outcome.isOk() == true`，其成功值可按正常返回接口在命题中使用。

普通顶层函数和非虚实例方法可用 `#ensures throws` 约束函数体逸出的异常。当前支持非递归直接调用，须有一个覆盖所有公开异常的上界。省略 `#throws` 时使用默认的 `RuntimeException`。命题中的 `error` 具有该上界类型。异常出口须证明命题，可在条款后提供 `by proof { … }`。处理器在接收本次调用的异常时可以使用证据，所捕获的仍是原异常对象。

```lym
fun reject(message: String): Bool #throws Exception
    #ensures throws { error.message == message }
= throw RuntimeException(message)

fun recover(message: String): String #nothrow =
    try { reject(message); "accepted" } catch {
        case caught: Exception => {
            check { caught.message == message } by proof { @assumption() }
            caught.message
        }
    }
```

命题可以读取稳定字段。调用前的实参求值和前提检查各有自己的失败路径。普通函数的堆前提失败时，处理器接收前提抛出的异常。函数体异常的后置条件使用本次进入函数体的堆和实际异常退出堆。带异常后置条件的程序回调和引用协议方法也能把本次异常的证据交给处理器。适配为不声明该条件的回调时，仍保留实际异常对象和目标类型承诺的异常上界。

共同执行入口支持在写入一个可变字段后立即抛出异常。普通函数可声明 `#ensures throws { (error == selected) ∧ (cell.count == v) }`。公开定理对每次实际异常退出都成立，使用该次抛出的对象及退出堆中同一字段的值。在直接调用的单一同型处理器入口，第一条匿名 `check` 可以使用这项后件，同时核对捕获的实例和该字段的值。处理器随后写入同一字段时，后续断言须对新状态另行取证。仅声明异常上界的回调仍能传递异常和写入后的堆；其接口只承诺该上界。 [普通源码示例](../../examples/modules/hybrid-computation/surface/RaisedFieldPost.lym)

显式返回 `Result` 的普通函数仍以整个返回数据作为 `result`。处理器可以对一次真实的显式结果匹配使用失败定理。例如先绑定实际结果并保持它与验证函数的等式，在错误分支将该等式细化后交给已证定理。失败载荷本身不提供该等式。保守验证失败只证明该次判定失败，不能从单向可靠性反推下标越界。 [异常实现](../implementation/checked-exceptions.md)

显式堆模型的窗口契约可检查实际读写及成功或失败时的后堆。普通函数在异常前完成的写入可经原别名观察。后续的入口冻结、对象来源与权限设计共享该值与位置语义。 [堆窗口契约](../stdlib/scoped-buffers.md#单对象窗口契约) · [实现对应](../implementation/function-contracts.md) · [目标范围规则](../roadmap/unified-contract-system.md#抽象状态和访问范围)

## 10.7 为普通程序发布独立定理

证明模块可以导入普通函数，在需要 `LinkedComputation` 的命题参数位置写 `record(m,n)`。这个表达式指向使用对象 `m` 和数值 `n` 的实际程序入口。用户可据此量化开始堆、结束堆和真实运行。例如，下面的定理证明更新计数器后，任意一次完成的运行都保留开始时已登记的闭包。命题 `IssuedRowsSurvive` 的定义使用 `EntryRuns` 与 `RegistryGrowth`。[普通函数](../../examples/modules/hybrid-computation/user-proofs/src/act/Meter.lym) · [完整证明](../../examples/modules/hybrid-computation/user-proofs/src/laws/Updates.lymx)

```lym
public theorem issuedRowsSurviveUpdate(m: Meter, n: Nat): IssuedRowsSurvive(record(m,n)) by proof {
    @intro(before) @intro(out) @intro(after) @intro(ran)
    @exact(runRegistryGrowth(ran))
}
```

公开定理检查成功后，结论中直接出现的已发布普通函数入口会获得这条定理的附件。仅出现在前提中的函数不会获得附件。定理的全名区分同一入口上的不同证明。客户导入证明模块后，可以直接使用具名定理，也可以在证明项中用 `attachedTo` 指定所属函数。第二个参数保留作者定理的全部实参和前提。

```lym
public theorem send(first: Meter,second: Meter,n: Nat,same: first == second):
    SamePreparation(record(first,n),record(second,n)) by proof {
    @exact(attachedTo(record,sameReceiver(first,second,n,same)))
}
```

此处必须给出这两个实际接收者的等式。同签名的另一函数没有这条附件。可见的同名函数或局部变量 `attachedTo` 按普通名称解析。程序、证明包和最终客户可分别编译，最终客户需导入程序和证明包各自固定的接口。[独立客户](../../examples/modules/hybrid-computation/user-proofs/src/usage/Client.lymx)
