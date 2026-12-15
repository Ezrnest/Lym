# 函数契约与高阶组合

[版本计划](README.md) · [自定义契约与程序证明](custom-contracts.md) · [可变索引与对象状态](dependent-state.md) · [ArrayList 核心验收](array-list.md) · [TreeMap 核心验收](tree-map.md)

一个库应当能只凭回调的公开契约证明 `twice` 或 `fold`，客户再用自己的闭包实例化这个证明。现有 [CallContract、FnSatisfies 与 refineFnContract](../../../prelude/lym/program/semantics/FunctionContract.lymx) 已给出入口、前缀、出口、终止及精化的语义基础。v0.1.2 要把这些能力贯通到源码函数类型、实际调用与公开工件。

## 一次应用的契约

沿用[参数分组与函数签名](../functions-and-decisions.md)。每组有自己的参数及依赖关系、成功返回类型族和契约。实例化泛型、替换依赖参数、取别名、返回函数及跨库恢复都须保留组边界。`A -> B -> C` 要求两次应用，`(A, B) -> C` 要求一次应用。两者在后端可以有相同的直接调用布局。

对签名 `S`，契约 `C = (P, QN, QX, E, G)` 约束同一次实际调用。设 `H₀` 为进入函数体时的堆，`a` 包含已求值的接收者和实参。

| 组成 | 源码条款 | 核验要求 |
| --- | --- | --- |
| 入口 `P` | `#requires`、`#requires static` | 在 `H₀` 上建立前提，后续条件可使用先前绑定的证据 |
| 正常出口 `QN` | `#ensures` | 在实际正常后堆上使用入口观察和本次 `result` |
| 异常出口 `QX` | `#ensures throws` | 保留逸出异常的身份、载荷和实际后堆。该分支没有 `result` |
| 效果上界 `E` | `#reads`、`#modifies`、`#throws` | 核对每个可达前缀的真实访问和最终逸出的异常。写后恢复也发生过写入 |
| 其他保证 `G` | `#noescape`、`#pure`、`#terminating`、`#nothrow`、`#total` | 按发布通道检查非逃逸，分别建立纯性、终止和无异常保证。`#total` 要求后三项同时成立 |

所有可调用值共享这套关系，包括普通函数、泛型与依赖函数、lambda、扩展和绑定方法、虚方法及部分应用。进入类型、命题或定义相等归约的全函数还须有受检的逻辑计算表示。声明透明性单独控制跨模块展开。

### 每组一份公开契约

以单次应用为边界。返回函数的下一组有自己的契约。调用者在同一视图下总能确定要建立哪些前提、何时判定，以及能使用哪些后件。

| 写法 | 本版规则 |
| --- | --- |
| 多个 `#requires` 或 `#ensures` | 前提按书写顺序建立。同一出口的后件合取，允许分条书写 |
| `#modifies { a, b }` | 一次给出完整写上界。复杂范围可写成一次 `union`，或引用具名范围 |
| `#modifies { a } #modifies { b }` | 即使两项相同也拒绝。`#reads`、`#modifies`、`#throws` 在各自组内分别至多声明一次 |
| `#satisfies(C) #satisfies(D)` | 拒绝自动合成两套完整协议。可另证满足其他契约，通过显式适配取得相应视图 |

重载先按名字、参数分组和类型等签名信息选择，再检查所选前提。仅靠 `x > 0` 与 `x <= 0` 区分的两个同签名声明在定义处就应拒绝。新增局部证据可以免去一次判定，不能切换调用目标。按值选择行为可在一个函数体中显式分支。

### 求值、绑定与判定

1. 按源码顺序求值接收者和本组实参，各一次。绑定方法保存本次接收者的身份，部分应用保留已传值。尾部规格约束最后一组，保存前缀时不预读未来的堆。
2. 按公开调用视图依次建立前提。静态前提必须有证明。普通前提优先复用有效证据，缺少证据时只在允许的程序位置调用相应判定器。抽象命题须显式提供可执行的判定依据才能动态检查。
3. 堆相关判定须与命题一致，有限完成，不逸出语言异常，不产生可观察写入或外部交互。实际读取计入调用者的效果。证据依赖的位置必须稳定到函数体入口。
4. 实参或前提判定失败时保留已发生的效果、失败顺序与实际异常。此次没有进入函数体，不能使用它的出口保证。进入后才解释该次 `old`，正常和异常后件分别交给实际后继。

验收时用同一个部分应用先后调用两次，在中间经别名改变对象。第二次须依据新状态检查前提。带值索引和动态前提的分组函数也须可作为回调传递。参见[现行调用规则](../../language-reference/10-contracts.md)与[跨库分组调用测试](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/GroupedLibraryJvmTest.kt)。

## 精化与具名契约

目标写法中，`twice` 看不到 `f` 的实现。

```text
type PositiveTransform =
    fun(x: Nat): Nat
        #total
        #requires static { x > 0 }
        #ensures { result > 0 }

fun twice(f: PositiveTransform, x: Nat): Nat
    #total
    #requires static { x > 0 }
    #ensures { result > 0 }
= f(f(x))
```

入口的 `x > 0` 允许第一次调用。第一次实际返回的后件允许第二次调用，第二次的后件给出最终结论。接受对所有自然数有定义且保证正结果的实现。拒绝只允许 `x > 10` 的实现，也拒绝只保证结果非负的接口。

### 精化与显式包装

实际函数用于公开签名时，先核对分组、参数和依赖结果类型，再在相同接收者、实参与合法入口上证明以下条件。

- 公开前提蕴含实现前提。
- 实现的正常和异常后件分别蕴含公开后件。
- 实际读取、写入、逸出异常和发布行为落在公开上界内，并兑现所需的纯性、终止和非逃逸保证。

函数赋值、覆写、回调传参、返回闭包和跨模块替换共用这些条件。经父视图调用时执行父视图的公开判定，以精化证据建立实现前提，实际工作体只调用一次。动态派发须覆盖允许的实现，不能循环借用尚未建立的终止承诺。用[绑定虚方法](../../../examples/program-contracts/bound-slot/virtualcontainer/BoundSlot.lym)和[两个回调实例](../../../tests/fixtures/program-contracts/surface/TwoCallbackEntries.lym)检查接收者与捕获。同签名闭包之间不得互借证据。

直接绑定采用严格精化。即使目标允许抛出异常，也不能靠临时增加实现方的动态判定来补足入口证明。需要保留判定失败行为时，显式写出调用它的普通函数或 lambda。以下目标写法假定 `cell.inspect(n)` 要求 `cell.value == n`，缺证时可运行判定。

```text
type Action = fun(Nat): Nat #throws Exception
val bad: Action = cell.inspect                 // 拒绝，目标允许任意 n
val saved = cell                              // 接收者只求值一次
val checked: Action = { n -> saved.inspect(n) }
```

包装函数自身接受任意 `n`。每次调用时，读取、判定和失败都要符合包装函数的契约。若中间通过别名修改了字段，下一次按新值检查。判定失败时包装函数可以抛出，但不能使用 `inspect` 的出口保证。若公开前提已经足以建立实现前提，允许直接绑定，禁止重复判定。未改变调用视图的部分应用仍保留原来的调用义务。

[可抛错的回调](../../language-reference/10-contracts.md#程序回调的运行判定)已经区分各入口判定的失败类型和工作体可能抛出的类型。若共同载荷类型比公开承诺宽，核对每个可能逸出的出口。内层处理器可以只接住其中一项。对只承诺较宽上界的未知回调，不能凭某个具体实现没有抛错就缩小范围。

### 具名契约的来源

本版选用 `ghost fun` 构造具名规格，沿用普通名字解析、导入、泛型和可见性规则。用 `#name(args)` 加入片段，用 `#satisfies(C)` 采用一份完整公开契约。两种写法都需要核验实际实现。构造器的类型、前提绑定、证明接口和发布规则见[自定义契约与程序证明](custom-contracts.md)。本版不增设 `contract` 声明或用户语法宏。

| 构造 | 合成规则 |
| --- | --- |
| `ContractFragment(S)` | 先实例化并合成，再补缺省值。前提保持顺序，后件在同一出口共同成立。省略写范围保留未指定状态，`#modifies {}` 明确禁止写入入口已有位置 |
| `Contract(S)` | 一份完整契约确定公开入口。追加保证须有精化证明，不能靠附加前提排除已有合法调用 |
| 访问与异常上界 | 一个集合中的成员取并集。片段展开后仍须满足每种上界唯一，冲突时诊断两处来源。由作者选定并证明一个上界 |

例如排序规格可组合长度保持、元素与重复次数保持、有序性三个片段。各算法分别证明同一份公开契约。长期设计中的候选语法见[统一契约系统](../unified-contract-system.md)，本版采用上面的两个入口。

## 效果与契约多态

`Effect` 是完整契约中可独立比较和组合的效果投影。先支持显式静态参数、结构化推断、范围包含和上界求解。复杂的依赖关系由作者提供组合定理。仅有效果上界不能推出终止性。

[一般程序的静态契约参数](../../language-reference/08-effects-purity-termination.md#泛型程序调用)已支持传递状态协议及其组合引理。[示例](../../../tests/fixtures/program-contracts/surface/IndexedProtocol.lym)在任意协议下转发具体句柄，按本次入口、结果或异常和后堆交回该协议的出口关系。客户可以另传一个逐次变化的值索引。固定契约及其证明与类型实参一同登记，逐次索引随该次调用受检，两者都从运行实参中擦除。

推断可以沿签名和实际调用取得分组、参数、捕获、读写范围和泛型效果实参。任意关系的蕴含和复杂契约变换由显式定理或受检组合器承担。不隐式拆合参数组，不把带前提的函数当作无前提函数，也不从空写范围提升到 `#total`。适配必须保留原定的求值次数和顺序。

以下目标写法用 [`Unary<A,B>`](custom-contracts.md#片段和协议) 表示一组单参数、固定返回类型的签名。`F` 和 `G` 是静态契约参数。示例省略了[调用结构约束](custom-contracts.md#抽象契约的调用条件)和组合证明。仅凭两项参数的类型，不能假定任意两份协议可以顺序调用。外层构造闭包，内层每次调用才执行 `f` 与 `g`。

```text
fun compose<A, B, D, F: Contract<Unary<A, B>>, G: Contract<Unary<B, D>>>(
    f: (fun(x: A): B #satisfies(F)),
    g: (fun(y: B): D #satisfies(G))
): (fun(x: A): D #satisfies(composeContract(F, G))) =
    { x -> g(f(x)) }
```

[全函数组合器](../../../examples/program-contracts/composition/composition/Compose.lymx)已用显式 `ghost` 参数实现。组合器只接收两个满足约定的实际函数，以及把第一步结果送入第二步的证明。[票据模块](../../../examples/program-contracts/composition/tickets/Tickets.lymx)要求第二步读到有效票据，并从两段关系推出最终号码。两个库独立发布后，[客户测试](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/TotalCallbackContractJvmTest.kt)移走源码，核对组合器的运行参数、拒绝错配和实际结果。

`composeContract` 必须证明 `f` 的每个可达正常结果及其后堆足以满足 `g` 的入口条件。`f` 抛出时跳过 `g`。`g` 抛出时保留两次已发生的效果。若有动态判定或调用适配，还要计入相应的读取和失败分支。创建闭包时产生的效果单独计入外层。

[返回程序闭包的工厂](../../language-reference/10-contracts.md#程序回调的正常后件)已能捕获两个有 `#nothrow` 保证的程序回调。独立客户可把工厂返回的同一句柄作为下一次组合的两个实参。链接证明检查每个实际捕获的来源和每次登记后的调用，运行时检查调用顺序与计数。

工厂直接返回 lambda 时，[独立客户](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt)还能使用句柄的值后件、共享字段的前后关系和终止保证。客户对同一组合调用两次，证明字段总共增加四次，运行得到 `(42, 13)`。少调用一次、在客户中额外写入一次或换成不满足单步后件的回调都会被拒绝。[重放测试](../../../src/toolchain/src/test/kotlin/lymc/toolchain/PublishedClosureDepthTest.kt)还核对再次登记后的原句柄、错误输入和越权推导终止。

[调用点断言](../../../tests/fixtures/program-contracts/surface/OpenCallbackCheck.lym)已能逐次检查只有返回值后件的程序回调。核验覆盖具名证据的显式复用、错误实参、删除重放证据和冒用终止保证。[执行用例](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/CallbackReplyJvmTest.kt)核对依赖实参、跨层级结果和共享捕获。

[多层工厂](../../../tests/fixtures/program-contracts/factories/provider/factories/Layers.lym)可直接交还调用结果，也可调用其中几层后再转发。[独立客户](../../../tests/fixtures/program-contracts/factories/client/factoryclient/Use.lym)从三层、四层和转发取得的实际句柄分别推出末层值后件。移走库源码后执行得到 `(11, (29, (13, 29)))`，覆盖选择不同对象和实参互为别名。返回值的证明不赋予中间调用终止或保持堆不变的保证。

[状态组合器](../../../examples/program-contracts/composition/pipeline/Compose.lym)用两组参数实现这条规则。第一组接收共享的 `Cell<S>` 和两个回调，第二组接收实际输入。组合引理使用第一步返回的稳定证据建立下一步的静态前提。两次调用分别满足自身的状态关系，核对中间值和中间状态后才可推出[组合后件](../../language-reference/10-contracts.md#有状态的自定义契约)。这个实例要求回调终止，允许改写同一个字段并抛出 `RuntimeException`。它没有假定任意两份协议总能衔接。

[独立客户](../../../examples/program-contracts/composition/issueclient/Client.lym)将部分应用保存为带契约的回调，再传给 `verify`。成功时计数增加两次。失败时可证明增加一次或两次。执行时让两个回调分别捕获不同的异常对象，由处理器核对身份。再让两者都准备抛出，验证第一步失败时只增加一次并保留第一个异常。

### 遍历与回调

[组合读写范围](../../language-reference/08-effects-purity-termination.md#组合读写范围)已支持在程序声明和回调类型中用 `#effects(E)` 指定上界。`E` 可由库中的 `ghost fun` 从本组的实际位置构造。当前要求在签名检查时能确定范围，异常根和终止要求分别声明。遍历自身的读取、分配、写入和每次实际回调都要计入组合。若目标位置依赖前次返回或后堆，就在每一步重新实例化范围，再核对[外层的入口范围](dependent-state.md#入口范围与模型稳定性)。

- **全函数。** 对可在逻辑中应用的 `f`，证明 `map` 保持长度，且每个结果元素等于对相应输入应用 `f` 的结果。带状态的调用使用实际返回关系，证明不得重跑回调。
- **状态回调。** 设每次成功调用都使独立计数器加一。由循环不变式证明处理完 `k` 项时计数为入口值加 `k`。每次回调的 `old` 都取自该次入口。后续写入可能使前一步关于当前堆的事实失效。
- **异常与终止。** 使用已完成前缀和失败调用的真实后堆证明异常后件。有限输入仍需要每个实际进入的回调和判定都能完成，才能推出遍历终止。见[原地转换的异常验收](array-list.md#原地转换中途失败)。

下面给出带状态回调的目标写法。要求容器的表示与计数器字段相互独立，这项条件须由封装规律或显式分离证据建立。

```text
fun forEachCounted<A>(
    xs: ArrayList<A>,
    counter: Counter,
    action: (fun(x: A): Unit
        #terminating #nothrow
        #reads { counter.value }
        #modifies { counter.value }
        #ensures { counter.value == Nat.Succ(old(counter.value)) })
): Unit
    #terminating #nothrow
    #reads { xs.storage, counter.value }
    #modifies { counter.value }
    #ensures { counter.value == old(counter.value) + old(xs.size).toNat }
```

若 `counter.value` 初始为 10，输入有三项，则回调依次以 10、11、12 为入口计数，遍历的后件得到 13。将回调换成只保证“计数不减少”的实现，调用方就没有逐次加一的依据，须拒绝该替换。

### 次数、顺序与逃逸

读写和异常上界相同的两个函数，可以分别跳过回调、立即调用、重复调用或把它保存到以后再调用。需要这些保证的库用[逻辑历史](../ghost-state.md)描述实际调用。以回调实例、实参、入口、实际返回或异常作为记录依据，分别计算已进入次数与成功完成次数。证明记录不能触发额外调用或运行时日志。

| 公开保证 | 验收与反例 |
| --- | --- |
| 在指定作用域内调用一次 | 分别验证进入、正常完成与抛出路径。若同时承诺不逃逸，拒绝调用一次后又把句柄存入外部对象的实现 |
| 短路遍历 | `find` 首次匹配后停止。拒绝得到相同返回值却继续调用有状态谓词的实现 |
| 保持遍历依赖 | 检查实际闭包和接收者的读写与发布行为。拒绝通过别名清空列表，也拒绝只读比较器重入依赖完整链接的[树查询](tree-map.md#可观察边界与成本) |
| 异常前缀 | 区分最后一次失败的调用与之前已经完成的调用，按实际顺序交付后堆和原异常。后续调用次数为零 |

[单次调用](../../../examples/program-contracts/composition/actions/Once.lym)的 `once` 以实际入口计数为基准，正常时返回增加后的计数，失败时保留同一次写入并抛出给定的对象。`counted` 还在无异常路径上保护回调句柄。[发布测试](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt)核对两个工作体各有一次直接回调、无循环和自行写字段的指令，独立客户核对两种出口。漏调、重调或改传停止参数都会被拒绝。计数器后件单独只能证明数值变化。句柄不发布的保证另有[逐前缀反例](../../../src/toolchain/src/test/kotlin/lymc/toolchain/ReferencePublicationTest.kt)，现行适用范围见[语言参考](../../language-reference/08-effects-purity-termination.md#保护回调句柄)。

先用具名契约和库定理复用这些性质。仅当通用形式难以自然表达时，再评估专用标注。
