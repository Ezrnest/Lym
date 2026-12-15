# 已检查程序的执行与结果认证

本文说明实验性的参考执行与单次运行认证设计。公开工具链通过 JVM 运行程序。静态证明与契约仍由内核及其签发流程核验，实际程序执行使用已链接的 JVM 产物。 [v0.1.0 版本边界](../language-reference/capabilities.md)

程序、规格和证明使用同一份受检核心定义。内部解释器接受受检入口与按核心绑定顺序提供的实参，返回值或语言错误。内部认证测试可以另外核验候选值的完整等式，或记录并核验实际状态轨迹。公开运行入口 `lym` 启动已编译的 JVM 程序。

参考执行器在 kernel 外提出候选值。核验针对实际候选和受检定义，错误候选不以另算的值替换。两次求值取得同一值时，结果等式本身无法区分求值次数或开销。 [从源码到执行](../language-reference/02-language-layers.md#从源码到执行)

命令入口持有本次检查的程序、实际声明、已核验的可选转换，以及从该声明参数类型推导的编码。同一别名可以出现在不同项目中，每个入口使用自己的受检环境。编译时选择程序入口。执行时，从本次选中的入口沿受检调用和构造器分支追踪哪些擦除索引参与计算，以及调用处能否提供常量、已有值或其直接投影。

参考执行返回值或异常后，结果解码器按受检构造器和字段布局生成宿主可见的值。对象显示会跳过证明字段和登记的虚派发槽，认证继续使用原始核心项。生成的 JVM 入口分别报告正常值和语言异常。宿主绑定目标列出所选等价假设。

## 宿主提供的参数

工具链内部可复用源码检查得到的 `CheckedCoreProgram`，给同一受检入口传入不同数据。`interpret(entry, arguments)` 按核心绑定顺序接收闭合的 `LymTerm`，包括显式类型实参和调用前提的证明。内核检查实际应用的类型并核对依赖证明。无效实参、未解层级、部分应用和返回证明的入口均拒绝。入口的 universe 参数须在源码中先特化。

内部文本适配使用 `encodeText` 按标准字符串布局保留 UTF-16 代理对、独立代理码元和空字符。文本中的引号、换行和看似源码的内容均作为字符数据。下列调用在工具链内部执行一次受检定义。

```kotlin
val checked = compiler.check(source)
val program = requireNotNull(checked.checkedProgram)
val outcome = program.interpret("parse", listOf(program.encodeText(input)))
```

对直接计算的入口，内部测试可用 `certifyCandidate` 核验源码应用与候选值的等式。有状态入口按本次实际出口的类型核对候选值。可能失败的入口沿用该函数的错误接口，普通 `Result.err` 仍按数据返回。`certifyByteChunks` 将内存中的 `List<ByteArray>` 作为 `List<List<UInt8>>`，按实际字节和分块边界认证结果。生产宿主通过已编译产物的字节适配器传入分块。 [宿主调用](project-cli.md#宿主调用) · [分块校验](../stdlib/checked-text.md#分块校验)

直接执行的纯全函数先核对候选值与实际源码应用的等式。请求 `requireExecutionTrace()` 时，检查器按需安装工具链中的纯调用定理，为本次入口及实参构造 `Runs.invoke` 证明。返回值属于实例化后的原生结果族，入口与退出的状态均为单位值。重放时核对定理和应用的传递依赖；更换入口实现，即使本次返回相同也会被拒绝。该证书覆盖外层纯调用，内部调用次数和有状态写入需要各自的执行记录。[纯调用定理](../../prelude/lym/program/semantics/PureCall.lymx) 参考入口 · [依赖向量用例](../../tests/fixtures/language/packages/example/generator/DependentReturn.lym)

带私有分配的具名 `#total` 入口可以同时发布原生值、保留源码分配点的 `LinkedComputation` 和绑定二者的完成定理。参考执行和 JVM 转换读取同一个受检程序。验证器核对实际代码表、入口状态、回调登记表大小的参数以及正常和异常后件。顶层运行还检查外部实参与全新堆相容。若请求单次认证，内核既核对原生源码应用的结果，也可重放这一次执行的真实请求和退出堆。两个都返回 7 的分支中，额外写入 11 再恢复到 7 会留下不同的请求序列，移用另一分支的日志会被拒。

有完成证明的私有函数另保留开放工作体。调用者在自己的代码表和当前堆解释这个工作体，并将实际回复交给调用后的续体。外层、内层各构造一个对象时，即使另一个全函数只转发调用，两个入口的完成轨迹都包含两次分配，生成的 JVM 比较两个实际对象。带有循环引用的对象通过二元组和只读字段传入时，提取与验证共用受检字段投影寻找可观察的既有身份。

普通原生闭包若在调用时创建或更新对象，也要保留对应的工作体与完成证书。闭包只携带自由操作数。对一个新建单元、递增后读取结果的闭包，参考机器记录分配、读、写、读；给该闭包加入 Ghost 绑定和局部断言后，四个请求及核验后的 Kotlin 全文均相同。

当私有函数把新对象传给开放回调时，`PRIVATE_WORLD_EXECUTION` 对调用者的登记表和堆量化。每个可见的外部引用要求该堆中的分配证据，每个带捕获证明的回调要求其捕获上界受到该堆覆盖。核验器从已检查的公开函数和工作体重建预期后件，并核对定理的起始状态确实由两个绑定的参数构造。即使定理通过 kernel，若它引入堆参数后仍在空堆上证明完成，原生调用检查也会拒绝该附件。所有前提及完成证明只在编译时使用。


### 在源码入口验证实参

[文本入口示例](../../tests/fixtures/language/checked-text-entry.lym) 的 `main` 接收 `String`。`if (textInBounds(input, Zero))` 为成功分支取得证据，`firstUnit(input)` 直接使用该证据。传入 `"abc"` 返回 `Option.some(97)`，传入空字符串返回 `Option.none`。

## 数据与 ghost

数据参数和构造器字段从左到右严格计算，局部绑定只计算一次，未使用的数据绑定仍执行。类型、类型值函数和 Prop 证明不按普通数据求值；需要证明目标构造器的消去仍使用核心归约。

闭包捕获创建时的词法共享环境。递归字段上的源码调用有独立动态激活；两次调用分别计算，保存为 val 后的多次使用复用该结果。普通匹配不因存在形式参数就自动需要递归激活。见 [绑定共享](checked-source-sharing.md) 与 [数据执行器](checked-data-runtime.md)。

## 认证与显示

运行使用独立 kernel 会话检查实际参数及数据类型。直接计算的等式认证归约入口应用和候选值，可能重新计算原应用。

使用普通源码生成的 `LinkedComputation` 时，认证从空堆和空登记表开始，沿实际执行过的指令构造 `EntryRuns` 证明。每次调用都核对所选登记行、捕获和该实参的返回类型。分配和字段读写使用实际位置与完整单元类型，退出状态取自当时的登记表和整个堆。重放具名执行证书时还核对入口的全限定声明和各个实参。即使两个声明的工作体经归约相同，或工作体没有使用某个实参，调用记录仍保留这两项信息。即使返回值相同，错用同签名的另一闭包或同类型的另一对象，也会改变所需证明。[登记与调用](../../prelude/lym/program/semantics/EntryCreation.lymx) · [堆步骤](../../prelude/lym/program/semantics/EntryHeap.lymx)

内部接口 `certifyEntryPrefix(entry, steps, arguments)` 核验实际入口的前若干个 `Step`。零步保留入口游标，提前结束时证书给出实际步数。正常返回和异常展开每经过一帧都计一步，因此可以停在处理器接收异常之前。证书绑定入口及实参、实际堆和登记表、步数与终点游标。到达未登记句柄的调用会报错。对非递减生成器，前缀中的重复调用可逐一核对所选实例及未变的实参。[前缀命题](../../prelude/lym/program/semantics/EntryPrefix.lymx)

若非空的一段执行回到同一个完整游标，`certifyRepeatingEntryPrefixes` 可以证明该入口每个可达前缀都具备下一步所需的登记和堆位置。普通 `loop(3)` 在安装回调后，每轮先调用已登记的实例，再从捕获对象的 `action` 字段读回它，回到同一调用游标。归纳证明覆盖进入循环前的安装步骤和循环中的任意步数。另一个生成器每轮递增计数，其两个调用具有不同的堆，需要描述计数变化的不变式。[普通回调](../../tests/fixtures/program-contracts/surface/RepeatingSlot.lym) · [循环证明](../../prelude/lym/program/semantics/RepeatingPrefix.lymx)

`observeEntryCalls(entry, steps, arguments)` 同时记录前缀内的调用点和此前每个堆请求的实际回复。每个调用点可以重放 `Step.invoke`，核对当时的登记表、句柄、实参和续体栈。选取某次先前的字段读取后，`fromRead` 还可证明，从该次回复取得的闭包对任意合法实参都生成同一条调用指令。读回旧值的副本也能给出相同证明。具体入口的控制流和堆状态仍由本次有限前缀给出。

对普通入口 `countdown(initial,n,spare)`，从此次分配产生对象和有效位置起，每个可达游标都能在同一对象的 `spare` 字段读出入口值。后继分支在更新后的堆中读出回调并以 `k` 调用。前缀证明沿这个实例进入子调用，再回到原续体，包括返回表达式读字段的步骤。若递归前临时改写 `spare`，返回前再恢复，最终结果相同，中间游标的字段等式仍被拒绝。[递归前缀归纳](../../prelude/lym/program/semantics/ProjectedRecursionPrefixes.lymx)

`certifyInstallation` 核对一个普通入口如何发放回调、把它写入对象字段，再从该字段取回并调用。证明量化源码参数、初始堆和登记表。它给出抵达调用的实际前缀、带类型的请求与应答、所选工作体，以及从字段读出的函数在每个实参上与已发放实例调用相等的证据。读了旧句柄后另外直接调用新句柄，或工作体读取另一个对象，都会使相应检查失败。 · [选中工作体的单步规则](../../prelude/lym/program/semantics/EntryRequestPrefix.lymx)

`certifyInstalledReturn` 用所选代码行的归纳定理证明递归调用，再沿安装入口的原续体推导完整返回值与后态。分开发布时，逻辑接口提供公开入口的签名、代码行与定理声明。重放不透明实现的执行步骤需要配套的受检实现工件，其中保存编译后的核心定义与定理证书。客户端按源码全限定名选择公开入口，在实现内核中核对实际程序。即便两份实现满足相同公开接口，执行证明仍依赖生成该证明的具体定义。

`certifyEntryEnabledPrefixes` 可以接收上述量化所有输入的完成证明，也可以接收一次具体的正常或异常退出证明。它据此证明，同一入口从同一初态可达的每次堆请求都有实际应答，每次调用都有有效句柄。该证明保留原来的源码参数和工件依赖。[前缀规则](../../prelude/lym/program/semantics/PrefixEnabled.lymx)

内部接口 `certifyHeapRequests` 可把本次执行中每个堆请求与实际回复纳入证书结论 `EntryRequestRun`。请求携带回复的原生类型，列表按发生顺序逆序存放。每一步同时核验原机器的操作和新记录表头；普通调用、异常及处理器沿用同一组 `Runs` 规则。`entryWithRequests` 可以从这份证明导出相同入口、初态和出口的 `EntryRuns`。例如，两次调用可以分别短暂改写不同对象，然后把值恢复为 11。即使最终堆和返回值完全相同，互换写入位置或删去最后一次读取仍会导致重放失败。[请求与回复的规则](../../prelude/lym/program/semantics/EntryRequests.lymx)

普通数组回调依次写入并读回同一槽位时，编译器为该回调发布一条受检规则。规则绑定实际代码、捕获的数组和调用时的有效下标。写请求一经发出就要有该地址的写权限，即使机器无法给出合法回复。在实际堆上有位置证据且该地址可读写时，每次完成都会返回写入值，保留原登记表，并给出更新后的堆。对任意不同下标，规则证明其读数与写前相同。独立客户端可从已核验的发布接口重放这条规则。[普通数组回调](../../tests/fixtures/program-contracts/surface/IndexedSlotReadBack.lym) · [权限与后态](../../prelude/lym/program/semantics/IndexedWorker.lymx) · [无应答的机器](../../tests/fixtures/program-contracts/models/heapcontracts/UnansweredIndexed.lymx)

共同计算的数组模型支持把这条工作体规则用于字段中保存的实例。`issuedIndexedCall` 要求当前登记表从该次发放后的表增长而来，且读回句柄等于该次发放的句柄。`indexedExitKeepsPart` 将完成状态与另一对象的真实位置、字段投影相连。示例中两次发放捕获相同数组和写入值。客户端先后保存两者，从字段取回所选实例并调用；两次均读回 29，兄弟槽位仍为 11，独立对象的计数字段仍为 41。客户端依公开接口编译，发放和字段读回前缀可由配套发行包中的受检实现重放。[客户端](../../tests/fixtures/program-contracts/surface/IndexedFieldClient.lym) · [调用与异对象字段保持](../../prelude/lym/program/semantics/IssuedIndexedCall.lymx)

正常退出使用 `EntryReturned`，异常逸出使用 `EntryRaised`。受保护的计算抛出时，顺序绑定跳过尚未执行的后续部分，`Runs.handleFailed` 从异常对象和抛出时的状态进入处理器。处理器的执行有自己的退出判断。恢复工厂中，一个闭包先把捕获对象的计数写为 29，再抛出该对象。处理器从异常对象读到 29，经保存的同一闭包再读仍为 29，经另一闭包读到 41。参考证明可在独立内核重放，生成的 JVM 程序也得到 `(29, (29, 41))`。对处理器再次抛出的两次执行，互换同类型异常对象、处理器选择或退出堆都会使相应判断失效。[工厂源码](../../tests/fixtures/program-contracts/surface/RecoverCallback.lym)

内部接口 `certifiedEntryRuns` 逐次认证同一无参入口。每个迭代器拥有自己的堆与闭包登记表，首次调用从空状态开始。后续调用把上一份已检查命题的终态用作初态，并以当时的登记表长度准备入口代码。`replayConsecutive` 在一个独立内核中核验两份证明、源码入口和中间状态。当前接口只接收入口名，迭代器管理起始堆和实例编号。

普通自递归入口和词法局部递归使用已登记的工作体。调用将依赖实参与已选句柄交给共同执行，正常返回、抛出和续体使用同一次调用的状态。链接器发布的登记准备证据约束任意初始堆和登记表。它核验进入用户工作体前的每次登记、结束时的登记表和将要执行的工作体。用户工作体中对实际句柄的合法性仍由调用和位置证据核对。[登记准备规则](../../prelude/lym/program/semantics/RegistrationPreparation.lymx) · [单步规则](../../prelude/lym/program/semantics/SmallStep.lymx)

未声明终止的普通 `while` 可以将一次迭代编译为登记工作体。循环继续时，该工作体带实际的新状态再次调用自身。闭合的有限计算仍可直接使用内核归约。[递归代码和迭代续体](../../prelude/lym/program/computation/RecursiveCode.lymx)

普通直接堆调用的工作体可以发布 `nativeFieldLayouts` 证书。调用方针对原生实参应用实际被调工作体的证书，再将其接到原调用栈。链接后的 `EntryFieldLayouts` 约束每个可达游标的名义分配请求，并证明从满足布局条件的入口堆开始，当前堆仍满足该条件。此保证也覆盖尚无应答的请求。独立客户端可从已发布接口核验这两层证书。例如，`direct(seed)` 调用 `fresh(seed)`、`change(cell)` 后读取 `cell.spare`，独立 JVM 链接得到 `3`。[共同布局规则](../../prelude/lym/program/semantics/NativeFieldLayouts.lymx)

终类参数上的直线字段读写可以在共同入口发布 `EntryDataBound`。`#reads` 和 `#modifies` 约束实际请求，纯读取允许空的修改范围。返回类型不携带引用的同类 `#noescape` 函数同时核验写入和返回中的引用流向。[访问范围](../../prelude/lym/program/semantics/EntryAccess.lymx)

普通程序先写一个字段、再写同一对象的另一个已登记字段时，可用前两次实际写入的后堆证明纯调用的静态字段前提。证明绑定源调用的对象、字段路径及写入值。中间的局部绑定留在原请求之间，字段观察属于证明，运行时不会为此增加读取。无法认证全入口布局的动态调用仍可执行随后独立建立字段值的代码。发布此类入口时，布局证书仍须另行核验。[写入与后堆规则](../../prelude/lym/program/semantics/WorkerHeapPost.lymx)

`lookupLocation` 先按分配号搜索。命中时，列表尾和自然数索引同步做结构递归，直接构造该分配的 `Location`。`lookupLocationFinds` 证明已有位置的分配号会查到相同的位置和实际描述。Kotlin 后端可以编译这套查找和读取逻辑。共享堆驱动还需要证明每个实际请求在当前堆中持有对应的位置。 [位置查找及其证明](../../prelude/lym/program/heap/Address.lymx)

这里的 `Location` 给出整个对象在实际堆世界中的带类型位置。字段或槽位的访问上界须从实际轨迹和对象体更新的证明得到，借出还须核验权限来源和归还规则。 [后续源位置设计](../roadmap/value-reference-semantics.md#带类型的存储位置)

`objectFieldAt` 使用指定堆世界中的字段位置证据读取字段。共同计算的 `EntryDataBound` 约束实际请求的访问范围。 [堆版本中的字段投影](../../prelude/lym/program/heap/ObjectAccess.lymx) · [请求范围](../../prelude/lym/program/semantics/EntryAccess.lymx)

## 保留分配位置的堆视图

`StoreView` 保存实际分配描述上的原引用。`StoreLens` 组合字段投影、更新及写后读取证明。读写要求该引用在当前堆中的 `Location`，更新写回实际的完整对象体。`ObjectLayout` 用嵌套积表示构造链上的字段，`ObjectPath` 将经过类型核对的祖先路径转换为字段投影和更新。`lookupObjectAncestor` 按深度查找布局并构造相应路径。两次父视图投影后，引用仍带有最初分配的描述与编号。 [堆视图](../../prelude/lym/program/heap/Views.lymx) · [对象布局原型](../../prelude/lym/program/heap/ObjectLayout.lymx)

含待实现抽象槽的构造链先生成受检字段草稿。每层草稿保存实际求值的父草稿和本类字段。构造完成函数逐层接收仍缺少的槽实现，并用检查过的覆盖和字段值组装普通初始化包。只有全部实现都有证据且初始化成功后才进入对象分配。

普通类以原声明类和字段名作为字段键，在分配描述中注册名义字段视图。同类型的兄弟字段以及来自不同声明类的同名字段由各自的键区分。普通类和开放类均发出 `HeapOp.readField` 或 `HeapOp.writeField`，携带实际接收者的分配编号和声明字段键。检查一次读写时，从该编号在当前堆中的分配描述查找字段，核对结果类型，再沿登记的投影读取或更新值。继承视图保留字段键。数组下标和显式类型化投影仍由各自的位置规则解释。 [字段注册](../../prelude/lym/program/heap/ObjectFieldRegistry.lymx) · [请求定义](../../prelude/lym/program/computation/Computation.lymx) · [堆上的读回证明](../../prelude/lym/program/semantics/NominalFieldReadBack.lymx)

v0.1.0 的统一安装链接收没有类型形参或成员体的普通类。主构造参数使用闭合 `Type` 类型，按是否保存及能否写入区分普通参数、稳定字段和可变字段。父类需为只含稳定字段的开放类。一次声明安装核验名义引用、可变对象体、Prelude 分配描述和字段投影。源码和独立发布工件用同一构造描述重建元数据。纯数据运行布局在准备导出签名时按受检类元数据拒绝名义引用。 [安装实现](../../src/semantics/src/main/kotlin/lymc/installation/NominalClasses.kt) · [运行布局核验](../../src/semantics/src/main/kotlin/lymc/installation/RuntimeDataType.kt)

类安装还用本次生成的读写投影核验 `SeparatedObjectFieldLayout`，把证书绑定到实际分配描述。内核逐一核对记录投影与其证明所用的积位置之间的读写等式。独立工件重放时从同一类声明重建该证书。一个字段的类、同类型的兄弟字段及积类型字段共用这一规则。[类布局证书](../../src/semantics/src/main/kotlin/lymc/installation/NominalClasses.kt) · [字段分离定理](../../prelude/lym/program/heap/ObjectProductMemberLayout.lymx)

普通 `.lym` 函数可以通过 `val cell = Cell(9, 17)` 分配对象，对已有引用写入可变字段，并在返回位置读取字段。构造使用已经求值的实参。稳定字段和父类初始化的值进入本次分配的描述，正常后继以该次分配回复的地址绑定源码引用。`Failure(): Exception("caught")` 的 `Failure` 与 `Exception` 视图因此共享原地址和消息。安装与工件重放独立核对分配描述、实际实参、回复地址、字段身份及后继绑定。源码中的稳定字段读取仍待接入。 [对应核验](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt) · [分配与重放验证](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalEffectProgramTest.kt)

`val observed = if (flag) { … } else { … }` 通过受检 Bool 消去选择一个分支计算。两个分支分别保存各自的读写顺序和局部绑定，只有选中分支的值进入共用的 Core 续体。独立对应检查核对实际条件、各个 Bool 构造子选中的分支和合流槽位。同类型的外部实参无法替代该次分支的回复。 [区域表示](../../src/semantics/src/main/kotlin/lymc/sir/SirEffectFunction.kt)

`installLinkedName` 从已核验的代码表条目和捕获环境发出登记请求。登记成功后，`RegisteredName` 保存实际回复，并以完整 `PublishedCode` 为索引。`callRegistered` 使用该回复发出同一登记表上的 `invoke`。同签名条目仍须提供与目标声明相符的 `CodeBinding`。 [登记与调用](../../prelude/lym/program/linking/RegisteredName.lymx) · [参考执行](../../src/reference/src/test/kotlin/lymc/reference/LinkedComputationReferenceTest.kt)

普通 `.lym` 的直接有状态调用在 SIR 中保留静态解析的声明与按源码书写的实参。入口按依赖次序从已安装的定义构造代码表，每个被调声明登记一次。工作体的内部参数携带代码条目、所有者等式和实际登记回复，源码局部槽位独立于这些参数。工件重放重新核对目标、实际能力的引用、实参与正常后继。当前支持闭合数据签名和已有局部值或自然数字面量实参。公开工作体的调用目前要求被调签名涉及的类型也公开。 [对应核验](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt) · [代码表组装](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramLinking.kt)

普通源码的精确类型 `catch` 使用已核验的异常类作为链接镜像的内部错误载体。已有局部引用由 `throw` 传给 Core 计算的异常出口，处理器把实际异常绑定到自己的词法槽，并从保护体失败时的堆继续。正常保护体直接把结果交给外层续体。对错误类型保持参数化的被调工作体可以在同一镜像中实例化。当前载体约束允许同一个具体异常类型，多个载体的组合和按继承关系匹配仍待接入。 [安装与重放](../../src/semantics/src/main/kotlin/lymc/installation/EffectProgramCorrespondence.kt) · [参考执行](../../src/reference/src/test/kotlin/lymc/reference/EffectProgramReferenceTest.kt)

普通效果函数可以返回嵌套元组。前端按从左到右的顺序执行成员表达式，字段读取的实际回复和先前结果随后用于构造普通 `Pair` 值。独立核验逐项检查构造器、类型实参和回复槽，参考执行把同一个返回值写入实际运行证书。 [源码与工件核验](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallReplayTest.kt) · [参考执行](../../src/reference/src/test/kotlin/lymc/reference/EffectProgramReferenceTest.kt)

普通效果函数的裸 `#nothrow` 由安装器对同一个受检工作体生成 `WorkerNormalExits`，覆盖它在任意受检运行状态下的全部完成轨迹。结构化证明检查实际分支与请求续体；保护体失败时，核验处理器的正常出口。库工件记录源码声明的承诺，重放重新生成证明并提交内核核验。显式证明块和未受处理器保护的登记调用仍需接入相应证明。 [证书安装](../../src/semantics/src/main/kotlin/lymc/installation/ModuleInstallation.kt) · [源码与工件核验](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectNoThrowTest.kt)

普通效果函数可以用 `#reads {cell.value}` 和 `#modifies {cell.value}` 约束入口已有对象的直接可变字段。安装器按实际形参和受检字段声明冻结地址，为同一个工作体生成 `WorkerDataAccess`。证明检查所有可达前缀中的请求，包括尚未收到回复的请求和异常发生前的写入。证书按实际位置检查许可，所以同类型的另一形参不能替换原地址，越权写入之后恢复原值也不能成立。当前支持以形参为根的直接字段范围。新分配对象的豁免、间接位置和被调工作体的范围组合仍需接入。 [请求权限](../../prelude/lym/program/semantics/RequestFrames.lymx) · [源码与工件核验](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt)

普通效果函数可为入口形参的直接可变字段声明 `#ensures {cell.value == result}` 和 `#ensures {cell.spare == old(cell.spare)}`。安装器为每条声明核验绑定到同一受检工作体的 `WorkerExitLaw`。正常出口使用实际返回值和退出堆。`old` 的证书以入口堆上同一地址和字段键的实际观察为前提。读请求提供实际回复，写请求建立新值或保持经证明分离的兄弟字段。库重放按源码声明的顺序重新核验各条证明。当前支持直接名义字段和有限控制流，被调工作体的后件组合仍需接入。 [工作体出口定理](../../prelude/lym/program/semantics/WorkerHeapPost.lymx) · [源码与工件核验](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectFieldPostTest.kt)

共同入口的 `EntryExitLaw` 将初态、所选退出及终态约束在同一次 `EntryRuns` 上。正常返回契约选择返回值，异常字段契约选择逸出异常，后者同时要求退出堆中存在匹配的名义字段位置和值。证书按实际请求、绑定及处理器组合。字段再次写入时采用新值，读字段保留堆事实。源码的异常字段后件可以同时引用异常载荷和一个接收者的一个声明字段。涉及多个不同字段的联合后件仍需相应的观察证据。前缀访问权限仍逐游标核验。 [出口规则](../../prelude/lym/program/semantics/EntryExitLaw.lymx) · [异常字段观察](../../prelude/lym/program/semantics/EntryRaisedField.lymx) · [工作体组合](../../prelude/lym/program/semantics/WorkerHeapPost.lymx)

直接函数的堆后置条件以同一受检入口计划的完成轨迹为前提。字段观察携带其所在堆版本的类型化位置证据，`old(c.value)` 使用入口堆，`old(c).value` 在出口规格中保留入口引用并读取退出堆。成功载荷和逸出异常分别确定对应的证明目标。

## 由等式证明选择执行转换

单文件编译通过 `--convert-to` 和 `--conversion-proof` 选择目标函数与转换定理。`CheckedProgram.entry` 也可接收 `ExecutionConversion`。内部认证测试可提供显式核心实参，输入值和定理按原入口的参数约束检查。

内核先在原参数上下文中检查转换等式，执行器再对目标做数据求值。启用认证时，用 `eqElim` 把给定转换定理接到目标与实际候选的等式上，最终证书绑定原入口应用和完整候选。

转换回归 核验带证明参数的原入口和实际转换目标。目标可以省去证明参数，原入口仍须取得满足该次调用前提的证据。

## 普通函数的基础安全、循环与递归

`EntrySafe` 是实际链接入口、初始状态和基础后件上的 WLP。有限工作体对任意登记表、堆及源码实参接受所需的 `NominalFieldAt` 和 `RefAt` 证据。每条可达请求在相应堆中有合法回复，正常与异常路径使用各自的后态。额外的读写许可和字段后件需要独立证明；例如临时修改未授权字段，即使恢复原值，仍会在写入处失败。[入口 WLP](../../prelude/lym/program/semantics/EntrySafety.lymx)

命名调用可以在正常返回或抛出前更新任意已获准的位置。`PositionTransport` 从那次调用的 `Runs` 推出旧分配和字段描述在后态仍然有效，调用方凭此证明下一次访问可执行。局部分配用本次分配的回执建立位置证据，局部别名沿用同一见证。跨接收者复制字段时，源值来自入口堆的实际读取。源与目标可以使用不同声明键，目标按其类型接收原生载荷，即使两个参数指向同一对象也可证明 `dst.target == old(src.source)`。处理器重新读取后堆。定向用例让两个参数指向同一对象，检查两次调用、写后异常、捕获后的另一次写入与遗漏处理器时的拒绝。[位置传递](../../prelude/lym/program/semantics/FiniteCallPositions.lymx)

测度循环的局部状态可以是原生记录或带不变量的依赖对，记录字段可以保存类型。每个实际登记的工作体保留自己的 `step`、测度和结果类型。内循环作为实际调用接入外层的一轮，严格下降在真实回边检查。带静态输入前提和异常集的循环使用同一份 `EntryCompletion` 导出基础安全、实际入口终止和允许的异常。对持续运行的入口，`certifyAdvancingEntryWlp` 需要所有可达前缀都有后继及许可；这也支持每一圈改变堆的程序。运行步数和证书搜索预算只约束工具。[测度源码](../../tests/fixtures/language/measured-heap-loops.lym)

源码中的 `#invariant { acc.count == local }` 同时引用本轮原生局部值及本轮的堆。字段观察使用这次访问的位置见证，每个回边须给出关于新堆的证据。在计数示例中，保持证明可跨越同一轮对兄弟字段的写入。若循环可以抛出声明的异常，前缀可进展和允许的异常出口都从 WLP 导出，处理器看到实际写入和异常负载。 [字段观察规则](../../prelude/lym/program/semantics/ObservedLoop.lymx) · [前缀规则](../../prelude/lym/program/semantics/PrefixEnabled.lymx)

`indexedBackingReply` 用请求携带的投影、下标和底层读取操作，把真实 `HeapStep.inspect` 的应答接到保存的数组，并证明堆保持。数组与运行堆可以处于不同宇宙层级。`arraySnapshotReply` 是二者同层的特例。已登记的不同字段键即使属于别名接收者，仍可在当前堆的布局证据下保持所观察的字段。[数组回复与字段保持](../../prelude/lym/program/semantics/ArraySnapshotFrames.lymx)

从入口内部新分配对象的循环把位置放在循环首次调用的状态中，公开前缀证书只量化源码参数及初始登记表和堆。基础安全可省略手写不变量。若声明结果性质，`EntryValuePost` 对实际成功出口核验它。带下降量和无下降量的 `countDown` 都能证明 `result == 0`，将结果改成 1 会在对应的后件失败。

在数组求和示例中，`ScanPrefix.inspect` 记录真实索引读取的回复，`write` 使用累计器的实际位置和与数组分离的证据。`completedScanSum` 对这样的读写历史证明最终累计值相对入口数组的等式。普通源码以实际循环的退出证明，把入口数组的映射和、计数增量和备用字段保持绑定在同一次公开返回。带效果的映射器每轮可从对象字段重读，经发放的工作体每次写两个日志字段。移走提供方源码后，客户端可以对自己的输入再次声明并证明这三项后件。[带效果的完整程序](../../tests/fixtures/program-contracts/effectful-mapping/review/StoredFold.lym) · [单源客户](../../tests/fixtures/program-contracts/effectful-mapping/review/StoredFoldClient.lym) · [数组读写历史](../../tests/fixtures/program-contracts/surface/MappedReadHistory.lymx)

登记组发布的 `PreparedGroup` 规则固定实际入口与准备后的状态。使用组内假设时，必须在当前登记表中以实际句柄、实参和续体取得所选工作体。一般契约需要逐成员给出推导；重复调用的自动闭合还核对入口、堆、调用目标和栈变化。已验证异签名互调，以及字段读回自身、每轮多一个返回帧的重入。[组的发布规则](../../prelude/lym/program/semantics/GuardedEntry.lymx) · [登记组的正常退出](../../prelude/lym/program/semantics/callable/LinkedNormalExits.lymx)

对有 `Nat` 度量的登记组，`measuredGroupCompletion` 在实际选中的句柄及输入上使用较小秩的完成定理。调用方从该次调用接回真实后堆和登记表增长证据。在普通源码样例中，两成员分别接受三个和四个参数，更新同一对象，返回依赖实参的向量。交换两个字段位置、调用前提为假、回边未下降或返回索引错误，各自在相应检查处失败。普通有状态单成员也能使用这条规则。对 `Nat` 的直接模式匹配可由前端取得结构度量，递归调用仍须建立严格下降；显式 `#decreases` 也在同一调用点检查。当前登记组的自动生成覆盖 `#nothrow`、静态 `#requires` 和自然数度量。递归成员的显式读写范围、`#noescape` 和动态前提需要另外的成员证明。[递归组完成规则](../../prelude/lym/program/semantics/MeasuredGroup.lymx)

对单个已选工作体，[完成定理](../../prelude/lym/program/semantics/callable/LinkedWorkerCompletion.lymx)和[访问定理](../../prelude/lym/program/semantics/callable/LinkedWorkerAccess.lymx)都能在任意给定的下降关系上归纳。`linkedWellFoundedWorkerCompletion` 从入口的可达性见证出发，每次调用都在到达的登记表中重新取得已选实现。子调用用自己的准备证据取得出口及后堆。`linkedWellFoundedWorkerAccess` 另证所有有限前缀的访问范围。两个定理的自然数版本都用严格小于关系和 `natAccessibility` 实例化。库定理的适用范围与[源码子句支持范围](../language-reference/08-effects-purity-termination.md#良基关系)分别记录。

## 阶段 A 的三个核心原型

这三个原型用 Lym 源码表达计算、执行推导及证书的规格。现行工具链的定向验收入口见 [D4 验收对照](../../examples/README.md)。

**闭包的三个层级。** `Reader` 的公开签名为 `(n: Nat) -> Word<n>`，位于第 0 层。实际捕获中有类型 `T`、一个 `T` 值和观察它的纯函数，环境位于第 1 层。解释上界取 1 时，计算语法本身位于第 2 层。程序在空状态创建闭包，以低层签名保存于新分配的堆槽，读出后才调用。`savedReaderReturns` 对任意捕获与实参给出精确结果及终态，`stepPreservesInputs` 和 `reachableProgress` 覆盖该入口的可达游标。[依赖返回原型](../../tests/fixtures/program-contracts/models/rankedcapture/SavedReader.lymx)

**互递归组的一次发布。** `GroupSite` 将外部捕获和后续工作体交给同一台已有机器。捕获正常退出后，`GroupEdge.publish` 核对新编号区间、每个新增行的捕获和实际回复，一步交出整组。捕获抛出时将抛出当刻的状态传下去。`groupCompletedPrefix` 与 `groupPrefixCompletion` 双向转换同一出口和状态下的完成证据。`groupSitePreservation` 与 `groupSiteProgress` 分别说明就绪条件沿每个合法步骤保持，以及满足条件的游标可以前进或已完成。[安装前提](../../tests/fixtures/program-contracts/models/recursion/AtomicGroup.lymx) · [单步与完成](../../tests/fixtures/program-contracts/models/recursion/GroupExecution.lymx) · [保持与进展](../../tests/fixtures/program-contracts/models/recursion/GroupSafety.lymx)

示例从有一行旧代码的登记表开始。外部捕获先写再读，得到的值由两个异签名成员共同捕获。正常路径实际经过左、右、左三个工作体。异常路径在写后抛出，最终堆保留写入，登记表仍只有旧行。证明整组契约时，`GuardedBody.call` 要求当前调用句柄、实参和实际选中工作体的证据。两个工作体各自给出局部推导后，沿任意有限执行前缀归纳，得到覆盖任意捕获值和两种签名所有实参的部分正确性。具体的 `installedSiteSafe` 直接把这份契约接到捕获读回与安装的后面。生产编译器为顶层和局部静态组生成同一个 `installGroupMembers`，一次安装后才能在续体中取得各成员的句柄。早期准备表示和原子安装在该示例中的入口及后态对应仍有独立证明。 · [组内调用规则](../../prelude/lym/program/semantics/GuardedCalls.lymx) · [成功和异常的具体证明](../../tests/fixtures/program-contracts/models/recursion/MutualInstallation.lymx)

**循环堆与依赖字段。** 程序从空堆分配两个对象，让其 `peer` 字段相互引用。从第二个对象读得第一个对象的别名，经该别名写入整个 `(n, Word<n>)`，从最初保留的引用读回。每次字段访问使用分配身份和声明字段键。`NodeStoreValid` 按物理行检查每条引用的目标在同一世界具有正确类型，遇到环也能构造有限证据。局部保持同时覆盖另一对象的载荷与当前对象的兄弟字段。`Saved` 记录把引用、已登记的闭包、依赖对的列表以及返回引用的原生纯函数放在一起；它的有效性随世界增长保持。这里的存储证明针对给定节点布局，普通用户类型的证明生成留给前端。[别名程序](../../tests/fixtures/program-contracts/models/cyclicheap/AliasedUpdate.lymx) · [逐行有效性与字段保持](../../tests/fixtures/program-contracts/models/cyclicheap/HeapValidity.lymx) · [复合值模型](../../tests/fixtures/program-contracts/models/cyclicheap/Values.lymx)

## 限制

经典选择或无实现的不透明数据不能作为可计算实现使用。结果等式只认证一次计算，不能代替任意输入规格，也不证明求值次数、运行复杂度、编译器或 Kotlin kernel 实现正确。

参考执行的宿主接口接受已构造的数据实参，并提供局部布尔缓冲区适配。共享堆入口的证据包含实际后堆。编译执行时的对象表示及别名保持见[共享堆与程序控制流](architecture.md#共享堆与程序控制流)。 [程序实例](proved-programs.md) · [通用遍历](core-deep-terms.md)
