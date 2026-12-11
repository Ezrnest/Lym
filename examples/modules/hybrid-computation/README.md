# Core 计算与执行示例

本目录用可执行程序和证明检验 Core 的共同执行规则。Program、Heap、Machine 与执行证明使用显式载荷上界，公开句柄保留声明时的层级和依赖签名。 [共同执行](../../../prelude/lym/program/semantics/Program.lymx) · [受检执行实现](../../../doc/implementation/checked-core-execution.md)

使用 v0.1.0 安装版运行[删源客户](#v010-异常事务泛型容器与环形链表)和[完整契约快排](#完整契约快排)。各用例的证据边界见 [D4 验收对照](README.md)。

| 问题 | 受检构造与观察 |
| --- | --- |
| 高层签名可以有小身份吗？ | `Ref<S,A>`、`Fn<S,A,B>` 只有一个 Nat 字段。读取需要与 scope、位置、原生槽类型均相符的 `RefAt`。写后读复用了现有 Store 定理。首次扩张创建的引用与函数组成一对；下一次扩张后，原地址、闭包行和这对值的有效性均保留。 [句柄](../../../prelude/lym/program/semantics/Handles.lymx) · [组合值证明](src/validityexample/HandlesTogether.lymx) |
| 调用时究竟由谁决定参数与结果？ | 登记行包含实际代码与捕获。查实际 ID 得到整行，再按该行的完整签名等式运输 worker。测试中输入的有效下标取决于捕获的列表，结果族取决于请求格式。两个同代码、同签名、不同捕获得到 7 和 10，另一格式返回布尔值 true。 [登记与选择](../../../prelude/lym/program/semantics/Registry.lymx) · [依赖输入与应答](src/registryexample/Dependent.lymx) |
| 调用者凭什么相信应答和后态？ | `Runs.invoke` 的前提是查得的 body 的真实执行。读、写、分配用构造性 Location 解释，普通堆步须证明登记表保持。正常续体和异常处理器都从子执行给出的后态继续。 [共同执行](../../../prelude/lym/program/semantics/Program.lymx) · [具体堆步骤](../../../prelude/lym/program/semantics/Heap.lymx) |

在任意已链接表上，完整代码绑定决定符号槽所指的工作体。示例在同一槽创建两个实例，分别捕获 11 和 29，再依次调用两个句柄。证明覆盖任意初始登记表和堆，也给出了把空表后件直接移到非空表的反例。[符号槽的发放与调用](src/deployed/Call.lymx) · [错槽和互换捕获](rejected/wrongdeployment/Call.lymx)

[Word](src/hybridexample/Word.lymx) 定义依赖长度的序列、重复值和倒序序列。堆程序使用这个原生类型。[组合例](src/storedcall/StoredCall.lymx) 给出以下对任意自然数的证明。

- `allocatedCallbackRuns` 分配新槽、存入函数、从该槽读回并调用。闭包写入扩张前已捕获的旧位置，返回长度为 `n`、各位均为 7 的 `Word<n>`。
- `secondCallThrows` 与 `handlerReadsPostHeap` 使用同签名的另一行。它先写入 19 再抛出，处理器读取该单元，构成长度为 `n`、各位均为 19 的结果。
- `readLengthIndexesCall` 从堆取得长度。bind 将实际值作为子调用的结果索引，最后把这个长度与对应的 `Word` 封装在同一个依赖对中。

[可执行入口](src/hybridrun/Immediate.lymx) 实际登记两个捕获并调用。它消费 [Completed](../../../prelude/lym/program/semantics/Executed.lymx) 的数据字段；附带证明把这些数据绑定到相同的调用、退出及后态。`invokeTerminal` 当前只解释查得的 body 顶层为 done 或 raise 的情况，其他 body 返回无观察。上面的读写程序有内核执行证明，共同的小步、前缀和递归运行现已连接，见下节。

调用方的正常返回断言依据同一台机器中的实际登记项及本次调用的执行推导。另一台机器中即便分配了相同编号，或另一个实例具有相同签名，也不能替换这两份证据。[保存第一个工厂实例并调用，返回依赖长度的 Word](src/returnclient/ClosedWord.lymx) · [同工厂、同捕获的另一实例不能替换证据](rejected/exchangedcallback/Entry.lymx) · [接收实际执行证据的源码调用方](src/returnclient/Call.lym) · [入口证据和执行推导反例](rejected/othercall/NormalReturn.lymx) · [缺少入口证据的普通调用](rejected/missingcallentry/Call.lym)

## 语义模型与反例

- 生成器通过实际对象槽取回递归闭包。每次回调更新计数，逐前缀保持备用字段。将不下降的工作体换进同一登记行后，每次有限观察仍须进展，递减工作体的完成证书无法用于它。 [生成器](src/cycle/Generator.lymx) · [逐前缀字段保持](src/cycle/Spare.lymx) · [不下降工作体](src/cycle/HeapLoop.lymx) · [借用完成证书](rejected/nondecreasingheap/FabricatedReturn.lymx)
- 从空堆分配对象、登记工厂、调用返回的闭包是同一次计算。另有在写后抛出的工厂中使用旧句柄的嵌套场景。登记增长须保持旧行；使用只预留、尚未发放的句柄会违反有效性。 [同一执行证明](src/cycle/FactoryReturn.lymx) · [嵌套与异常](src/factoryexample/Execution.lymx) · [提前调用反例](rejected/unissuedhandle/WrongEnabled.lymx)
- 倒序生成器的规格包括序列内容、计数增量和备用字段。用其他数替换实际回复仍可能保持长度，内容义务必须区分它。两个对象各存一个闭包，覆盖字段后调用旧句柄仍应修改原捕获。 [倒序入口](src/lowersample/CountdownGenerator.lym) · [完整契约](surface/DeclaredCountdown.lym) · [保存与覆盖](src/lowersample/ReplaceGenerator.lym)
- 跨层工厂、高层消费者以及独立提供方同站点编号的场景分别检查代码、捕获、签名和实际结果的绑定。 [低层提供方](open-provider/src/openprovider/Issue.lymx) · [高层消费者](open-client/src/openclient/Client.lymx) · [双提供方客户](open-link/ordinary/client/Use.lym)
- 数组回调先向已授权的实际槽写入，再读取整个字段。正常后件绑定实际索引、写后堆和其余槽的保持。 [回调证明](src/placeclient/Call.lymx) · [回调权限](../../../prelude/lym/program/semantics/StructuralConditions.lymx) · [错槽](rejected/structuralpermission/NeighbourWrite.lymx) · [错后态](rejected/structuralpost/BeforeWrite.lymx)
- 两个异签名成员共享实际接收者和后堆。嵌套部分循环须把内层退出的堆交回外层，异常出口保留抛出前的写入。数组快照与取样值的证明须使用实际索引。 [互递归](surface/MeasuredHeapPeers.lym) · [嵌套循环](surface/NestedFieldLoops.lym) · [循环异常](surface/UnmeasuredFieldInvariant.lym) · [数组观察](surface/SnapshotRound.lym) · [扫描规格](surface/SumMappedLaws.lym)
- 私有区间的完成证明区分空区间、函数返回、跳出和继续至耗尽。有限遍历另核对原异常及写后状态、提前退出后的余段，和返回同一结果却额外写入的变体。 [私有区间](surface/PrivateRange.lym) · [有限遍历](surface/FiniteSteps.lym) · [异常处理](surface/FiniteTraversal.lym) · [余段定理](surface/ArrayTraversalRuns.lymx)

## 单例冷编译时限

单例按完整源码及其证明依赖冷查。每例 Lym 冷编译上限为 180 秒，宿主编译、独立核验与 JVM 运行单列。 [验证口径](../../../doc/implementation/performance-validation.md)

## v0.1.0 异常事务、泛型容器与环形链表

在仓库根目录执行以下命令。每组都发布逻辑接口和 JVM 库，核对两个工件的摘要，删除提供方源码，再让另一工作目录中的客户冷查、编译、链接和运行。每个客户必须通过空公理检查。

```sh
./gradlew :toolchain:installJvmDist :toolchain:installDist :runtime-jvm:installDist
python3 examples/modules/hybrid-computation/check_published.py \
  src/toolchain/build/install/lymc/bin/lymc src/runtime-jvm/build/install/lym/bin/lym \
  --maintenance src/toolchain/build/install/lymc-checker/libexec/lym-maintenance \
  --case transactions --case containers --case ring --case universe-factory \
  --case ranked-reply --case dependent-generator --case bound-slot --case proof-package \
  --rejections --output build/hybrid-customers
```

| 原样提供方 | 客户检验的结果 |
| --- | --- |
| [异常事务](surface/Transactions.lym) | 正常转账后的余额为 14 和 12。两个异常路径都保留实际异常对象，余额分别为 19 和 7、14 和 7。[四种准入结果与转发契约](surface/client/TransactionClient.lym) |
| [泛型容器](containers/src/containerlib/Container.lym) | 客户使用公开模型、依赖于元素类型的证据和泛型实例运行，返回 `(1,(false,true))`。[运行入口](containers/src/containerclient/Main.lym) · [模型客户](containers/src/containerclient/ModelAccess.lym) |
| [环形链表](ring/src/rings/Nodes.lym) | 客户消费插入后保持成环和保留备用字段的定理，运行返回 `true`。[证明客户](ring/src/ringclient/Entry.lymx) · [运行入口](ring/src/ringclient/Main.lym) |
| [带前件的泛型虚方法](containers/virtual/BoundSlot.lym) | 客户通过父类型调用，证明回复等于本次接收者的 `accepted`，并检查读写范围。保存方法、两个别名与空闲对象得到 `[23,3,23,11,7]`，两份 `Journal` 的观测为 `[19,19,1,27,4]`。改用另一对象或只授权父类型的一个字段均被拒绝。 [客户与具名契约](containers/virtual/client/BoundSlotClient.lym) |

只传一个 `--case` 可选择单组。`--maintenance` 另启进程，仅凭客户源码和已发布接口重放具名证明。事务客户的 `forward` 核对终止、访问权限和两个出口，容器客户的 `publish` 核对模型后件，环形链表客户的 `eliminateInsertion` 与 `spareSurvives` 核对环和备用字段。抽象定理按接口摘要导入。

`--rejections` 把每个反例的指定变更应用到一份新的原例项目，并检查报错所在的源码文件、声明及诊断。客户一侧的反例只取得已发布的逻辑接口。上面七组共 33 个反例，其中事务 8 个、容器 5 个、环形链表 9 个、带前件的泛型虚方法 8 个，三个高阶基础用例各 1 个。逐例记录在相应案例的 `rejected/` 目录。

事务客户核对两个出口和显式回滚。扩展规格 `nested` 还要求在效果守卫与两层 `finally` 之间合成下降证明，完整组合待验。 [嵌套清理规格](surface/TransactionCleanup.lym)

在 512 MiB JVM 堆上，用同一份 [Transactions.lym](surface/Transactions.lym) 对照 `97c861cfb` 的修改前后，源码检查和首次安装从 33.97 秒降到 20.54 秒，主线程累计分配从 60.25 GB 降到 32.07 GB。两次测到的 37 份本地证明均有 32,016 个按对象身份去重的 Core 节点、60,484 条子边。改动先沿实际出口已知的等式找路径，只在需要时启动带类型转换的搜索。[出口等式的构造](../../../src/semantics/src/main/kotlin/lymc/installation/ExitObservations.kt)

在随后集成高阶工厂的 `38115ab9c` 快照上，同一输入的一次冷测得到下表。构造回调包含构造时调用的类型转换，首次核验统计该包进入 `checkTheorem` 的时间，两个阶段扣除了相互嵌套的开销。独立重放在源码检查结束后从同一已安装环境另建 kernel。计时只覆盖该包的本地证书，分配量为主线程累计值。该快照的 37 份证明共有 32,132 个不同节点、60,756 条子边。

| 阶段 | 次数 | 秒 | 分配 |
| --- | ---: | ---: | ---: |
| 冷源码检查与首次安装全程 | 1 | 17.685 | 32.129 GB |
| 其中，证明构造回调 | 34 | 12.665 | 27.380 GB |
| 其中，本地定理首次核验 | 37 | 0.074 | 85.0 MB |
| 另行重放本地证明 | 37 | 0.064 | 86.3 MB |

### 高阶工厂与生成器

工厂可以返回捕获可变对象的 `#nothrow` 闭包。它的返回证书把本次调用交付的句柄、被选择的工作体和返回时的登记表联系起来。客户可以保存这个句柄，或写入字段再读出调用。跨库回归用初值为 10、20 的两个对象调用同一工厂；删除提供方源码后，客户得到两个旧值 10、20 和两个写回值 30、40。交换同类型句柄或删掉工厂的返回证据会在独立核验时被拒绝。 [删源客户](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt) · [返回证据及篡改回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectInterfaceReplayTest.kt)

从参数对象读取回调时，字段证据对应这次入口的实际对象、字段和堆。写入同一对象的另一个字段后，可以凭字段分离证明继续使用该证据。已经读出的旧句柄在字段被替换后仍可使用。[参数对象与覆盖写入回归](../../../src/toolchain/src/test/kotlin/lymc/toolchain/FieldLoadedCallbackTest.kt)

同一泛型工厂可以捕获 `Nat` 或 `Higher : Type 1`。发放的函数按实际参数和应答的 universe 构造句柄，私有工作体保留捕获所需的 universe 绑定。用上面的命令选 `--case universe-factory` 核对原样提供方和另一项目的客户。删源后客户分别调用这两个句柄，从高层应答中取值，得到 `(11,29)`。将 `Higher` 显式作为 `Type 0` 的实参时，客户检查拒绝该次调用。[原样工厂](surface/UniverseFactory.lym) · [独立客户](surface/client/UniverseFactoryClient.lym)

`--case ranked-reply` 的工厂捕获由两个运行字段组成的 `Elevated : Type 1`，返回公开别名 `Reader`。客户从实际收到的低层 `Reply<n>` 构造高层观察，并重放任意 `n` 的回复编号保证。输入 7 的 JVM 结果为 `(29,7)`，把后件改成下一请求的编号会被拒绝。 [提供方](surface/RankedCaptureReply.lym) · [独立客户](surface/client/RankedCaptureReplyClient.lym)

`--case dependent-generator` 使用对象自身字段中读回的函数递归生成 `Vec<A,n>`。删源客户重放泛型转发函数的长度与 `#nothrow` 保证。JVM 核对三个 17 和计数 4，并覆盖空向量与布尔元素。把传入的长度改成 `Succ(n)` 却继续承诺长度 `n`，在转发函数处拒绝。 [提供方](surface/DependentGenerator.lym) · [泛型客户](surface/client/DependentGeneratorClient.lym)

带完整契约的生成器还要求对任意种子、长度及入口计数证明向量内容、调用次数和备用字段保持。私有工作体已能为实际递减的重入提供完成证据。外层三个后件仍待一次完整的源码检查与删源客户重放。覆盖字段后分别调用已保存句柄和新句柄的完整契约也留待后续。两项开发在本轮收尾时暂停。[完整生成器](surface/SeededGeneratorContract.lym) · [双回调的原样规格](surface/ObservedSlotCallbacks.lym)

同一生成器的删源客户还执行两个边界。长度为零时得到空向量、调用计数为 1；换用布尔种子 `true` 和长度 2，得到两个 `true`、计数为 3。另一个删源工厂客户在字段覆盖前保存旧句柄，先调用新句柄，再调用旧句柄，最后两个对象的值分别为 50 和 40。[生成器边界客户](surface/client/GeneratorBoundaries.lym) · [跨库回调运行回归](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt)

## 第三方为已发布的工作体证明定理

上面命令中的 `--case proof-package` 分三次发布和使用代码。`act` 提供方公开 `act.record` 所用计算的入口视图，同时公开签名相同的 `clear` 入口。拿走提供方源码后，独立的 `laws` 包证明相同接收者的准备过程相同、这次写入保留已登记行。拿走证明作者源码后，第三个项目用两份指定摘要的接口组合证明自己的定理，并链接原 JVM 库。在输入 29 上，两个工作体的观察分别为 `(29,29)` 和 `(29,0)`。省去证明包会在 `import laws.*` 处失败，把第二项结论换到 `clear` 会在定理处失败。`--maintenance` 分别重放作者的两条定理和客户的组合定理。[公开的计算入口](user-proofs/published/act/Entries.lymx) · [证明包](user-proofs/src/laws/Updates.lymx) · [第三方证明](user-proofs/published/thirdparty/Use.lymx)

## 完整契约快排

在仓库根目录用 v0.1.0 安装版验收完整快排。

```sh
./gradlew :toolchain:installJvmDist :runtime-jvm:installDist
JAVA_OPTS=-Xmx512m python3 examples/modules/hybrid-computation/quicksort/check.py \
  src/toolchain/build/install/lymc/bin/lymc --lym src/runtime-jvm/build/install/lym/bin/lym
```

脚本逐级发布 `swap`、`partition` 和 `quicksort`，每次发布后移走提供方源码。独立客户通过公开契约取得分区和排序保证，并在 JVM 上从原始输入排序，检查子区间外的哨兵和别名。验收核对分区与排序的证明擦除，并分别拒绝不下降的分区回边、不下降的两条递归调用，以及将右递归入口错绑到左递归前的数组快照。 [分阶段计时](../../../doc/implementation/performance-validation.md#完整程序成本)

`--only ranges` 单独核对跨库区间权限，`--only recursive-ranges` 检查递归程序中越界写入后再恢复仍被拒绝，`--only order` 检查分区与排序的顺序证明。

## 复现

运行上述安装版客户和快排命令。有限前缀的点名重放、伪造完成的拒绝见[前缀证明的正反例](prefix-evidence)。

### 有状态循环

将完整 `cycle` 包及其 `Word` 依赖置于独立源码根。`startToFinish` 从空堆开始，证明同一次工厂执行分配对象、登记实际捕获、把新句柄交给调用方，再从字段取回该句柄并递归生成倒序 `Word<n>`。后堆保留备用字段，计数变为 `Succ(plus(count,n))`。其余工厂定理核对终止、逐前缀可推进和句柄发放前后的有效性。

非递减工作体的 WLP 保证每个可达前缀可进展且备用字段保持。空堆上的未授权写没有应答，权限仍须在应答之前检查。末尾三条负例分别在 `premature`、`borrowed` 和 `uncheckedRequest` 的证明义务处因类型不符而退出 1。

```sh
./gradlew :toolchain:installDist
checker=src/toolchain/build/install/lymc-checker
example=examples/modules/hybrid-computation
proofs=$(mktemp -d)
mkdir -p "$proofs/cycle" "$proofs/hybridexample" "$proofs/unissuedhandle" "$proofs/nondecreasingheap" "$proofs/replyonly"
cp "$example/src/cycle/"*.lymx "$proofs/cycle/"
cp "$example/src/hybridexample/Word.lymx" "$proofs/hybridexample/"
cp "$example/rejected/unissuedhandle/WrongEnabled.lymx" "$proofs/unissuedhandle/"
cp "$example/rejected/nondecreasingheap/FabricatedReturn.lymx" "$proofs/nondecreasingheap/"
cp "$example/rejected/replyonly/UncheckedRequest.lymx" "$proofs/replyonly/"
"$checker/bin/lymc" check --cold --json --source-root "$proofs" "$proofs/cycle/FactoryReturn.lymx"
for proof in startToFinish factoryTerminates factoryPrefixesEnabled pendingHandleUnavailable issuedHandleEnabled; do
  "$checker/libexec/lym-maintenance" replay "cycle.$proof" --dependencies --source-root "$proofs" "$proofs/cycle/FactoryReturn.lymx"
done
"$checker/libexec/lym-maintenance" replay cycle.repeatingPrefixesEnabled --dependencies --source-root "$proofs" "$proofs/cycle/HeapLoop.lymx"
"$checker/libexec/lym-maintenance" replay cycle.generatorTerminates --dependencies --source-root "$proofs" "$proofs/cycle/Termination.lymx"
"$checker/libexec/lym-maintenance" replay cycle.unansweredWriteHasNoReply --dependencies --source-root "$proofs" "$proofs/cycle/UnansweredWrite.lymx"
"$checker/bin/lymc" check --cold --json --source-root "$proofs" "$proofs/unissuedhandle/WrongEnabled.lymx"
"$checker/bin/lymc" check --cold --json --source-root "$proofs" "$proofs/nondecreasingheap/FabricatedReturn.lymx"
"$checker/bin/lymc" check --cold --json --source-root "$proofs" "$proofs/replyonly/UncheckedRequest.lymx"
```

## 适用范围

同一命名域内的身份由当前 world、登记表和增长证据解释。公开构造一个编号只得到句柄，执行读写或调用还需相应证据。当前可为复合值构造有效性证明；一般存储良构、所有捕获与不透明载荷的自动验证、合法程序进展仍属于后续工作。普通读写和对象分配保持原表；受检的闭包创建在程序体内追加一行，同一调用与异常栈继续执行。旧表上的读写执行可以整体嵌入动态机器。下层模型可直接返回分配编号，供定理和运行诊断使用。普通源码通过调用和捕获的共享关系观察闭包。 [身份裁决](../../../doc/language-reference/07-expressions-statements.md#代码名与闭包实例)
