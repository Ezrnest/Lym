# 从独立发布的工厂返回依赖回调

本例的验收条件是，另一个模块能恢复已发布的工厂，调用同一处 lambda 创建的不同闭包，并保留各自的捕获及复制后的共享关系。[生产接入范围](../../../../doc/language-reference/capabilities.md)

提供方 A 发布 `makeCallback(cell,savedValue,create,finish)`。工厂选择自己的代码位置，以原引用和长度为 1 的原生序列构造捕获，执行一次创建，再把实际返回的低层 `Fn` 交给续体。函数的公开结果族为 `Sample<Nat,1,n>`，其中 `n` 是最终调用者传入的长度。工作体 `sample` 在调用时读取捕获的地址，由这次观察构造其依赖结果。 [工厂](../open-provider/packages/openprovider/Issue.lymx) · [工作体和规格](../open-provider/packages/openprovider/Sample.lymx)

## 普通工厂的编译与运行

普通工厂接收 `Cell<Nat>` 和要保存的值，构造 `env` 后返回 `{ n -> sampleWorker(env,n) }`。普通编译器检查该 lambda 的代码、实际捕获及结果族。JVM 使用同一份执行上下文创建和调用每个实例，工作体在调用时读取 `env.cell.value`。[普通工厂](../open-provider/surface/Factory.lym)

显式模型的 `factoryWorkerAgreement` 与 `factoryCaptureAgreement` 分别证明已发布模型的工作体和捕获满足规格。客户端从模型工件恢复 `observedFactoryWorker`，用它证明实际读请求结束时的结果和后态。普通源码和显式模型各自通过检查，二者对这个工厂的联系由下列行为用例核对。[模型的发布契约](../open-provider/packages/openprovider/Agreement.lymx)

普通源码的 JVM 验收使用一个调用方。它将两次工厂调用返回的闭包分别存入两个 `Box`，再用 `Box(original.callback)` 将左回调复制到第三个字段。原字段和右字段应分别读到 11、29。执行 `left.value = 47` 后，依次调用原字段、复制字段和右字段，预期读到 47、47、29。整个程序只观察单元的值。同一调用方也从独立工件编译。移除提供方源码后，它从接口恢复工厂与 `Sample`，字节码调用提供方接收当前执行上下文的 `makeCallback` 和 `Sample.getFresh`，与提供方 JAR 链接后仍读到这五个值。[普通调用方](surface/Aliases.lym)

## 同一次高层执行

B 在 `Heap.{1}` 和一张已有一行的登记表中执行发布后的 A。B 把 A 请求的创建解释为 `HeapOp.create`。受检步骤要求代码位置对应实际代码，并要求捕获当时指向该堆中的 Nat 槽。步骤追加携带实际捕获的行，将新分配的身份交给工厂。生成的公开句柄仍属 `Fn.{0,0,0}`。创建与调用的操作边界根据实际 ID 和完整签名在高层与低层句柄实例间转换。 [高层解释及证明](packages/openclient/Client.lymx)

`restoredFactoryReturnsToCaller` 给出一个完整的 `Runs.bindOk`。等待工厂的 B 拿到返回值，在同一堆中分配含原生类型、该类型的值和低层回调的 Owner。接着 B 改写 A 捕获的原地址，再从分配所得的位置读回 Owner 并调用。对于任意初值、新值和请求长度 `n`，结果保留 A 保存的序列，新序列恰由 `n` 个新值构成。后堆含原 Owner 及已改写的单元。工厂返回后的读写调用证明通过共同的 `inLiveHeap` 定理复用。 [共同执行](../../../../prelude/lym/program/semantics/FactoryMachine.lymx)

同一发布的泛型 `sample` 和 `observedSample` 还在 `A = Type : Type 1` 上读取实际存储的原生类型。`A = Nat` 的实例覆盖工厂创建、取回和调用，第二种实例单独验证工作体的层级参数化。

`publicHandlesSurviveExtendedWorld` 在同一个高层解释上界内追加一个代码声明及其闭包，并实际分配 Owner。原有的低层引用和依赖回调作为一对原生值保持有效。代码扩张证明要求旧句柄在新登记表的原位置选中原声明和原捕获。唯一的捕获转换沿同一完整声明的等式调整键所依赖的类型。 [代码表扩张](../../../../prelude/lym/program/linking/CodeTableExtension.lymx) · [闭包登记扩张](../../../../prelude/lym/program/semantics/CodeWorldExtension.lymx)

`restoredProviderAfterAppend` 复用旧代码表下的写入、读回和调用证明，在扩张后的实际登记表中运行同一个程序。回调读取原捕获地址的新值，返回原生依赖结果。后态同时记录更新后的堆和保留新增闭包的登记表。这条规则适用于登记表固定、堆可变化的有限执行。 [共同执行扩张](../../../../prelude/lym/program/semantics/CodeWorldExecution.lymx)

## JVM 执行及新身份重命名

B 的可执行程序连续调用已发布的工厂两次，两次请求来自同一代码位置，捕获不同的单元。B 将两个句柄分别存入 Holder，再从左 Holder 的字段读出原句柄存入第三个 Holder。三次调用各自从字段查表取得实际捕获，再进入 A 的工作体。内核定理 `freshRenaming` 覆盖任意长度为 `k` 的初始登记表。两个新实例的模型编号为 `k` 和 `k+1`，三个字段的读数始终是 11、29、11。 [同一可执行入口和定理](packages/openrun/Main.lymx)

| 调用前的表 | 模型记录的两个新编号 | 原字段、右字段、复制字段的读数 |
| --- | --- | --- |
| 空 | 0、1 | 11、29、11 |
| 已有一行 | 1、2 | 11、29、11 |

该 JVM 观察以原生列表解释登记和读取。高层类型、原地堆写入及完整后态由上面的共同执行证明覆盖。此处的新身份定理针对同一工厂的这两个分配，不假设任意程序或任意代码替换均保持行为。

## 当前验收入口

跨层工厂、依赖回复及基础生成器通过 `check_published.py` 的 `universe-factory`、`ranked-reply` 和 `dependent-generator` 验收。三个客户分别在移除提供方源码后检查、重放和运行。[独立验收命令](../../../installed-toolchain/program-contracts/README.md)
