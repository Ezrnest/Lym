# 独立发布的集合库与客户

[English](README.en.md) · [验证脚本](../../tools/check_collections.py)

在仓库根目录执行以下命令。验证脚本用临时目录发布示例库，核对接口及 JVM 工件摘要，移除提供方源码与构建缓存，再用独立的客户项目编译、链接和执行。最后将同一客户替换为越权访问和错误契约用例，逐一核对拒绝原因。脚本无需修改本机的标准库安装。

```sh
./gradlew :toolchain:installJvmDist :runtime-jvm:installDist
python3 tools/check_collections.py array-list
```

## 复用已编译的客户

脚本并行发布原实现和两个变体，各有独立的源码目录、安装目录和缓存。列表的兼容变体从前向后复制扩容前的元素。树的兼容变体让主实现的 `contains` 经 `get` 判断键是否存在，同时交换双向树查找的比较次序和右旋中两次独立写入的顺序。脚本检查主实现的字节码确实新增了这次调用，客户分别验证命中和删除后的未命中。脚本要求公开接口逐字节相同，JVM 实现摘要不同。它在只有工件的新目录中调用 `link-jvm`，核对客户类文件的每一个字节和实际装入的库，再执行相同用例。错用旧库摘要和错误的客户摘要都必须失败。

另一变体分别削弱列表 `capacity` 和树 `size` 的返回值保证，所有公开 JVM 方法描述符保持不变。脚本先要求新版通过独立发布，再验证原客户无法链接。脚本为缓存试验单独复制一套发布物和客户，避免更换库时影响并行的 JVM 构建。保持这份项目、版本、缓存和客户源码不变，替换成弱接口后，客户的后件也必须在重新检查时失败。恢复兼容版本后再核对选中的公开接口和信任摘要。

## 运行成本

脚本用 JDK 28 的类文件接口给[临时副本插入计数器](../../tests/installed-toolchain/collections/Meter.java)。原始发布物仍由独立客户直接执行和重新链接。计数器记录实际走到的 JVM 指令，包含局部辅助函数，不计测试程序自身。对本轮新分配的数组按身份记录每个槽的首次成功写入，后续写入单独计数。直接数组赋值和反射赋值采用同一规则。这里没有测量 JIT 优化后的物理分配字节数。探针耗时包括计数和断言开销。

- [列表探针](../../tests/installed-toolchain/collections/array-list/Costs.java)从容量零起连续尾插，分别统计扩容次数、搬移量、初始化槽数和新建的 `some` 包装。逐次核对容量、有效槽身份和读写次数，另查重叠视图、原地转换、首尾及中间插删、自身追加、快照和空闲槽释放。空表的初始分配单独排除。尾插 65,537 次时扩容 18 次，搬移 131,071 项，共初始化 262,143 个槽，没有额外的整段复制。
- [树探针](../../tests/installed-toolchain/collections/tree-map/Costs.java)按升序和固定种子的乱序插入、查询、覆盖和删除。主实现 [`TreeMap`](#带黑高和条目证明的可变树) 在更新时重建路径，按页统计访问和分配。
- [双向链接的对照实现](#原地更新的双向节点) `LinkedTreeMap` 每次插入新键恰建一个节点，覆盖、读取、删除与遍历不建树节点。探针按节点身份去重统计读过的节点，另计字段读写、比较、旋转与 `some` 包装。16,384 个键时两组查询最多分别读 26、17 个不同节点。两次 `forEach` 均读 98,303 次节点字段，没有构造列表。显式快照各分配 16,384 个列表单元。

这些结果只覆盖探针给定的规模和次序。宿主探针直接使用 JVM 入口，输入满足本次测试的调用条件。普通 Lym 客户仍须通过独立的源码和契约检查。

## ArrayList

[实现](array-list/stdlib/lym/collections/arraylist/ArrayList.lym) · [客户](array-list-client/src/app/Main.lym) · [逐组预期](../../tests/installed-toolchain/collections/array-list/Expected.json)

`empty<A>()` 和 `withCapacity<A>(n)` 都承诺终止、无异常且不读写已有存储。两者都保证长度为零、逻辑内容为 `List.nil<A>`，容量分别为零和 `n`。独立客户的 `fresh` 仅用接口重建这些保证。依赖记录 `Storage` 中的 `ghost capacity` 约束可变数组长度。扩容先复制有效前缀，再一次替换整份记录。JVM 上列表直接保存数组引用，从数组读取容量，无需为这份记录另建对象。每个有效槽都保存 `some`，因此合法的 `none` 元素与空槽有别。删除和清空释放空闲槽的引用。自身追加只读入口时的前缀。

[扩容与计费定理](array-list/stdlib/lym/collections/arraylist/Growth.lymx)和 `reserve` 使用同一个 `expandedCapacity`。它选取请求值与原容量两倍中的较大值。正常返回的 `reserve`、`add` 给出入口容量、请求值和实际出口容量间的 `Reserved` 证据，构造器私有。客户的 `appendOne` 在任意已证前缀上经别名尾插，凭此证据延长 `AppendTrace`，并用 `appendCosts` 证明从空表成功尾插 `n` 项的累计搬移量至多为 `2n`，初始化量至多为 `4n`。显式预留另计。`measuredAdds` 从空表验证两次连续尾插。将请求值[错写成原长度](../../tests/installed-toolchain/collections/array-list/RejectedGrowthTrace.lym)会在客户的后件处失败。把策略改成只增加一格会使增长规律证明失败。

客户 `reserveExtra` 在 `Nat` 上计算所需长度和可能的倍增量。已有容量够用时无需倍增。需要增长时，客户用 `reservationBound` 和本次 `Reserved` 证据证明新容量不超过业务限额。成功和失败都保持长度和内容，失败还保留原存储。当前容量为 2 时，申请 3 个槽可能得到 4 个。只检查[原容量与请求均不超限](../../tests/installed-toolchain/collections/array-list/RejectedQuota.lym)无法证明这条后件。`quotas` 用 1 到 5 的小限额核对拒绝时的异常身份。JVM 资源耗尽另行处理。

[前缀复制](array-list/stdlib/lym/collections/arraylist/PrefixCopy.lymx)的 `Copied` 同时记录复制区间、实际读值、写后数组及已计搬移步数。每步从一端扩大区间一项，`copyLength` 证明步数等于区间长度。倒序和[正序](../../tests/installed-toolchain/collections/array-list/ForwardBody.txt)的循环后件都要求步数等于入口有效长度。每次扩容按新容量计初始化量。证明中的计数和历史全部擦除。JVM 探针另行核对真实指令次数，捕获实现中可能多出的读写。

`reserve(m)` 与 `add(x)` 均已证明终止。`reserve(m)` 正常返回时保持长度和元素序列，容量不小于原容量和 `m`。抛出程序异常时，长度、容量、`allocation` 所观察的存储记录及元素序列全部保持。客户中的 `reserveAlias` 通过别名证明了两组后件。客户只需写 `xs.contents == old(xs.contents)`，无需导入数组模块。

[序列模型](array-list/stdlib/lym/collections/arraylist/Contents.lymx)从本次观察的实际存储读取前 `length` 个槽位，按顺序收集每个 `some` 的载荷。嵌套选项中的 `some(none)` 会贡献一个元素。模型对含空槽的中间状态也有定义。序列相等本身不能证明前缀无空槽，或计数等于序列长度。

[逻辑模型](array-list/stdlib/lym/collections/arraylist/Occupancy.lymx)把同一堆上的四项观察和证明放在 `xs.model` 中。`criterion` 证明序列长度等于逻辑计数（`xs.dense`）当且仅当每个有效槽都已占用。`agreement` 在这个前提下给出容量界和每个下标对应的值。`outside` 说明逻辑区间以外观察到 `none`，物理槽位的清理由写入操作另证。`measuredSize` 只靠模型和 `size` 的契约取得这些性质，普通 `count` 仍只需读取长度。模型只用于证明。

空表满足 `dense`。尾插和单点替换把该条件从入口传到正常出口。客户的 `one` 和 `changed` 验证了单元素列表的精确内容、长度和这个条件。仅凭普通参数类型[假定任意输入都满足它](../../tests/installed-toolchain/collections/array-list/RejectedOccupancy.lym)会被拒绝。

`add(x)` 正常返回时长度加一，内容等于入口序列在尾部追加 `x`。抛出时保持长度和内容。证明先在扩容前后对齐两份逻辑快照，再用 `getUpdatedOther` 证明前面的槽位都不变，用 `getUpdatedSame` 证明新增的最后一个槽位就是 `some(x)`。客户 `appendTwice` 连续通过两个别名调用，正常返回时追加顺序为 `x`、`y`，抛出时保留零次或一次追加。交换两个元素的[错误后件](../../tests/installed-toolchain/collections/array-list/RejectedAppend.lym)无法成立。客户 `grow` 还使用入口序列长度不超过入口计数的保证。每次追加只读取一次存储字段。容量足够时直接写入旧数组，否则在新数组中复制前缀并写入新增项，最后替换记录。保存逻辑快照不额外读取存储或复制数组。

扩容先检查两处存储分离、长度不超过旧容量，再由新容量不减推出目标界限。`copyPrefix` 以 `SizeRange(0,count).descending()` 倒序复制，在这三个静态前提下证明终止、无异常、只读源数组和只写目标数组。它把两份入口快照、剩余区间和每一轮的真实写后快照联系起来。退出时源数组不变，[区间定理](array-list/stdlib/lym/collections/arraylist/PrefixCopy.lymx)保证目标前缀逐项等于入口的源值，尾段仍为目标入口值。前缀可以为空，源和目标的容量可以不同。更换为[正向复制](../../tests/installed-toolchain/collections/array-list/ForwardBody.txt)也须满足同一后件。把赋值改成写入空槽即使保留所有证明语句，仍会在回边失败。

[按位置读取](array-list/stdlib/lym/collections/arraylist/Positions.lymx)的公开观察 `xs.at(i)` 只看逻辑区间。越界时为 `none`，有效的嵌套空值为 `some(none)`。`get(i)` 正常返回时，入口和出口的 `at(i)` 都等于 `some(result)`，且不写入。[`set(i,x)`](array-list/stdlib/lym/collections/arraylist/Replacement.lymx) 只允许写入口存储选中的数组，正常返回时有 `at(i) == some(x)`。两者都证明终止并在程序异常时保持序列。写入还在两种出口保持长度。客户 `setAndRead` 不导入数组模块，通过别名读回刚写的值。将后件换到[任意另一位置](../../tests/installed-toolchain/collections/array-list/RejectedPosition.lym)会被拒绝。

整表规律显式使用 `listSize(contents) == length.toNat`。在此入口条件下，`readsElement` 给出序列下标处的元素，`writesElement` 给出 `replaced` 对整条序列的单点替换。`replacedSize` 和 `replacedAt` 分别说明长度和目标位置。一般下标规律通过对前缀长度归纳证明。上述别名读回的等式不需要这个附加条件。

`snapshot()` 复制槽位，保留引用元素的身份。`view(xs,start,end)` 建立半开区间，每次使用都核对整个区间是否仍有效。只读操作可凭 `#modifies {}` 推出未写的观察保持不变。`view` 保留内容等式以提供入口数组的位置证据，`ArrayView.set` 显式证明其他位置在写入后保持不变。扩容后视图读取当前数组，缩短可能使它失效，插入可能改变同一下标对应的元素。

`view` 保证返回的窗口引用原列表并保留两个端点。`length()` 成功时证明两端有序、末端不超过当前列表长度。访问权限沿只读的 `owner` 选择当前列表及入口数组。`get` 保持内容，`set` 给出对 `start + i` 的单点更新。客户 `overlap` 为任意元素类型证明从 `[0,3)` 的下标 2 写入后，在 `[2,5)` 的下标 0 成功读取就会得到该值。[声称下标 3 也被改写](../../tests/installed-toolchain/collections/array-list/RejectedWindow.lym)会被拒绝。

[区间定理](array-list/stdlib/lym/collections/arraylist/Windows.lymx)把成功访问的相对下标换算成半开区间内的绝对位置。若一个区间的末端不大于另一个区间的起点，两侧的位置必不相同。`set` 还保证其他位置的 `at` 不变。客户 `adjacent` 据此证明向 `[0,2)` 写入后，`[2,5)` 的每个槽仍保存原值。[把重叠位置当成未改写的位置](../../tests/installed-toolchain/collections/array-list/RejectedAdjacent.lym)会失败。槽值相等只保证所存引用的身份，不保证元素对象的字段没有变化。

[计数探针](../../tests/installed-toolchain/collections/array-list/Costs.java)让相邻位置持有同一个对象，核对开窗和取长度都不读取槽位。扩容前后通过重叠窗口写入各一次，分别核对读写次数、共享元素的身份和相邻槽的保持。扩容后的写入只到达新数组，探针保留旧数组的引用作对照。

`get`、`set`、`removeAt` 的入口前提要求 `i < length`，`insert` 允许 `i == length`。判定使用已求值的接收者和当前逻辑长度，先于方法体中的重入检查。客户用有预留空间的空类型列表、未占用槽位和别名缩短后的过期下标检验这些界限。

客户依次运行基础更新、四种原地转换、跨类型映射与折叠、筛选与短路、共享视图、引用元素、重入、长度组合和下标边界。转换失败时，处理器收到原异常，已提交的替换和回调写入保持可见。稳定插入排序按相邻逆序对交换，比较器抛错时不会留下半次交换。最坏比较与交换次数均为二次量级。

`insert(i,x)` 从最后一项开始倒序搬移，循环返回实际停下的有界下标。[区间证明](array-list/stdlib/lym/collections/arraylist/Gap.lymx)保留每一步尚未搬移的前缀，并在有效插入点证明停下的位置就是 `i`。[插入定理](array-list/stdlib/lym/collections/arraylist/Insertion.lymx)在 `dense` 下把两侧序列分别识别为 `listTake` 和 `listDrop`。客户 `prepend` 从通用规格证明头插。把头插写成[尾插](../../tests/installed-toolchain/collections/array-list/RejectedInsertion.lym)会失败。

`removeAt(i)` 在读取删除项后，从左向右读取下一格并写入当前格。[左移不变式](array-list/stdlib/lym/collections/arraylist/LeftShift.lymx)保证未读取的后缀不变。将插入的区间关系反过来使用就能[证明删除的序列规律](array-list/stdlib/lym/collections/arraylist/Removal.lymx)。正常返回时 `vacant(length)` 保证旧的末格在容量内且值为空。客户 `pop` 通过别名删除首项，在 `dense` 下证明原序列可由返回值和剩余各项恢复。[声称删掉的是第二项](../../tests/installed-toolchain/collections/array-list/RejectedRemoval.lym)会失败。

`clear` 的循环每次将一个原有槽位写成 `none`。[区间证明](array-list/stdlib/lym/collections/arraylist/Clearing.lymx)使用写入后的实际数组，说明此槽已空且后面的已清空槽保持不变。`reset` 通过别名清空后再读取长度，同时验证内容、存储身份和 `released(old(xs.length))`。这只保证列表不再通过这些槽位保留引用，其他持有同一元素的对象仍可使用它。[清空后再次追加](../../tests/installed-toolchain/collections/array-list/RejectedRelease.lym)不能继续声称原区间全空。

显式 `snapshot()` 逆序读取有效区间并将元素放到新列表头部。[逐次读取的证明](array-list/stdlib/lym/collections/arraylist/Snapshot.lymx)将未读前缀和已构造的列表拼接到同一份入口序列。客户 `saveAndAdd` 保存快照再通过别名追加元素，证明原快照保留旧序列，当前序列恰好多出尾项。[把快照等同于更新后的序列](../../tests/installed-toolchain/collections/array-list/RejectedSnapshot.lym)会失败。客户保存可变计数器后又修改其字段，运行中仍可通过快照中的原引用看到新值。

`addAll(ys)` 捕获双方入口长度。扩容只替换目标表的记录，并证明原来的源数组不变。不同表从该源数组顺序读取。容量足够时，自追加直接读取目标表的前缀。扩容时统一从旧源数组读取，完成两段复制后才替换记录。两条[循环证明](array-list/stdlib/lym/collections/arraylist/Appending.lymx)都把实际写入的槽对应到源前缀，自追加还逐步证明旧槽不变。正常出口的内容等于两个入口序列依次拼接。两个入口都满足 `dense` 时，结果也满足它。异常出口保持目标表的内容和长度。

独立客户 `join` 接受任意两个列表，`twice` 把同一引用作为两方，均证明了内容、长度和异常保证。[颠倒拼接顺序](../../tests/installed-toolchain/collections/array-list/RejectedJoin.lym)会失败。计数探针还检查预留足够空间后追加空源、另一张表和自身时，原数组及已有元素的包装身份均保持。

客户还通过公开逻辑属性 `length` 和 `limit` 验证正常出口。工厂创建长度为零、容量与指定值相等的列表。`add` 与 `insert` 各增长一项，`removeAt` 减少一项，`clear` 后长度为零，`addAll` 的长度等于双方入口长度之和。`grow` 通过别名连续更新，`twice` 证明自身追加使长度翻倍。`initialized` 用工厂和容量查询的保证证明初始容量。`reset` 证明清空后查询得到零。这些证明适用于任意满足签名的输入，不保证调用必然正常返回。

### 现场遍历

`forEach` 和 `foldTotal` 进入循环时各读一次逻辑长度和存储，用 `for (i in count.indices)` 遍历有效前缀。下降量 `minus(count.toNat,i.toNat)` 只供证明使用。两者不写入可变状态。[独立客户](array-list-client/src/app/Main.lym)的 `readThrough` 通过别名取得快照，再执行可能抛错的遍历，仅凭公开写范围即可证明两种出口都保持列表。带状态的访问与短路查询只写回调状态，客户仍可从写范围推出列表保持。原地变换和排序可改写槽位，客户分别验证了长度和存储保持。先通过别名改写列表再调用只读方法，不能把调用时的内容当作更早的入口内容。见[正常返回反例](../../tests/installed-toolchain/collections/array-list/RejectedFrameAlias.lym)和[异常反例](../../tests/installed-toolchain/collections/array-list/RejectedFrameFailure.lym)。

[探针](../../tests/installed-toolchain/collections/array-list/Costs.java)分别统计这两种遍历在发布物中执行的指令。两者各读取底层数组恰好 `n` 次，写入零次，游标使用整数，不调用 `BigInteger`。探针还检查 `NEW`、`Integer.valueOf` 和 `intValue` 的次数不随长度增长，宿主回调内部的分配另计。循环使用私有的 `readSlot`，它保留物理越界和空槽检查。公开的 `get` 仍须判定调用者给出的逻辑下标。

`snapshotWalk` 在遍历前取得快照，通过别名清空原表后仍依次取得 10、20、30。每次向另一个列表追加时，`appendKeeping` 依靠写范围证明独立计数器在两种出口都不变。

`forEach` 允许回调抛出异常，要求它不访问可变状态。正常和异常出口都保持原长度和内容。[通过别名清空正在遍历的列表](../../tests/installed-toolchain/collections/array-list/RejectedReentry.lym)在绑定回调时失败。需要更宽权限时，`forEachGuarded` 显式选择运行时重入检查，清理路径会释放标记。

`forEachWith<S,step>(state,visit)` 允许闭包读写指定的 `VisitState<S>.value`，要求它终止、无异常并且每次把入口值 `s` 改为 `step(s,item)`。遍历从实际数组顺序读取。成功时每项都有值，出口状态等于[从入口值开始逐项计算](array-list/stdlib/lym/collections/arraylist/Traversal.lymx)的结果。证明中的 `step` 和槽位历史均不传给 JVM。[探针](../../tests/installed-toolchain/collections/array-list/Costs.java)对 0、1、257、4097 项核对每项恰好读取一次、依序调用一次，遍历过程中不构造新数组和列表。

独立客户用同一遍历证明了两件事。`countAll` 的计数等于任意初值加列表长度。`trace` 每次把当前元素放到记录头部，保留重复项。运行用例从 7 开始，空表返回 7，访问四项后通过别名读到 11。[写另一个计数器](../../tests/installed-toolchain/collections/array-list/RejectedVisitor.lym)和[每次加二](../../tests/installed-toolchain/collections/array-list/RejectedStep.lym)都无法提交逐次加一的证明。

`forEachUntil<S,plan>` 允许回调更新指定状态后抛出给定的异常。入口满足 `dense` 时，[逐步证明](array-list/stdlib/lym/collections/arraylist/Search.lymx)确定第一次要求中断的位置。抛出时保留该次写入和原异常，后续元素不再访问。正常返回时状态等于对整个入口序列的折叠。两种出口都保持列表内容。

独立客户调用 `recordUntil`，从日志 `[9]` 出发，依次将 `[3,2,3,7]` 中的元素放到日志头部。遇到 3 时在第一项停止，得到 `[3,9]`。遇到 7 时在末项抛出，找 8 时正常结束，二者的日志相同，客户另查异常身份以区分两条路径。[抛出前漏记最后一次访问](../../tests/installed-toolchain/collections/array-list/RejectedVisitStop.lym)和[经别名读取列表](../../tests/installed-toolchain/collections/array-list/RejectedVisitRead.lym)都无法通过检查。

### 按公开序列折叠

`foldTotal(initial,step)` 接收一个全函数，按下标递增使用上次的累计值和本次取出的元素。空表返回初值。正常返回时结果等于 [`foldValues`](array-list/stdlib/lym/collections/arraylist/Folding.lymx) 对入口序列的左折叠，`forEachWith` 的最终状态也满足同一个公式。`visitFold` 按前缀长度归纳，证明逐槽转移等于按序列折叠。

客户 `checkBoth` 证明了用头插法处理任意输入时，这两种调用给出相同的列表。`checkedFold` 证明初值 `[9]` 和输入 `[3,2,3,7]` 得到 `[7,3,2,3,9]`，空输入保持 `[9]`。[丢掉初值的声明](../../tests/installed-toolchain/collections/array-list/RejectedFoldInitial.lym)会被拒绝。JVM 探针对每次调用核对输入元素和累计值。遍历自身每项读一次，不写入，不复制源数组。

### 按受检比较器原地排序

`sortTotal(o)` 接收 [`Order<A>`](../../prelude/lym/collections/sorting/Order.lymx)。它包含非严格比较函数 `le`，以及比较失败时反向关系成立和关系传递的证明。比较函数为全函数，不能修改或读取捕获的可变状态。[插入排序的证明](array-list/stdlib/lym/collections/arraylist/Ordering.lymx)使用与[两个纯排序算法](../program-contracts/README.md#一份排序协议两种算法)相同的 `SortedAs`。正常出口的序列是入口序列的排列，且每个元素按 `o` 的比较都排在其后续元素之前或与之等价。正在进行受保护的遍历时，方法在写入前抛错。

内层循环只在相邻两个槽位顺序错误时交换。每次交换后，把当前元素向左移一个位置。证明中的 `pendingSort` 记录如何从更短前缀的插入结论恢复原问题的结论。外层循环每次将有序前缀增大一项。两个循环的读写范围都在入口长度以内。公开后件还保证存储、容量、长度不变，`readUnchangedTail` 给出保留区间中任意有效槽的读取等式。

[客户](array-list-client/src/app/Main.lym)通过别名从同一份后件分别取得排列、有序性和序列长度保持。改用[另一个比较器](../../tests/installed-toolchain/collections/array-list/RejectedOtherOrder.lym)或[把全部元素丢弃](../../tests/installed-toolchain/collections/array-list/RejectedDroppedValues.lym)时无法通过。JVM 探针用空表以及 1、2、17、257 项的顺序、逆序和重复值输入核对实际比较和交换次数。每次比较读两个槽，每次交换写两个槽，已有槽内的包装对象随交换移动，数组和空闲区保持原状。最坏情况下比较和写入次数为二次量级。探针未统计比较函数内部的分配。

### 映射和筛选

`collectTotal`、`mapTotal` 和 `filterTotal` 声明 `#reads {this.contents,this.length} #modifies {}`。写入新分配的目标数组不改变任何入口位置。客户在没有提供方源码时仍可证明源表保持。禁止读取源表内容的[过滤程序](../../tests/installed-toolchain/collections/array-list/RejectedFilterRead.lym)会被拒绝。

`collectTotal` 接受全函数 `A -> Option<B>`，按下标递增处理每个输入。遇到 `none` 时保留已写前缀，遇到 `some(y)` 时在末尾写入 `y`。输出长度的上界随写入函数返回的下标传递。[前缀定理](array-list/stdlib/lym/collections/arraylist/Collecting.lymx)保证成功时结果恰为按这一规则得到的有序序列。写入函数的 `#modifies` 仅包含目标数组。

`mapTotal` 对每项返回 `some(f(x))`，结果等于入口序列的 `List.map`，长度不变。`filterTotal` 只保留满足判定的项，顺序和每个保留值的出现次数不变。两种方法均保持源表的长度、内容和存储。结果的容量等于入口长度，有效区间内没有空槽，`separateStorage` 保证结果和源表使用不同的底层数组。元素本身可以是引用，不要求复制引用所指的对象。分配后做一次存储身份判定，后续写入使用已经取得的分离证据。

[独立客户](array-list-client/src/app/Main.lym)验证 `[3,2,3,7]` 筛出两个 3。[仅保留一个 3](../../tests/installed-toolchain/collections/array-list/RejectedOmitDuplicate.lym)不能通过。执行检查还覆盖映射为列表或布尔值，分别修改输入和两个输出，再通过各自的引用核对内容。[JVM 探针](../../tests/installed-toolchain/collections/array-list/Costs.java)按输入长度核对回调顺序、源数组读取和目标初始化。每个结果使用一个新数组，每个保留项写入一次。探针未计入回调内部创建的数据和通用整数运算的临时分配。

### 首个决定结果的元素

`findWith` 和 `anyWith` 在第一次得到 `true` 时停止，`allWith` 在第一次得到 `false` 时停止。三者使用同一段 `seekWith` 循环。回调只读写指定的 `VisitState<S>.value`，保证终止且不抛出异常。[TestPlan](array-list/stdlib/lym/collections/arraylist/Search.lymx) 描述回调如何用本次调用前的状态和当前元素计算答案与后继状态。

`searchResult` 在命中时给出一个有效下标，证明更早的下标都未命中，返回的是这个位置的元素，状态恰好推进到该次调用之后。无命中时全部元素都已测试，状态经过完整折叠。空表的 `findWith` 返回 `none`，`anyWith` 返回假，`allWith` 返回真。状态转移可以保持原值，单看最终状态无法区分这种回调的调用次数，因此还单独核对了实际调用。

[客户](array-list-client/src/app/Main.lym)用公开后件和自然数判等定理证明 `locate` 返回的元素等于查询值。客户把每个输入放到日志头部，能区分重复项、首项和末项命中及查找失败。[只记录命中项](../../tests/installed-toolchain/collections/array-list/RejectedSkippedTests.lym)违反回调后件。JVM 探针核对空表及 1、257、4097 项的实际次序和读数。每次测试只读一项，得出结论后不再调用。遍历不分配数组和列表，命中时构造一个 `some`，未命中时复用 `none`。

在 `dense` 前提下，这三个查询都排除了内部异常。`get` 还要求先通过逻辑下标判定。`appendTwice` 证明两次尾插无论正常返回还是抛出，都保持入口的 `dense`。客户 `mappedSum` 从空表构造 `[10,20,30]`，逐项加一再折叠求和，证明结果为 63。

### 原地转换与失败

`mapInPlaceWith<S,plan>(state,issue,update)` 用 `#satisfies(updateContract<A,S>(plan,issue), state = state.value)` 约束每次调用。回调只读写该字段，先更新它，然后按入口状态和输入决定返回新值或抛出指定异常。列表长度和存储身份在两个出口都不变。入口有效槽已满时，出口仍然如此。

[前缀证明](array-list/stdlib/lym/collections/arraylist/InPlace.lymx)从入口的每个槽和初始状态计算第 `k` 次成功后的状态。正常返回时全部替换完成。若入口允许写入且有效槽已满，抛错时有某个 `k < length`，前 `k` 项已按顺序替换，从下标 `k` 起保持原值。回调状态包含失败这一次的写入，异常与 `issue` 相同。若入口正在进行受保护的遍历，方法可能在调用回调前就拒绝写入。

[客户](array-list-client/src/app/Main.lym)证明输入 `[10,20,30,40]` 从零计数、第三次失败时不能正常返回。`recover` 捕获原异常后证明计数为 3，内容为 `[11,21,30,40]`，别名在执行时读到相同结果。改成[抛出新异常](../../tests/installed-toolchain/collections/array-list/RejectedExceptionIdentity.lym)、[漏掉失败写入](../../tests/installed-toolchain/collections/array-list/RejectedFailedWrite.lym)、[写第二个计数器](../../tests/installed-toolchain/collections/array-list/RejectedOtherState.lym)、[多计一次](../../tests/installed-toolchain/collections/array-list/RejectedFailureCount.lym)或[声称失败槽已经提交](../../tests/installed-toolchain/collections/array-list/RejectedFailedSlot.lym)都无法通过检查。

[三方发布测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/ArrayListCallbackJvmTest.kt)把更新函数单独发布。移走列表和更新函数的源码后，客户再次证明第三次失败的结果，随后链接执行。更换中断次数、错误对象或状态对象，或额外写入另一字段，都会使检查失败。

JVM 探针检查空表及 1、4、257、4097 项的首次、中间、末次失败和全部成功。每次回调读取一项，每次成功写入一项，不复制数组，不构造列表。静态方案和历史不出现在生成的方法参数里。

### 查询保证

两个容器都提供[只读计算属性](../../doc/language-reference/09-state-heap-snapshots.md#只读计算属性)。用 `xs.size` 和 `tree.size` 读取当前元素数，用 `xs.capacity` 读取容量，用 `xs.isEmpty` 判空。[列表客户](array-list-client/src/app/Main.lym)的 `lengths` 用 `for (i in xs.indices)` 在进入循环时取得一次范围。之后改变列表长度也不会改变已取得的范围。修改操作仍用方法调用，例如 `xs.clear()`。

两个容器的 `size` 和列表的 `capacity` 都承诺终止、无异常、不发布接收者、仅读取接收者且不写入。两个客户的 `count` 分别重用这些保证。列表客户还证明取大小前后容量相等，只需公开的只读保证，无需查看 `capacityOf` 如何解释存储。

## TreeMap

[树形与查找定理](tree-map/stdlib/lym/collections/treemap/Shape.lymx)用任意载荷表示键值项。旋转保持整个中序序列，遍历长度等于节点数。以空叶黑高为零，合法黑根树的黑高 `b`、节点数 `n` 和任意向下查找访问量 `k` 满足 `2^b ≤ n + 1`、`k ≤ 2b`。对三个节点全黑的树，删去任一黑叶却保持另一叶为黑会使两条外侧路径的黑高不同。两种方向重新着色后的树都已证明平衡。这里的前提是有限树上的结构关系，实际可变链接是否在每次操作后满足这些关系仍需独立证明。

[实现](tree-map/stdlib/lym/collections/treemap/TreeMap.lym) · [客户](tree-map-client/src/app/Main.lym) · [逐组预期](../../tests/installed-toolchain/collections/tree-map/Expected.json) · [内部检查](../../tests/installed-toolchain/collections/tree-map/Audit.lym)

```sh
python3 tools/check_collections.py tree-map
```

`empty<K,V>(before) using (laws)` 把[顺序证明](tree-map/stdlib/lym/collections/treemap/Order.lymx)绑定到实际传入的纯比较函数。严格先于关系须反自反且传递，其补关系也须传递。库由此证明非对称性、键等价关系以及等价键在任意节点上的两次比较结果都相同。独立客户分别给出自然序、捕获不可变方向的顺序和按字段投影的证明。降序函数不能沿用升序证据，纯比较器不能读取可变方向开关。运行时只传比较函数。

当两次反向比较都为假时，两个键代表同一绑定。覆盖保留首次插入的代表键并返回旧值。`snapshot()` 返回按顺序排列的不可变 `Entry<K,V>` 列表。`LinkedTreeMap` 的现场遍历沿父边回溯，使用常数个游标。抛错时不再访问下一项，清理路径释放重入保护。

[公开映射规律](tree-map/stdlib/lym/collections/treemap/Mapping.lymx)用 `binding(o,k,xs)` 查询有序条目序列，`revised(o,k,w,xs)` 表示按旧代表键修改。`w` 取 `Option.some(v)` 表示插入或覆盖，取 `Option.none` 表示删除。对满足顺序规律的比较器和任意严格有序的条目序列，已证明新序列仍严格有序、查询目标得到 `w`、查询其他等价类保持原值。删除缺失键时序列不变。大小定理同时覆盖四种操作。独立客户合成了等价键覆盖和对其他键的保持证明，反例错误地主张覆盖会换掉原键。

### 带黑高和条目证明的可变树

[公开方法](tree-map/stdlib/lym/collections/treemap/TreeMap.lym)只改写接收者的一份状态记录。记录包含顺序、大小和根。[树节点和修复](tree-map/stdlib/lym/collections/treemap/Ranked.lymx)用两个索引记录每棵子树的黑高和中序条目序列。一个 `Page` 存一个黑节点，或者把黑节点及其左红孩子合存。孩子都是同一黑高的黑根子树，空叶黑高为零。这样无法构造连续的红节点或两侧黑高不同的树。

修改沿搜索路径建立新节点，未涉及的子树直接共享。插入分裂向上一层交还两个等高子树和一个支点。删除时，单侧少一层黑色可以从兄弟借位或合并，合并后的缺口可以继续向上传递。删去内部支点时，`takeMin` 交还后继和删除它后的右子树。每个中间结果的类型都同时约束黑高和顺序。根可以升降一级，最终计数必须等于新序列长度，才可替换记录。没有向客户公开写入子树的途径。

`get`、`contains` 和 `snapshot` 只读。两种写操作都保证返回入口的绑定，并用 `revised` 指定出口的完整序列。客户的 `storeAndRead` 对任意键值证明通过别名写入后读回该值。`staged` 插入 3、2、1，覆盖 2 再删去 3，证明快照恰为 `[(1,10),(2,22)]`。改成删除 4、在合并时重复旧支点、丢失黑高缺口、漏写新根均使证明失败。

`unpack` 把真实根映射到二叉树。对每个 `Page`，`balancedPage` 证明红黑性质，`unpacked` 证明把中序条目接到任意尾部恰好得到序列索引的值。`installedHeight` 和 `installedPath` 由此把树高和路径定理中的节点数替换成接收者的条目数。查找和更新每次递归选择一棵低一层的子树，取后继也只向下一层。回程在每层至多检查相邻兄弟。下面的字节码计数另行检查实际访问量。

黑高、序列索引和证明不产生运行副本。显式快照才分配结果列表。16,384 个键时，升序和固定乱序两次测试中，查找最多分别访问 14、11 个不同的 `Page`，一次更新最多新建 27、21 个。计数含路径重建及修复，未计入其他对象的分配。

### 顺序、日志和中断

`TreeMap.forEach` 以键、值为实参，回调不能读写可变存储。`forEachWith<S,plan>(state,issue,visit)` 可以读写指定的 `state.value`，一次传给回调一个完整条目。`walkContract` 约束每次调用使用的旧状态、这次条目和两种出口。`walk` 从入口序列按顺序累积状态，遇到第一次停止请求时先保留该次写入，再报告失败。方法的两种后件把该结果与实际状态、出口和原异常关联。两个方法都保持条目序列。

每个游标栈帧保存一个尚未访问的条目及右子树。栈的类型索引是所有剩余条目。`advance` 取出首项，沿右子树最左路径补充栈帧。剩余序列的长度严格下降，不需要运行时的额外计数器。完整遍历压入且消费每个绑定恰好一次。探针对每次调用检查已压入而未消费的帧数不超过树高上界，另测首项、中途和末项失败。两种遍历均不分配列表或新树节点。

[游标证明](tree-map/stdlib/lym/collections/treemap/Ranked.lymx)将两种遍历的循环不变式 `cursorBound` 与实际入栈操作相连。若入口有 `n` 个绑定，黑高为 `h`，则 `2^h ≤ n+1`。任一前缀累计入栈至多 `n` 次，当前栈深至多 `2h`，包括回调中断的情形。完整遍历累计入栈恰好 `n` 次。客户 `traceAll` 证明在任意初始日志上恰好增加 `n` 条记录。回调成本和物理分配另计。

客户的 `stopFirst` 从两项入口证明返回原异常、日志只新增键 1、整个映射保持。`loggedFirst` 从空树和空日志构造该输入并证明返回 `[1]`。将值误记作键，或试图从回调经别名删除下一项，都在绑定时失败。

### 允许中断的比较

`changeWith<S,plan>(k,w,state,issue,test)` 与 `put` 和 `remove` 采用同一套修复操作。每次实际比较都把建树时的顺序、待查键和当前支点交给回调，返回的 `Verdict<K,q>` 必须证明该次请求 `q` 的方向。可调用 `compareKeys(q)` 取得这份结果。若要在比较中修改外部状态，须满足 `comparisonContract`。它与有序遍历共用 `VisitPlan` 和 `walk`，规定每次写入、是否继续和异常身份。

`comparisons(k)` 是入口树上的逻辑请求序列。程序按需取得下一个支点，用返回结果决定路径，成功后一次装入新根。每个黑层最多两次请求，只进入一个孩子。`comparisonCost` 证明请求总数至多为黑高的两倍。抛错时保留该次写入，映射、顺序及大小不变。客户按访问逆序记日志，删除键 3 时在第二个支点 3 中断，得到 `[3,2]` 并读回旧值 30。编译器拒绝[对调比较实参](../../tests/installed-toolchain/collections/tree-map/RejectedComparisonOrder.lym)、[经别名读取树](../../tests/installed-toolchain/collections/tree-map/RejectedComparisonRead.lym)和[另抛新异常](../../tests/installed-toolchain/collections/tree-map/RejectedComparisonError.lym)。

[JVM 计数](../../tests/installed-toolchain/collections/tree-map/Costs.java)在首、中、末三个键的路径上逐支点打断删除，核对根记录身份、写入次数和调用次数。正常路径根据回调实际索取的两个键计入一次或两次顺序判定。计数中未观察到重复搜索或为逻辑请求序列建立运行列表。搜索需要与路径长度成正比的临时闭包和请求对象。

### 原地更新的双向节点

[另一种表示](tree-map/stdlib/lym/collections/treemap/Linked.lym)用 `linked<K,V>(before) using (laws)` 创建 `LinkedTreeMap`，保持已有节点的可变身份，单独检验原地写入和中间状态。

公开的 `length` 观察私有计数。工厂保证初值为零，`size` 返回入口计数并保持它。正常返回时，`put` 和 `remove` 分别用 `sizeAfterPut` 和 `sizeAfterRemove` 描述旧值选项和新计数的关系。独立客户据此证明插入新键时加一，覆盖时不变，删除命中时减一，缺失时不变。这里证明的是计数与返回值的关系。计数和实际节点数的一致性另由下面的遍历检查。

[左旋和右旋](tree-map/stdlib/lym/collections/treemap/Linked.lym)分别核对两个支点的实际字段。旋转把中间子树交给原根，并把原根接到新根下面。若支点不是同一个节点，新根继承原父边，两侧外子树不变。两支点的键和值保持。接回上级或换根、更新中间子树的父边、插入时分色和删除时借黑分别有自己的写范围与后件。这些辅助函数都声明 `#nothrow #terminating`。脚本同时检查交换右旋的两条子边赋值仍能通过，错接父边或写错借黑后的外侧颜色会在发布时失败。

删除双子节点时选择中序后继，依据后继原位置的颜色修复黑高。空子树没有父指针，修复循环显式传递缺失位置的父节点与方向。修改链接后直到修复结束都不调用比较器。

脚本在临时模块中把内部检查与实现放在同一文件。检查程序交叉枚举五个键的全部插入和删除排列，共 14,400 组。它独立遍历每次操作后的树，核对根色、键界、父边、红节点、黑高、键值和节点数。还检查两侧全黑树删除、四组 63 键单调序列和一组混合序列。断开父边、把根改红、删除黑叶后漏修黑高都应被检测。独立客户另用未插入测试代码的发布工件运行。

双向链接的全树检查覆盖上述有限输入。参见[验收目标](../../doc/roadmap/v0.1.2/tree-map.md)。
