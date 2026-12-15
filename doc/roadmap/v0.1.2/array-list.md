# ArrayList 核心验收

[版本计划](README.md) · [可变索引与对象状态](dependent-state.md) · [函数契约与高阶组合](callable-contracts.md) · [TreeMap 核心验收](tree-map.md)

[列表优化记录](array-list-optimization.md)说明 `forEach`、`foldTotal`、`copyPrefix`、`mapInPlaceWith` 等循环的迁移、保持性条款的推导和下标成本。

验收从定长缓冲区开始，逐步增加存储替换、可变长度和未知回调。配套的 LymStdlib 0.1.2 已提供 `ArrayList<A>`，与树和数学模块共同发布的结果见[验收记录](acceptance.md)。以下是独立客户的目标写法，示例中的断言均需由公开契约和库定理建立。

```text
val xs = ArrayList<Nat>()
xs.add(10)
xs.add(20)
xs.add(30)

val ys = xs.map { x -> x + 1 }
val sum = ys.fold(0) { acc, x -> acc + x }

check { xs.size == 3 }
check { ys.size == xs.size }
check { sum == 63 }
```

**执行进度**　[独立发布示例](../../../examples/verified-collections/README.md)已有依赖存储记录、基础操作、共享逻辑区间和下列高阶操作。二十九组客户结果覆盖原地转换和现场遍历的首项、中途、末项失败与全部成功，以及比较器中断、别名长度变化和小容量限额。独立客户已凭公开逻辑属性和后件证明构造器的空内容与指定容量、连续尾插的序列顺序与异常前缀、两次增长、自身追加的完整序列与清空归零。读写、插入和删除已将逻辑下标判定放入公开前提，移走源码后也按当前长度判断。底层数组仍有独立的物理界限检查。开放效果版本保留运行时重入保护，带受检协议的遍历按实际读写范围检查回调。

[独立客户](../../../examples/verified-collections/array-list-client/src/app/Main.lym)的 `three` 和 `mappedSum` 已核验开头的例子。客户用 `appendTwice` 经别名追加前两项，再追加第三项，证明正常返回的列表长为 3、内容为 `[10,20,30]` 且有效槽无缺失。`mapTotal` 采用加一的全函数，`foldTotal` 从零累加。仅凭公开契约和库定义，客户证明映射保持长度、结果有效槽无缺失，求和正常返回 63。[漏掉加一](../../../tests/installed-toolchain/collections/array-list/RejectedMappedSum.lym)时相同的求和结论无法成立。

[七个操作的公开读写范围](array-list-optimization.md#公开读写范围)已经覆盖预留、追加、插入和全函数收集。客户 `snapshotWalk` 取得显式快照后经别名清空原表，仍按顺序访问三项。用同一个清空动作重入现场遍历时，受检回调在绑定时失败，开放回调则由运行时保护拒绝。

## 从定长到扩容

存储的容量仍是数组类型的索引，已改为 `ghost` 构造字段。JVM 上列表的存储字段直接持有数组，用 `mutableArraySize` 读取容量。[布局检查](../../../tests/installed-toolchain/collections/array-list/Costs.java)要求该字段是数组，并逐次比较实际长度和公开容量。槽位保留 `Option` 包装。

**扩容后件**　[实际扩容方法](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/ArrayList.lym)在已有容量足够和更换存储两条正常路径上都证明长度保持、容量不减并满足请求值。异常出口保留旧长度、旧容量和原存储记录。[分库客户](../../../examples/verified-collections/array-list-client/src/app/Main.lym)用别名转发两组保证。

`copyPrefix` 已在两个不同长度的数组上证明终止、无异常、读写上界、源快照保持及[前缀复制](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/PrefixCopy.lymx)。反向与正向循环在回边上都须证明实际堆满足区间命题。[序列模型](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/Contents.lymx)已将逐槽复制证明转为前缀序列相等。`reserve` 在正常与异常出口均证明 `this.contents == old(this.contents)`，独立客户通过别名转发该保证。`reserve` 和 `add` 已证明终止。`add` 的正常后件将实际写后的序列与入口序列追加一个元素联系起来，异常后件保持内容和长度。客户 `appendTwice` 经过别名验证两次尾插的顺序，第二次失败时第一次的结果仍可见。所有前缀的逻辑序列长度都不超过计数。`Copied` 的步数索引按每次搬移的读值和写后快照递增。每步扩展一个相邻位置。`copyLength` 证明步数与区间长度一致，正反向复制都在退出时交还有效长度次搬移。

[有效前缀定理](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/Occupancy.lymx)已证明 `dense` 等价于所有有效槽都已占用。此时长度不超过容量，且每个下标对应同一个公开序列元素。构造器建立 `dense`，尾插、插入、删除和单点替换正常返回时保持它。批量追加要求双方入口都满足它。独立客户从空表构造、追加、替换到读回单元素序列，全程只用公开后件与模型定理。连续两次尾插的正常和异常出口都已证明保持入口的 `dense`。开放效果版本仍需分别证明保持性。

[定长缓冲区示例](../../../examples/program-contracts/buffer/buffers/Buffer.lym)已用私有数组字段验证了槽位写入、整个数组的更新等式和计数器更新。[独立客户](../../../examples/program-contracts/buffer/bufferclient/Main.lym)能够为任意元素类型和长度证明同下标写后读，回调只能访问公开观察选定的范围。[双数组用例](../../../src/toolchain/src/test/kotlin/lymc/toolchain/IndexedEffectProgramTest.kt)核验同一对象上两个数组字段与计数器交错更新时彼此保持。

1. **定长 Buffer。** 沿用[独立发布的 Buffer 用例](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt#L1178 "aPublishedBufferKeepsItsLengthIndexOnOneSharedEntry")，验证 `Index<n>`、固定长度替换、别名可见性和浅快照。在此基础上使用 [MutableArray](../../../prelude/lym/collections/array/Mutable.lym) 的单槽读写，验证未修改位置保持。
2. **可扩容 Buffer。** 把容量及相应数组封装进[依赖记录](dependent-state.md)，用 `backing = Storage(newCapacity, newData)` 整体替换。拒绝只改变容量、拼接不匹配的数组或对独立字段联合赋值。从零容量起步，分别走无需扩容、恰好填满和连续扩容路径。每次替换都保留有效前缀和接收者身份。复制中途抛出时，验证已经发生的外部写入仍可见，本次替换未发生，新存储未泄漏。
3. **ArrayList。** 将逻辑长度与物理容量分开。通过[逻辑属性](dependent-state.md#按需定义逻辑观察与范围)公开 `contents` 和存储范围，隐藏扩容策略、槽位编码和辅助证明。客户可以观察公开的 `size` 与 `capacity`，不得依赖未承诺的具体增长倍数。

泛型 `A` 无需默认值。参考表示可使用 `MutableArray<Option<A>, capacity>`，有效区间 `[0,size)` 全部为 `some`，尾部为空槽。读取 `size <= i < capacity` 的槽作为元素必须被拒绝。空类型也可以创建带预留空间的空列表。`ArrayList<Option<T>>` 中合法的 `none` 元素必须与空槽可区分。

## 基础操作与模型规律

下表用 `s` 表示入口的 `old(contents)`，`n` 表示它的长度。`++` 和半开区间切片是描述序列关系的数学记号。每项还须满足公开读写上界、异常保证和对象不变式。

| 操作 | 正常出口要求 | 边界验收 |
| --- | --- | --- |
| `empty()`、`withCapacity(c)` | 内容为空，后者容量至少为 `c` | `c = 0`，元素没有默认值 |
| `size`、`capacity` | `size == n`，`size <= capacity` | 空表、满表、扩容后 |
| `get(i)` | 要求 `i < n`，返回 `s[i]`，不写入 | 有静态证据时省去判定，动态越界在进入方法体前失败 |
| `set(i,x)` | 要求 `i < n`，仅将位置 `i` 替换为 `x` | 首尾、重复设置、别名读回 |
| `add(x)` | `contents == s ++ [x]` | 首次插入、满容量、重复元素 |
| `insert(i,x)` | 要求 `i <= n`，得到 `s[0:i] ++ [x] ++ s[i:n]` | 插入首尾，重叠区向右搬移不覆盖未读元素 |
| `removeAt(i)` | 要求 `i < n`，返回 `s[i]`，得到 `s[0:i] ++ s[i+1:n]` | 删除首尾和唯一元素，左移后清除尾槽引用 |
| `clear()` | 内容为空，原有元素引用从闲置槽中释放 | 重复清空后再次插入 |
| `reserve(m)` | 保持 `s` 和长度，容量至少为 `m` 且不缩小 | 已有容量足够时不搬移，换存储后逻辑下标仍有效 |
| `snapshot()` | 返回包含 `s` 的独立不可变快照 | 后续写入不影响旧槽位，引用元素仍指向原对象 |
| `addAll(ys)` | 追加 `ys` 的入口序列 | 空源、两不同对象、`xs.addAll(xs)` 恰好得到 `s ++ s` |

`addAll` 已通过[两个追加循环](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/Appending.lymx)证明终止和完整的入口序列拼接。自追加先用 `sameRef` 的成功证据证明两个入口观察相等，随后逐次证明读取范围内的槽未变。需要扩容时，先把旧目标前缀复制到新数组，从原来的源数组继续追加，最后才替换记录。原地自追加和扩容均只判定一次容量是否足够。长度和内容在异常出口均保持。客户 `twice` 证明结果为 `s ++ s`，`join` 验证任意源表。[交换两个入口序列](../../../tests/installed-toolchain/collections/array-list/RejectedJoin.lym)不能通过。

[下标读取](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/Positions.lymx)和[单点替换](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/Replacement.lymx)已经连接实际的 `get`、`set` 与入口序列。两个方法都证明终止。对已通过入口下标检查的 `get`，[有效前缀定理](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/Occupancy.lymx)还从 `dense` 排除了方法体内的物理越界和空槽异常。下标无效仍会在入口判定时失败。客户通过别名证明了同位置写后读，且不需要知道存储表示。把槽位下标等同于序列下标时仍显式要求入口序列长度等于逻辑计数。写范围目前约束到入口数组，进一步缩小到单槽需要在入口证明该下标也在物理范围内。

`insert` 的[右移证明](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/Gap.lymx)同时跟踪未改写的前缀和已经右移一格的后缀。实际写入新元素后，序列长度加一。在入口 `dense` 下，[内容后件](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/Insertion.lymx)恰为取前 `i` 项，接上新元素和剩余各项。正常返回还保证 `at(i)` 读回所写的值。函数体抛出时保持长度和内容。

`removeAt` 先读取要删除的元素，再做[原地左移和尾槽释放](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/LeftShift.lymx)。它证明返回值来自入口对应槽，存储身份不变，序列长度减少一项，且旧末槽仍在容量内并已清空。入口 `dense` 时，[删除规律](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/Removal.lymx)给出表中的切片等式和返回元素。异常出口保持长度和内容。

`clear` 保持存储身份，归零长度并建立空序列和 `dense`。它还[逐步证明旧的有效区间全部释放](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/Clearing.lymx)。释放命题直接观察物理槽位，不能从零长度推出。若遍历期间的重入保护或容量检查拒绝操作，长度和内容不变。

`snapshot` 以[未读前缀和已收集后缀](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/Snapshot.lymx)证明返回值等于入口的 `contents`，只读，终止，正常与异常出口都保持内容和长度。客户取快照后经别名追加一个元素，证明快照仍表示旧序列。

## 共享视图

用 `ArrayView` 检验两个窗口指向同一存储的情形。设 `left` 覆盖 `[0,3)`，`right` 覆盖 `[2,5)`。通过 `left` 改写其下标 2，`right` 应在下标 0 读到新值。对于 `[0,2)` 和 `[2,5)` 则应证明槽位不相交。若两个槽位保存同一对象的引用，还须另证对象字段上的访问互不干扰。

| 取得的值 | 后续写入或扩容后的保证 |
| --- | --- |
| 显式快照 | 保持取得时的槽位值。其他别名仍可修改引用元素的字段 |
| 以列表为接收者的逻辑区间视图 | 每次按当前存储解释。仅扩容且长度保持时原区间仍有效，缩短后需重证区间有效，插入后不能假设同一位置仍是同一元素 |
| 直接引用某次数组分配的窗口 | 数组换代后仍指向旧分配。若要继续表示当前列表，须证明存储身份有效，禁止凭长度相等自动建立这一关系 |

[独立客户](../../../examples/verified-collections/array-list-client/src/app/Main.lym)的 `current` 已凭接口证明正常返回的窗口长度与当前有效性，`overlap` 已验证上述重叠窗口的写后读。`adjacent` 依据[位置分离和其他槽保持定理](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/Windows.lymx)证明了写入前一个窗口时，后一个不重叠窗口的各槽保持原值。视图用[稳定字段路径](../../language-reference/10-contracts.md#调用后的字段保持与别名)选择当前列表。执行用例还覆盖了扩容、缩短、插入和失效拒绝。

直接数组窗口可在独立的共享数组用例中检验，列表无需向外暴露私有数组。拒绝只凭两个视图对象的身份不同就断言范围分离。允许在能证明稳定性的作用域内使用视图，完整的借用和生命周期推断留待后续版本。

## 高阶操作

同一个操作接受全函数、独立状态回调和可抛异常的回调。用[契约与效果多态](callable-contracts.md#效果与契约多态)实例化本次调用的保证。顺序、短路和失败都按真实调用记录验证。

| 操作 | 验收性质 |
| --- | --- |
| `map` | 保持长度和顺序，每个输出对应一次实际调用的成功结果。对全函数可进一步证明逐点等式 |
| `filter` | 依次判定，按原顺序保留判定为真的元素，保持重复次数 |
| `forEach` | 成功时每项恰好访问一次。独立计数器每次加一时，出口计数等于入口计数加 `n` |
| `fold` | 空输入返回初值，每一步使用上一步的实际累计值和后堆 |
| `all`、`any`、`find` | 验证空输入、首项命中、末项命中及无命中。确定结果后不再调用回调，`find` 返回第一个匹配项 |
| `mapInPlace` | 长度不变，按顺序提交成功的替换，失败时满足下述前缀保证 |
| `sort` | 在比较器满足所需顺序规律的前提下，验证有序性、排列关系及写入范围。复用[已有排序验证](../../../examples/program-contracts/quicksort)，无需以研究新算法为发布前提 |

[带状态的遍历证明](../../../examples/verified-collections/README.md#现场遍历)已从每次真实调用的后件推出成功时的顺序折叠。状态转移由客户静态指定。客户分别验证了计数和保留重复项的记录。当前 `forEach` 允许不访问可变状态的回调抛错，`forEachWith` 接受只更新指定状态的无异常回调，`forEachGuarded` 显式保留运行时重入检查。

`forEachUntil` 使用带状态的 `visitContract`，以同一份 [`TestPlan`](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/Search.lymx) 描述回调更新及首次停止条件。每次调用都依据当时的入口状态和实参决定是否抛错，两种出口都交还该次写入。正常退出时，没有元素触发停止，最终状态等于对入口序列的完整左折叠。入口满足 `dense` 时，异常只能来自第一次命中，保留这次更新及原异常。无论哪种出口，列表的内容和长度都保持。

独立客户 `recordUntil` 和 `lastLogged` 证明入口满足 `dense` 时，异常出口的日志头是被查找的元素，后面恰为首次命中前的逆序记录和原日志。[先抛错再记日志](../../../tests/installed-toolchain/collections/array-list/RejectedVisitStop.lym)和[经别名读取列表](../../../tests/installed-toolchain/collections/array-list/RejectedVisitRead.lym)都在回调绑定时被拒绝。[字节码计数](../../../tests/installed-toolchain/collections/array-list/Costs.java)核对空表、单项和多项，读取次数等于实际回调次数，没有改写或复制数组。

[`sortTotal`](../../../examples/verified-collections/README.md#按受检比较器原地排序)已对任意带全预序证明的纯比较器验证原地插入排序。两个循环均证明终止并限制读写区间。独立客户凭公开后件取得有序性、排列、长度和存储保持。允许比较器抛错的 `sort` 在成对交换前调用用户代码，异常路径目前有执行检查。

[`mapTotal`、`filterTotal` 和 `collectTotal`](../../../examples/verified-collections/README.md#映射和筛选)已证明对全函数的一次顺序扫描、所得序列、有效长度和输出存储分离。客户验证了重复值和变换前后的不同元素类型。现有 `map`、`filter` 的开放效果版本另有运行时重入检查，尚未取得同一组静态后件。

[`findWith`、`anyWith` 和 `allWith`](../../../examples/verified-collections/README.md#首个决定结果的元素)已按入口槽位和逐次回调状态证明首次命中、未命中和停止时的状态。独立客户证明查询返回的值满足指定判定，实测核对空表、重复项、首末和中途停止。三个接口接受只读写指定字段并且不抛错的回调。入口满足 `dense` 时，三个方法及其独立客户都已排除程序异常。

[`foldTotal` 和 `forEachWith`](../../../examples/verified-collections/README.md#按公开序列折叠)已分别把实际返回值和回调写入的最终状态联系到入口序列的同一左折叠。客户凭公开契约证明了逐项头插时两种结果对任意序列和初值一致，另查空表、重复元素和非空初值。开放效果的 `fold` 仍使用运行时重入检查。

### 别名与重入

现场遍历要求证明回调保持遍历依赖。首批允许写入已证独立的计数器，允许在符合契约时修改引用元素的字段。对捕获了列表别名、可能清空列表的回调，现场遍历须拒绝。将回调放进字段、绑定方法或经另一库转交后，结论相同。

目标写法中的两种遍历给出不同保证。

```text
val alias = xs
xs.forEach { x -> alias.clear() }             // 拒绝，可能破坏当前遍历
xs.snapshot().forEach { x -> alias.clear() }  // 按快照遍历，允许修改原列表
```

快照遍历需允许相应的回调效果。它冻结入口时的槽位与引用身份，元素对象的字段仍按实际堆读取。现场遍历不应隐式复制整个容器来绕开验证。

### 原地转换中途失败

**已验证**　[带状态的原地转换](../../../examples/verified-collections/README.md#原地转换与失败)以静态 `Update<A,S>` 指定转移、返回值和失败条件，用自定义协议显式绑定计数器字段和异常对象。入口 `dense` 且 `unlocked` 时，任意失败都有一个已提交前缀。其余槽位保持，状态包含失败那次调用。正常返回时前缀覆盖整个列表。两个出口都保持长度、分配身份和原有的 `dense`。独立客户通过下面的具体输入证明了失败必然发生、捕获后返回原异常及计数和内容的精确值。实际回调次序、别名结果和每个槽位的读写次数另由执行检查。

设入口序列为 `[10,20,30,40]`，外部计数器初值为零。回调每次先把计数器加一，在第三次抛出指定异常，其余调用返回输入加一。公开回调契约只允许修改计数器，并给出正常与异常后件。

将这份协议写为[自定义契约](custom-contracts.md#片段和协议)。由 `ghost fun` 显式接收计数器和指定异常，回调提供方证明实际闭包满足该协议。容器库只按协议证明遍历。每次调用的旧计数取自该次回调入口，第三次应为 2。另用同类型的第二个计数器构造反例，拒绝借用绑定到第一个计数器的证明。

| 观察点 | 预期结果 |
| --- | --- |
| 处理器收到的异常 | 与回调抛出的对象相同 |
| 列表及其别名 | 都观察到 `[11,21,30,40]`，长度仍为 4，不变式成立 |
| 计数器 | 值为 3，包括失败那次调用的写入 |
| 调用记录 | 依次收到 `10,20,30`，没有处理 `40` |

推广到任意 `k` 次成功后失败时，证明前 `k` 项已按真实返回值替换，失败项及剩余槽位保持，外部状态满足失败回调的异常后件。分别测试首次失败、末次失败和全部成功。可从[带快照的循环](../../../tests/fixtures/program-contracts/surface/SumMapped.lym)及[写后异常](../../../tests/fixtures/program-contracts/surface/RaisedFieldPost.lym)扩展。

## 独立编译与成本

[增长定理](../../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/Growth.lymx)已对与实现共用的容量函数证明取两者较大值。`Reserved` 连接实际入口容量、请求和出口容量。`AppendTrace` 从空表累积每次成功尾插的证据。[独立客户](../../../examples/verified-collections/array-list-client/src/app/Main.lym)在任意已证前缀上调用 `add`，根据实际容量变化计费。扩容时搬移有效前缀并按整个新数组计初始化量，累计搬移量至多为 `2n`，初始化量至多为 `4n`。两项均从零容量起算，排除额外的显式预留。[执行计数](../../../examples/verified-collections/README.md#运行成本)另查真实循环与这项计费的对应关系。已证步数覆盖复制关系中的搬移事件，额外的宿主指令与分配次数由探针单独检验。

[小限额客户](../../../examples/verified-collections/array-list-client/src/app/Main.lym)在 `Nat` 上核对所需长度和可能的倍增量，凭 `reservationBound` 证明预留后的容量上界。若原容量已够用，直接按现有容量判定。业务限额不足时，原存储、内容和长度都保留。[只核对请求和旧容量](../../../tests/installed-toolchain/collections/array-list/RejectedQuota.lym)会漏掉增长后的越限。

[三方独立发布](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/ArrayListCallbackJvmTest.kt)分别发布容器库和回调提供方。在隔离的客户工程中移走提供方源码后，用公开接口检查客户，生成独立链接输入，链接并运行上述例子。替换满足同一公开承诺的实现，检查客户类文件不被重写。修改回调写上界、移除模型规律或错换闭包证据时，检查器或链接器须在相应边界拒绝过期材料。

| 项目 | 验收方法 |
| --- | --- |
| 常用操作 | `get`、`set`、`size` 以及容量充足的 `add` 为 O(1)。检查字节码和分配记录，无整数组复制或仅为证明创建的对象 |
| 增长 | 从零容量开始保证进度，使用几何增长。对从空表连续尾插 `n` 项，证明累计搬移量为 O(n)，记录扩容次数和搬移元素总数，核对均摊 O(1) |
| 线性操作 | 搬移已有 `n` 项耗时 O(n)，另计新容量的分配和初始化。`insert`、`removeAt` 最坏 O(n)。单次线性遍历自身 O(n)，另计回调成本 |
| 容量边界 | 核验加法、倍增和目标容量。用小上限覆盖拒绝路径，区分显式业务限额与 [JVM 资源错误](../../language-reference/06-types-and-propositions.md)，不依赖真实耗尽内存 |
| 数据布局 | `Index<n>` 保持机器整数表示。核验私有 `Storage` 展开或从数组长度取得容量，无额外记录分配。检查引用和基本类型存储、尾槽清理及有效前缀。消除逐槽 `Option` 包装须有与参考表示对应的证据 |
| 擦除与调用 | 模型、`old(contents)`、静态契约参数、下标证明和辅助历史不产生运行副本。显式快照保留语义。已知且不逃逸的回调检查直接调用和分配消除，真实逃逸的闭包保留捕获 |

可以用 Ghost 计数记录实际搬移事件，证明几何增长的摊还界。执行测量另行报告输入规模、编译成本、运行耗时和分配情况。见[擦除规则](../../language-reference/18-erasure-semantics.md)与[性能验收](../../implementation/performance-validation.md)。
