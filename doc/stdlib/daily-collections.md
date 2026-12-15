# 日常集合与安全结果

日常接口使用普通 checked 源码函数实现。Prelude 的 `lym.collections` 提供列表长度、映射、下标、前缀与后缀。LymStdlib 的 `lym.collections.list` 提供查询、计数、左折叠及编号列表。
`lym.collections.option` 与 `lym.collections.result` 提供可选值及类型化错误的组合。

`xs.size` 返回 `Size`，`xs.getOrNone(i)` 通过一次遍历取得可选元素，从 `lym.collections` 导入。`xs.take(count)` 与 `xs.drop(count)` 接受 `Size`，在列表结束处截断。参考函数 `listTake` 与 `listDrop` 的数学长度分别是最小值与自然数截断差。

从 `lym.collections.list` 导入 `xs.count(predicate)` 和 `xs.fold(initial, step)`。前者对每个元素应用一次谓词，返回满足条件的元素数。后者从左到右遍历列表，每一步用当前累加值 `B` 和元素 `A` 计算新的 `B`，空列表返回给定的初值。

从 [`lym.collections.aggregates`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/collections/aggregates/Folds.lymx) 导入 `xs.zip(ys)` 和 `xs.sum()`。`zip` 按位置配对，在较短输入结束时停止。`sum` 对 `List<Nat>` 调用 `monoidFold(NatAddition, xs)`，连接定理由[一般折叠定理](algebra.md#泛型折叠)得到。

`xs.withIndex()` 从 `lym.program.iteration` 导入，逐项交付从零编号的 `Pair<Size, A>`。`xs.toIndexedList()` 从 `lym.collections.list` 导入，立即构造这些二元组的列表。 [带编号的受检遍历](checked-for.md#prelude-的带规格遍历)

从 `lym.collections` 导入 `option.isSome()` 和 `result.isOk()`，分别查询可选值是否为 `Option.some` 和结果是否为 `Result.ok`。LymStdlib 的 `lym.collections.option` 和 `lym.collections.result` 提供各自的 `flatMap` 与 `fold`。Option 的 `flatMap` 保持无值分支，Result 的 `flatMap` 保持错误类型及错误内容。

`option.fold(onNone, onSome)` 接收 `Unit -> B` 和 `A -> B`，`result.fold(onOk, onErr)` 接收 `A -> B` 与 `E -> B`。两种 `fold` 都只调用一次对应分支的回调。

集合定理覆盖映射的长度、恒等与组合，前缀与后缀重建原列表，完整长度处的切分，带索引视图的长度，以及可选值/结果组合的分支、恒等、结合与折叠规律。内核核验这些证明，构造性接口的信任摘要为空。

修改随附的集合源码后运行 `./gradlew buildPrelude`。扩展库的 Result 证明随其源码版本在提供方构建中检查。 [标准库现场检查](../implementation/stdlib-check.md)

## 遍历与索引证据

`listInBoundsSize` 证明有效索引等价于 `natLe(Succ(index), listSize(xs))`。`listBoundsOfIndexBool` 将对应的 Bool 比较结果转换成真实索引前提。`ListTraversalLaws.lymx` 连接原列表、已处理前缀和剩余后缀，提供非空后缀的边界、实际表头内容、下一后缀，以及后缀为空时索引等于完整长度的证明。`listFilterPrefixSizeStep` 描述处理当前元素后筛选计数的变化，用于 `for` 计数的不变式保持。

`listAnyTrueIff` 与 `listAllTrueIff` 将布尔聚合连接到独立的成员与量词规格。`listContainsTrueIff` 显式要求比较器的相等判定规律。`listMapAt`、`listZipAt` 分别证明映射及按位配对的实际内容，`listZipSize` 证明结果长度为两份输入长度的最小值。`listSumFold` 与 `listSumAppend` 给出自然数聚合的累加及拼接规律。

`List.any`、`List.all` 在源码中直接分支选择是否继续递归，分别在首个 true、false 处停止；尾部递归不作为严格布尔函数的普通实参预先计算。`listAnyConsBool`、`listAllConsBool` 证明该分支实现与逻辑布尔组合相等，量词规格继续使用这些 checked 等式连接。

## 有限自然数范围

Prelude 的 `lym.collections` 定义 `NatRange(start, end)` 和 `SizeRange(start, end)`，`lym.program.iteration` 提供逐项遍历。端点通过 `.start` 和 `.end` 读取。范围包含起点并排除终点。`start >= end` 时范围为空。

需要构造元素列表时，从 LymStdlib 的 `lym.collections.aggregates` 导入 `rangeValues` 或 `natRangeValues`。这两个入口通过 `natRangeFrom` 按有限计数递归，结果长度用自然数截断减法 `minus(end, start)` 表达。

`natRangeValuesSize` 证明长度为截断差值，`natRangeAt` 证明第 `index` 项等于 `start + index`，`natRangeBounds` 证明每个实际元素满足起点及严格终点界。列表的 `.indices` 提供 `SizeRange`，遍历时使用相同的自然数边界关系。

## 不可变映射

`lym.collections.map` 的 `Map<K, V>` 由 `Map.empty` 和 `Map.entry` 组成线性键值链。`mapLookup` 读取首个匹配项，找不到时返回
`Option.none`。`mapInsert` 在首次匹配处保留键并更新值，找不到时追加。两个操作共享调用者显式传入的
`DecidableEq<K>`，而每个判定必须提供对应相等命题的证明或反证。这项初版采用线性查找与更新。

`mapLookupEmpty` 证明空映射查询无值。`mapLookupInsertTarget` 证明目标键得到新值，`mapLookupInsertOther`
证明有不等证据的查询键在插入前后结果相同。这些定理对任意键值链成立。通过 `mapEmpty` 和 `mapInsert`
构建时，每个键至多有一条记录。对直接构造的含重复键数据，查询与更新都使用首条匹配记录。
`mapLookupAfterInsert` 将两种查询合成一条逐键规格。用同一个相等判定比较查询键和写入键，
匹配时返回新值，其余情况返回原先的查询结果。

### 有序映射

`lym.collections.map.indexed` 的 [`OrderedMap<K, V, order>`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/collections/map/indexed/Basic.lymx) 使用持久二叉搜索树。`order` 的类型是 `lym.math.order` 的 [`DecidableOrder<K>`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/math/order/Decidable.lymx)，提供线性序及其 `decideLe` 判定。查询与写入用同一顺序的 `compare` 区分小于、等于和大于。[自然数键示例](https://github.com/Ezrnest/LymStdlib/blob/main/examples/math/src/examples/Collections.lymx) 用 `withContext(NatOrder)` 传入自然数的可判定线性序。

从 `orderedEmpty` 建立映射，使用 `orderedInsert` 更新一条路径。源码把树的构造器限制在定义文件内。`orderedLookupInsertTarget` 证明写入后查询目标键得到新值，`orderedLookupInsertOther` 对带键不等证据的查询证明原值仍在。插入前的映射仍可查询。`orderedEntries` 按中序遍历取出键值对。插入新键时在叶端添加节点，最坏情况下访问路径的长度可达到映射中的键数。

## 不可变集合

`lym.collections.set` 通过 `Map<K, Unit>` 表示 `Set<K>`。`setEmpty` 构造空集合，`setContains` 查询成员，
`setInsert` 返回插入键后的新集合，原集合继续可用。查询与插入使用同一个显式 `DecidableEq<K>`，沿用映射的线性开销。
`setContainsEmpty`、`setContainsInsertTarget` 和 `setContainsInsertOther` 分别证明空集合无成员、
插入后目标键存在、其他键的成员关系保持。再次插入同一个键保持查询结果。
