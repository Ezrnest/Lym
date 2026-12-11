# 已证明的插入排序

排序库位于 `stdlib/lym/collections/sort/`。算法、排序规格与排列规格是分别定义的普通 Lym 源码；证明与运行引用相同的 checked core 定义。

## 两个独立规格

`listSorted(xs, relation)` 递归要求：空表有序；非空表的头元素与尾部每个元素满足 relation，且尾部有序。它检查全部有序位置对，并非只检查列表头或相邻的一对元素。

`ListPerm<A, xs, ys>` 是普通归纳关系，有四个构造器：空表、保留共同表头、交换相邻元素、传递。它不允许删除、复制或伪造元素。`listPermCount` 进一步证明，对任意 `predicate: A -> Bool`，两个列表满足谓词的元素数相同。将 predicate 实例化为自然数相等判定即可得到每个值的出现次数相同；因此重复元素的保留不依赖集合成员关系规格。

`listInsert` 的排列定理对任意比较器成立。排序性定理要求显式提供：

- relation 的传递证明；
- 比较结果为 true 时，得到 `relation(a, b)` 的证明；
- 比较结果为 false 时，得到 `relation(b, a)` 的证明。

以上是顺序与比较器的通用规律，不包含输入列表已排序或输出列表已排序的假设。`listInsertSorted` 以一个已排序的输入表为插入前提；`listInsertionSortSorted` 对任意输入表成立，通过列表归纳应用插入定理。元素类型保留 `Type u`，不要求全局 instance search 或额外公理。

## 自然数实例与普通程序

`math/nat/order/Basic.lymx` 定义可计算的自然数 ≤：零不大于任意自然数，后继数 ≤ 0 为假，两个后继的比较递归为前驱的比较。`natLeBool` 是对应的布尔计算；源码证明给出自反性、传递性、比较两个分支的方向证据及布尔真值与命题的等价。排序不使用 opaque 算术原语或被信任的顺序律。

自然数实例使用 `natLeBool` 与对应的顺序证明。排列定理保证排序后仍保留每个值的出现次数。

上述定理证明有序性和元素多重性保持。运行时间上界、稳定性或给定关系下的唯一性各需要额外的规格与证明。内部认证测试也可核验具体输入的结果。 [执行与结果认证](../language-reference/02-language-layers.md#信任边界)

## 双表归并

`lym.collections.sort.merge` 的 `listMerge(left, right, before)` 比较两个表头，只取其中一个并继续归并。左表的结构递归提供处理左尾的回调，右表的结构递归负责继续取右头。`listMergePerm(left, before, right)` 对任意比较函数证明结果是 `listAppend(left, right)` 的排列，可再用 `listPermCount` 得到重复次数保持。`listMergeAbove` 保留两表的共同下界。`listMergeSorted` 要求两个输入表有序、关系具备传递性、比较函数的两个分支对应所给关系，证明同一归并结果有序。

`listSplitMiddle` 按长度的向下取整半数切出连续前缀及后缀。`listSplitMiddleAppend` 证明连接两部分可恢复输入。输入至少有两个元素时，`listSplitMiddleLeftSmaller` 和 `listSplitMiddleRightSmaller` 分别证明实际前缀和后缀的长度严格小于输入长度。

## 按长度下降的归并排序

`lym.collections.sort.mergesort` 的 `listMergeSort` 以 `listSize(input)` 调用 `natStrongRec`。它从每个实际半表的长度下降证据获得递归结果，再用同一个 `listMerge` 归并。返回值 `MergeSorted<A, input, relation>` 绑定了输出列表及其有序性和排列证书。比较器依旧需要与所声明的顺序规律一致。

[日常自然数排序](../../tests/fixtures/language/daily-natural-sort.lym) 用基础发行物演示归并排序，认证闭合入口的完整结果。

配套库的归并排序可从排列证书导出任意布尔谓词的计数保持。把左半表替换成整张输入会因下降证据的类型不符而被拒绝，把单项的实际输出改成空表或重复该项会使排列证书失败。

按记录的优先级排序时，传入与比较函数相符的传递性及两个分支的证据。排列证书作用于完整记录，计数定理可检查某一优先级和载荷组合的出现次数。
