# 条件证据与安全索引

`lym.logic.decidable` 提供一般 Sort 上的 `ite` / `dite`。可执行分支接收显式决定证据；依赖版本把当前条件的证明交给分支。分支类型和实际返回内容均须通过核心检查。

## 标准索引接口

`xs[i]` 解析为 `xs.get(i)`。以下容器使用从零开始的 `Size` 下标。接收者和下标各求值一次，前提通过 `i.toNat` 检查这次实际取得的位置。

| 接收者 | 长度属性 | `get(i)` 的前提 | `getOrNone(i)` 的返回类型 | 索引导入包 |
| --- | --- | --- | --- | --- |
| `List<A>` | `.size` | `listInBounds(xs, i.toNat)` | `Option<A>` | `lym.collections` |
| `String` | `.length` | `textInBounds(xs, i.toNat)`，位置按 UTF-16 码元计 | `Option<Char>` | `lym.text` |
| `Array<A, n>` | `.size` | `arrayInBounds(xs, i)`，即 `Lt<i.toNat, n.toNat>` | `Option<A>` | `lym.collections.array` |

长度属性返回 `Size`，`.indices` 返回从零开始的半开范围 `SizeRange`。每种容器的长度、索引范围和下标操作从所在的同一个包导入。`for (i in xs.indices)` 逐项带来 `xs[i]` 所需的证据。数组长度索引 `n` 使用 `Size`，`Index<n>` 保存实际下标和对应上界的证明。[逐项规格](checked-for.md#逐项规格)

调用可使用已有前提、`if` 分支或遍历提供的事实，也可写 `xs.get(i) using (valid = h)` 显式传证。普通 `.lym` 缺少静态证据时执行边界检查。`[]=` 用于提供 `set` 的容器。不可变列表的单点更新返回新列表。 [调用前提](../language-reference/10-contracts.md#101-requires) · [单点替换](#已知下标的单点替换)

当前数组索引提供带前提的 `get(i)` 和返回 `Option` 的 `getOrNone(i)`。

例如，下面的 `.lymx` 函数从分支取得 `List.get` 的证据。

```lym
import lym.core.*
import lym.collections.*

public fun read(xs: List<Bool>, i: Size): Option<Bool> =
    if (listInBounds(xs, i.toNat)) Option.some<Bool>(xs[i]) else Option.none<Bool>
```

`xs.getOrNone(i)` 命中时返回 `Option.some`，越界时返回 `Option.none`。列表实现每遇到一个非空结点就检查当前下标，命中时返回当前元素，继续时同一次递归消耗一个结点和一个下标单位，到达空列表时返回 `none`。`listGetOrNoneSomeIff` 和 `listGetOrNoneNoneIff` 继续用 `Nat` 表达 `listAtValue` 与越界的规格。

需要默认值时可写 `xs.getOrNone(i).getOrElse { _ -> default }`。`getOrElse` 接收 `Unit -> A`，只在 `Option.none` 上以 `unit` 调用一次回调。`Option.some` 直接返回已有元素。

从外部接收任意精度的自然数位置时，可以先与数学长度比较，再用 `Size(n)` 构造实际下标。跨包规格和证明可以直接使用 `listSize`、`listGet`、`listTake`、`listDrop` 与 `textLength` 等 `Nat` 参考定义。字符串下标与切片的原生运算使用 `lym.text` 包内的参考定义。 [文本参考定义](../../prelude/lym/text/Basic.lymx)

## 创建定长数组

`tabulate(size, element)` 和 `fill(size, value)` 返回 `Array<A, size>`。`size` 为 `Size`，`tabulate` 的回调接收 `Index<size>`。已经持有 `Index<n>` 时，可直接调用 `array.getIndexed(index)` 或 `array.updatedIndexed(index, value)`。两个方法从 `Index<n>` 取得 `Size` 下标和范围证据。

`MutableArray<A, n>` 提供 `.size` 和 `.indices`。持有 `Index<n>` 时可调用 `getIndexed(index)` 或 `setIndexed(index, value)`。下标语法 `array[i]` 和 `array[i] = value` 接收 `Size`，按调用上下文检查范围前提。`getOrNone(i)` 对越界返回 `Option.none`。`getOrThrow(i)` 接收 `Int32`，遇到负数或越界时抛出 `ArrayIndexOutOfBoundsException`。

`makeMutableArray(size, value)` 分配指定长度的新数组。`array.toMutableArray()` 从不可变数组建立一个独立的可变数组。两个别名共享同一可变数组的更新。`snapshot()` 保存调用时的槽位，返回的不可变数组保留槽位中存放的对象引用。

## 已知下标的单点替换

`listReplaceAt` 在 LymStdlib 的 `lym.collections.update` 中定义参考替换，以实际列表的 `listInBounds` 为前提。`lym.collections.update` 的 `replaceAt` 接受 `Size`，在同一实现上提供内容规格。`sameExceptAtTarget` 从 `sameExceptAt` 得到写入位置的新值。`sameExceptAtOther` 在证明读取位置与写入位置不同后，把旧列表上的 `listAtValue` 事实传递到新列表。`sameExceptAtSize` 给出长度保持。需要读取证据时可用 `listAtBounds` 从这些值事实得到当前列表的下标证明。

两个索引示例展示如何建立读取所需的范围与内容证据。 [安全索引](../../tests/fixtures/language/verified-safe-index.lym) · [函数契约索引](../../tests/fixtures/language/verified-contract-index.lym)

`lym.program.buffer` 的 `bufferWrite<A: Type>` 对当前列表检查一次下标，成功后沿用同一内容规格，失败时抛出带有该下标的 `BufferFailure(index)`。调用方可把这个转换赋给局部槽，处理器则接收失败时实际可见的内容。元素处于更高 universe 的有证据更新可使用 `replaceAt`。

条件 Bool 等式通过 checked 反射连接数学前提，见 [Bool 反射](bool-reflection.md)。普通调用与 ensures 规则见 [函数契约](../implementation/function-contracts.md)。
