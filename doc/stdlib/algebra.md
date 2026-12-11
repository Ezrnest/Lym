# 代数接口

当前 `lym.math.algebra` 包含普通 checked 结构接口：

- `Operators.lym` 提供显式运算字段，接收者和 operator 解析使用普通 context 参数。
- `Semigroup.lym` 先定义含二元运算及结合律证据的 `Semigroup`，再定义其子接口 `Monoid`。后者通过父记录复用运算及结合律，并添加单位元及左右单位律。
- `Semiring.lym` 是平坦接口，包含加法、乘法、零/一及所声明的相容性规律。

接口的 law 是实例需要提供的证明字段，checked accessor 的存在不等于任意载体已经有代数实例。对象必须对自身实际运算提交相应证书。

## 泛型折叠

`lym.math.algebra.fold` 的 `monoidFold(ctx, xs)` 用 `ctx.identity` 和 `ctx.parent.op` 调用 `lym.collections.list` 的 `List.fold`。
`monoidFoldFrom` 对列表归纳，利用左右单位律与父记录的结合律，证明以任意 `initial` 开始的折叠
等于 `ctx.parent.op(initial, monoidFold(ctx, xs))`。`monoidFoldAppend` 再用 `listFoldAppend` 证明对连接列表
折叠等于先折叠两个列表、再用同一父运算组合结果。

`lym.math.algebra.instances` 提供 `NatAddition` 和 `listAppendMonoid<A>()`，分别复用自然数加法与列表连接的现有定理。
列表实例保留元素的原顺序，连接定律也适用于非交换运算。

折叠数据表示（LymStdlib 的 `lym/math/algebra/fold/operations/Basic.lymx`） 只保存初值和二元运算。投影定理证明任意幺半群与任意输入列表的原折叠等于投影后的折叠。独立构造的表示若初值相等，且二元运算在每对输入上给出相等结果，也可由列表归纳取得同一结论。幺半群的 law 仍用于原接口的代数定理。

`Group`、`Ring` 的标准库层级仍有待实现。本库可用独立的接口参数传递运算和规律，接口参数可声明符号层级。 [接口组合](../implementation/checked-interface-laws.md#接口组合)

通用派生定理可将结构值作为显式参数，复用其方法与 law。context 是词法候选，不自动进行全局实例搜索。详见 [接口 law](../implementation/checked-interface-laws.md)。
