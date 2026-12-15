# 代数接口

`lym.math.algebra` 的源码通过接口描述代数结构。构建适用范围见[语言支持范围](../language-reference/capabilities.md#声明类型与证明)。

- `Operators.lymx` 提供显式运算字段，接收者和 operator 解析使用普通 context 参数。
- `Semigroup.lymx` 定义带二元运算及结合律的 `Semigroup`。`Monoid` 在该结构上添加单位元及左右单位律。
- `Semiring.lymx` 中的 `Semiring` 以 `add` 和 `mul` 为两个父角色，声明零、一及运算规律。

接口的规律是证明字段。实例须为自身运算提供对应的证明。

## 泛型折叠

`lym.math.algebra.fold` 的 [`monoidFold(ctx, xs)`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/math/algebra/fold/Basic.lymx) 直接调用 `xs.fold(ctx.identity, ctx.op)`。其中 `ctx.op` 取自[继承的半群](../language-reference/13-formal-declarations.md#继承成员与父记录)。
`monoidFoldFrom` 对列表归纳，利用左右单位律与父记录的结合律，证明以任意 `initial` 开始的折叠
等于 `ctx.op(initial, monoidFold(ctx, xs))`。`monoidFoldAppend` 再用 `listFoldAppend` 证明对连接列表
折叠等于先折叠两个列表、再用同一父运算组合结果。

`lym.math.algebra.instances` 提供 `NatAddition`、`NatMultiplication` 和 `listAppendMonoid<A>()`，分别复用自然数加法、乘法与列表连接的定理。
列表实例保留元素的原顺序，连接定律也适用于非交换运算。

若两个步骤函数对每对输入给出相等的结果，`lym.collections.list` 的 [`listFoldCongr`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/collections/list/Algorithms.lymx) 证明它们从同一初值折叠同一列表得到相等的结果。示例 [`independentFold`](https://github.com/Ezrnest/LymStdlib/blob/main/examples/math/src/examples/Algebra.lymx) 先把初值改写为幺半群的单位元，再用该定理证明 `xs.fold(initial, step) == monoidFold(xs)`。

接口参数可分别传递运算和规律，并声明类型层级。 [接口组合](../implementation/checked-interface-laws.md#接口组合)

通用派生定理可将结构值作为显式参数，复用其方法与 law。context 是词法候选，不自动进行全局实例搜索。详见 [接口 law](../implementation/checked-interface-laws.md)。
