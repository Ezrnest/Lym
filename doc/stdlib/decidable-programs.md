# 带证明的判定与有限量词

显式命题判定接到实际计算：判定函数返回肯定证明或否定证明，程序再从判定结果读取布尔值。列表的存在、全称和唯一存在判定均使用普通结构递归；没有新增公理、kernel 规则或全局 instance search。

## 显式判定接口

Prelude 的 `Decidable<P>` 是 Type 中的数据，两个分支分别携带 `P` 和 `Not<P>`。`DecidablePred` 从 `lym.logic` 导入，`DecidableEq` 从 LymStdlib 的 `lym.logic.decidable.beq` 导入。两种接口通过普通函数参数传递证据。

```lym
DecidablePred<A, P> = (value: A) -> Decidable<P(value)>
DecidableEq<A> = (left: A) -> (right: A) -> Decidable<left == right>
```

二者接受一般 `Sort u`。需要实例时由调用方提供；没有假定任意类型都可以计算相等性。

`logic/decidable/Basic.lymx` 提供：

| 接口 | 含义 |
| --- | --- |
| `decide` | 读取判定构造器，得到 Bool |
| `decideTrueIff` / `decideFalseIff` | 返回 true 当且仅当 P；返回 false 当且仅当 Not P |
| `decisionOfBool` / `decideOfBool` | 需要 `Iff<flag == true, P>` 证据，才能把普通 Bool 转为判定；转换保留原布尔值 |
| `decidableTrue` / `decidableFalse` / `decidableNot` | 常命题和否定的判定 |
| `decidableAnd` / `decidableOr` / `decidableImp` / `decidableIff` | 组合已有判定，每条分支构造相应证明或反证 |
| `decidableMap` | 沿已证明的命题等价转换判定 |
| `BEq<A>` / `LawfulBEq<A, equal>` | 前者是返回 Bool 的比较函数；后者证明比较为真当且仅当两值相等 |
| `decidableEqOfBEq` / `beqOfDecidableEq` | 在带正确性证明的布尔比较和显式相等判定之间转换；提供计算及 lawful 定理 |

`BEq` 的载体是 `Type u`；裸比较函数没有正确性保证。`math/nat/compare/Decidable.lymx` 用已有 `natEqualIff` 构造 `natDecidableEq`，并证明它保留 `natEqual` 的计算结果。修改比较函数但复用不匹配的正确性证明会被拒绝。

## 有限列表上的量词

`collections/decidable/Basic.lym` 定义：

```lym
ListAny<A, xs, P> = Exists<A, { item: A -> And<listMember(xs, item), P(item)> }>
ListAll<A, xs, P> = (item: A) -> listMember(xs, item) -> P(item)
ListUnique<A, xs, P> = ExistsUnique<A, { item: A -> And<listMember(xs, item), P(item)> }>
```

`listDecideAny` 和 `listDecideAll` 接受 `DecidablePred`；空列表分别返回否定和肯定。12 个定理覆盖空列表、头尾构造/消去及布尔结果与规格的等价。证明里的嵌套 `Exists(item, And(member, property))` 保留依赖字段类型，后续可以继续用 `when (member)` 分情况。

`collections/decidable/Unique.lym` 的 `listDecideUnique` 还接受 `DecidableEq`。头元素不满足性质时递归检查尾部；头元素满足时，检查尾部每个满足性质的值是否等于头元素。5 个定理覆盖空列表、两种 cons 情况，以及肯定和否定结果的完整规格。

唯一性针对**值**，不是出现次数。因此 `[0,2,2]` 恰有一个非零值，`[0,2,3]` 有两个，空列表和全零列表均没有。接口使用显式判定参数，不引入 choice。唯一性与计算边界见 [唯一存在性](unique-existence.md)。

## 可计算性边界

决定器必须由实际证据构造。排中律位于 Prop，不提供 Type 中的可执行 Decidable 或 choice。直接显示 Decidable 时保留 `Decidable.isTrue` 或 `Decidable.isFalse` 标签，省略相应的证明字段。部分计算证明项的顺序析构仍需显式投影或转换，最终证书不能省略。
