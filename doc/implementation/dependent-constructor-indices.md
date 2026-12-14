# 固定索引的返回族与分支可达性

[等高二叉树](../../tests/installed-toolchain/indexed/balanced/Tree.lymx)的叶子高度为 `Zero`。两棵高度同为 `k` 的树合成一个高度为 `Succ(k)` 的分叉。[客户](../../tests/installed-toolchain/indexed/client/Mirror.lymx)的 `innerLeft` 接收高度为 `Succ(Succ(n))` 的树，只写分叉分支，取出高度为 `Succ(n)` 的左子树。前端需要同时解释返回类型为何随分支变化，以及为何可以省去叶子。

## 从预期类型得到返回族

没有显式 `motive`、已有预期类型并且需要排除分支时，[匹配消去](../../src/frontend/src/main/kotlin/lymc/elab/LogicElimination.kt)可以给返回族加上索引等式。以固定高度 `h` 为例，先构造下面的类型，再把原树与高度的自反证据交给消去器。

```text
(i : Nat) -> (t : Tree<A, i>) -> (e : i == h) -> R(i, t)
```

[返回族构造](../../src/frontend/src/main/kotlin/lymc/elab/FixedIndexResult.kt)用索引载体的消去器定义 `R`。当 `h = Succ(Succ(n))` 时，后继分支把原树、完整的 `h`、外层构造器字段 `Succ(n)` 分别替换为 `t`、`Succ(k)`、`k`。于是 `innerLeft` 的返回类型在这个分支为 `Tree<A, k>`。在零分支保留原预期类型。内核分别检查各分支，还检查用原高度和原树实例化的结果能否与预期类型转换。

[结构替换](../../src/kernel/src/main/kotlin/lymc/core/CoreOps.kt)在一次遍历中先匹配外层项。若字段同时包含 `n` 与 `Succ(n)`，独立出现的 `n` 和整个 `Succ(n)` 可各自对应一个字段。新增绑定下按深度提升，不进入已插入的项。若两个字段在原索引中写成同一个项，不任选一个字段替换，仍可使用完整索引。匹配 `pair(n,n)` 没有赋予一般分支的两个变量定义相等的性质。

## 判断分支可达性

构造器分支先取得实际字段和递归假设，再绑定索引等式。叶子分支有 `Zero == Succ(Succ(n))`。[构造器互斥证明](../../src/frontend/src/main/kotlin/lymc/elab/proof/ConstructorDisjointness.kt)利用已检查的消去器沿等式搬运证据，得到 `False`，再消去到该分支的目标。只有构造出这样的证明才能省略分支。递归字段的归纳假设也要满足相应的索引等式，通常不能直接应用于任意子树。

值 `when`、证明 `when`、手写 `@induct` 和生成的消去动作共用分支检查。运行时只消费有计算内容的字段。检查程序与核心项的对应关系时保留索引等式及其证明。[源码规则](../language-reference/07-expressions-statements.md) · [归纳](../language-reference/11-proof-language.md)

## 范围与核对

- 按字段计算返回族时，索引载体须是可见、无索引、单族且允许向相应层级消去的归纳类型。通过内核的构造器视图读取紧凑字面量。若不能建立返回族，回到普通匹配的检查要求。
- [前端测试](../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt)覆盖后继、相互包含的字段、重复字段、局部遮蔽、显式不可达分支和仍然缺失的可达分支。
- [跨包测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/IndexedTacticTest.kt)核对实际生成的目标。把复合高度改为独立局部变量，叶子目标必须重新出现。左子树方程和依赖于树的归纳命题另有[安装版独立复核](../roadmap/v0.1.1/acceptance.md#索引归纳与多条递归假设)。
