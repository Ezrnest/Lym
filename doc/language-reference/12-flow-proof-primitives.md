# 12. 程序中的证明

## 12.1 局部 check

以下片段写在已绑定 `value` 的函数体内。

```lym
check { value == value } by proof { @exact(refl) }
```

check 必须形成核心证书，通过后才成为当前路径的局部事实。它不执行运行时断言，也不能用外部真值直接替代证明。

## 12.2 条件路径

Bool 条件的两个分支分别获得条件等于 true / false 的证据。提前返回后，只在实际可到达的剩余路径使用相应事实；分支局部名字不会泄漏到其他路径。

Bool 证据和数学命题之间的连接来自 checked 反射定理。通过条件推导安全索引前提时，证据必须对应当前列表和当前索引。

## 12.3 循环与不可变快照

局部 `val` 可保留更新前的值。循环中声明的 `#invariant` 须在初始化和回边保持。带 `#decreases` 的 `while` 在每条回边检查下降。有限 `for` 自然耗尽时可使用完整遍历证据。 [循环契约](10-contracts.md#105-循环)

只用于证明的旧值可以用 `ghost val` 冻结。例如，`sumMapped` 保存本轮开始时的剩余项数和累加前的已处理项数，随后用它们证明下降与计数保持。两个快照都不占运行时局部槽。[数组循环源码](../../examples/modules/hybrid-computation/surface/SumMapped.lym)

函数体内 `ghost val` 的类型标注与初值使用绑定所在程序点的同一份堆观察。即使只有类型标注引用了堆，也会冻结它实际使用的观察。后续证明沿用这份冻结证据，类型标注由 Kernel 核验，堆观察随证明擦除。 [快照与重放复验](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectTerminationTest.kt)

## 12.4 证明与不可达路径

局部 `ghost val` 可以绑定数学对象、类型或证明。它们可以出现在静态命题和证据中，实际返回、控制流和堆操作需要普通数据来源。在证明块中，空分支的 `when`、`@contradiction`、`@exfalso` 和 `@unreachable` 使用归纳消去或等式证书关闭不可能的目标。[阶段与擦除](18-erasure-semantics.md#181-ghost-边界)

现有证明动作见 [证明语言](11-proof-language.md)。
