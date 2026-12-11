# 带性质的值与依赖相容性

`lym.core.Subtype<A,P>` 是真实数据：值字段位于一般 Sort，证明字段说明该实际值满足 P。`Subtype.value` 与相应性质投影来自普通 checked 消去器。

构造 Subtype 必须提供对应实际值的性质证据；只给一个同类型值或伪造 proof 不能通过检查。投影等式、依赖局部假设和证明无关性的使用仍由核心转换及显式等式消去核验。

异质依赖同余保留载体和项之间各自的等式前提。参数交换保留独立层级与依赖顺序；不能用同类型的较弱结论替代原性质。

依赖消去和局部上下文的当前边界见 [构造器索引](../implementation/dependent-constructor-indices.md) 与 [局部上下文](../implementation/recursor-local-context.md)。这些回归不构成 Kotlin 实现的形式化验证。
