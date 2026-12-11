# 量词、见证与查找

`Exists` 和 `Nonempty` 位于 Prop。存在见证可用于证明新命题，但任意 `Exists<A,P>` 或 `Nonempty<A>` 不自动提供可执行 A；额外选择原则必须显式导入。

量词映射、一般 Sort 上的见证包装和依赖前提通过普通源码证明。可计算查询使用数据类型 Option，区分实际找到的值与不存在结果。

`lym.collections.search` 的列表查找规格覆盖：返回值来自输入并命中谓词、存在命中时有结果、无结果等价于不存在命中，以及返回首个匹配。实现保留顺序与真实内容，不能只证明结果长度或返回类型。

[首匹配程序](../../tests/fixtures/language/verified-early-search.lym) 在普通控制流中证明与库查找一致。显式判定、唯一结果和筛选组合见 [判定](decidable-programs.md)、[唯一性](unique-existence.md) 和 [稳定筛选](bounded-quantifiers-and-filter.md)。
