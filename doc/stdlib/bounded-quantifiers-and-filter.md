# 有界量词与稳定筛选

`lym.logic.bounded` 提供一般 Sort 上的 `BAll` / `BEx`，后续谓词可以依赖边界成立的证据。构造性规律与需要排中律的版本分包，显式决定证据用于可执行判定。

`lym.collections.filter` 以递归关系描述稳定筛选：输出仅保留命中元素，保留原顺序和重复项。规格同时表达输出内容、全部输出满足谓词、以及成员关系的充分必要条件，不用长度相等冒充内容正确。

筛选的实现和定理来自普通源码。稳定筛选与成员规格适用于任意输入，证明和执行使用同一定义。

见 [显式判定](decidable-programs.md)、[量词](quantifiers-and-search.md) 与 [现场检查](../implementation/stdlib-check.md)。
