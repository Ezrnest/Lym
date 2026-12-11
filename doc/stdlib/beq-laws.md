# 布尔相等与 LawfulBEq

`BEq<A>` 是显式的 Bool 比较器；`LawfulBEq` 连接比较结果与载体上的核心等式。比较器的存在本身不提供可靠性或完备性证据，也不会使任意数据自动获得可判定相等。

LymStdlib 的 `lym.logic.decidable.beq` 提供 `BEq`、`LawfulBEq`、`DecidableEq` 及其构造性桥接。调用者传入比较器及其规律后，可以构造带证明的相等决定证据。一般函数别名和依赖参数通过普通 Pi 类型检查，不按 BEq 名字放行。

比较器函数本身的等式位于 `lym.logic.decidable.beq.extensionality`，显式依赖函数外延性。数据比较、命题等价和函数等式是不同规格，不能互相冒充。

两个独立的 Bool 决定器可以证明结果一致。错误比较器无法通过相应的 law 检查。 [逻辑边界](logic-axioms.md) · [现场检查](../implementation/stdlib-check.md)
