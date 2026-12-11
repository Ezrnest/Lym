# 经典逻辑与选择

经典原则在独立 trusted package 中显式引入，普通逻辑库不会隐式获得排中律、选择或外延性。当前签名与导入边界见 [逻辑公理](logic-axioms.md)。

`lym.logic.classical` 的规律通过显式排中律和已有构造性逻辑证明。`lym.logic.nonempty` 中不需要选择的命题规律保持构造性。

`lym.logic.choice` 提供一般 Sort 的 `typeChoice<A>(Nonempty<A>): A`。checked 子包使用真实 Subtype 定义 `indefiniteDescription`、`choose`、`chooseSpec` 等派生接口；它们保留实际见证及性质，不再把规格当作独立公理。

选择与非构造性决定证据没有普通数据计算归约。能证明一个闭合值有某类型，不等于能运行该值；实际调用不透明选择必须拒绝，不能用验证阶段算出的其他值替代真实候选。

函数外延性和命题外延性分别显式导入。每条公理进入动态 trust summary；当前源码及 [现场证据](../implementation/stdlib-check.md) 是接口和信任状态的依据。
