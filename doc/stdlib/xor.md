# Xor

`lym.logic` 中的 Xor 是透明命题值定义，保持排他析取的原始数学含义。显式决定证据可以组合出 `Decidable<Xor(a,b)>`，不依赖全局实例搜索。

构造性交换律与组合规律、经典等价、命题等式和函数等式分开组织：

- `lym.logic.classical.xor` 使用显式排中律。
- `lym.logic.extensionality.xor` 使用命题外延性，把相应 Iff 转成 Prop 等式。
- `lym.logic.extensionality.function.xor` 另外使用函数外延性表达函数本身的等式。

各接口保留其前提和等式层级，不把 Prop 等式降成 Iff，也不把函数等式换成逐点判断。具体信任见 [逻辑公理](logic-axioms.md)，源码状态见 [现场证据](../implementation/stdlib-check.md)。
